#!/usr/bin/env python3
"""Static audit of the Atlas Lean sources.

The proof tier forbids sorry, admit, custom axioms and native_decide.
Open statements, archived drafts and external snapshots are classified separately.
The mixed prime study has a distinct computer-assisted tier with four native
evaluations and their importer. Only the five reviewed file digests are accepted.
The audit checks source tokens and a recorded dependency list. It cannot replace
Lean elaboration, dependency replay or a proof of statement fidelity.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

if __package__:
    from .lean_source import ADMIT, NATIVE_DECIDE, SORRY, axiom_names, keyword_view, mask_noncode
else:
    from lean_source import ADMIT, NATIVE_DECIDE, SORRY, axiom_names, keyword_view, mask_noncode

ROOT = Path(__file__).resolve().parent.parent
SKIP_DIRS = {".git", ".lake", ".tmp", ".cache", "target", "node_modules", "__pycache__"}

FENCED_SORRY_CAPS: dict[str, tuple[int, str]] = {
    "lean/Erdos142Patched.lean": (1, "open formula conjecture erdos_142_patched"),
    "neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean": (3, "upstream open-conjecture proposal templates"),
    "erdos142-opus-computation/lean_drafts/FV142Variants.lean": (7, "open conjecture declarations in formal variants library"),
    "erdos142-opus-computation/lean_drafts/scratch_elab/FV142BridgeA.lean": (1, "historical scratch_elab draft preceding the Grok block-gluing proof"),
    "erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean": (7, "scratch_elab mirror of FV142Variants.lean"),
    "opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean": (1, "pinned external ComparatorChallenges template"),
    "research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean": (40, "Lean backlog sketches of another lane; every open statement is admitted on purpose"),
    "research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches2.lean": (5, "Lean backlog sketches of another lane; every open statement is admitted on purpose"),
    "lab/uniform_doubling_k/PalomarChallenge.lean": (6, "Palomar challenge statement surface; all 6 theorems discharged with zero sorry in lab/uniform_doubling_k/PalomarSolution.lean"),
    "lab/planar_notch_obstruction/PalomarChallenge.lean": (4, "Palomar challenge statement surface; all 4 theorems discharged with zero sorry in lab/planar_notch_obstruction/PalomarSolution.lean"),
    "lab/uniform_prefix_k3_wall/Challenge.lean": (7, "Palomar challenge statement surface; all 7 theorems discharged with zero sorry in lab/uniform_prefix_k3_wall/Solution.lean"),
    "lab/behrend_4c_signed_asymmetric/lean/Challenge.lean": (6, "Palomar challenge statement surface; all 6 theorems discharged with zero sorry in lab/behrend_4c_signed_asymmetric/lean/Solution.lean"),
    "lab/behrend_4c_signed_asymmetric/lean/PalomarChallenge.lean": (6, "Palomar v0.4 challenge statement surface; all 6 targets discharged with zero sorry in lab/behrend_4c_signed_asymmetric/lean/PalomarSolution.lean"),
}


# Combined prime study at d2273bd8. The four tests rely on native evaluation.
# AllPrime imports those tests. The wrapper and the four test files must stay
# outside the proof tier. New sources or changed claims require a fresh review.
PRIME_STUDY = "lab/prime_thresholds/allprime/"
PRIME_TESTS = (13, 17, 19, 23)
NATIVE_SOURCES = {
    "Check13.lean": "53386179a6ae0dc527f74a0d5184de4f09c5625c0d0c46abcfedcc785af51345",
    "Check17.lean": "2040af7c720acd30bc8bd3d4d2c0c2fddcf505a6d4bf86f18031aa1e1ba08f2e",
    "Check19.lean": "eff1856ea04057c241ce9c0a3aaa16563113ab31a263bc596a0894332c835656",
    "Check23.lean": "c81cfc446d0b9f568e0ae0f355190cebbeb29841f73dc9ad2ff73517879ce8a2",
    "AllPrime.lean": "9db1d1fd70f3caff5af074558d6d65fb6d2b1b23a202165ab8b78e0c8cd7e5f2",
}
NATIVE_IMPORT = re.compile(
    r"(?<![\w'])import\s+(?:(?:all|meta)\s+)*(?:[\w«»]+\.)*"
    r"«?(?:AllPrime|Check13|Check17|Check19|Check23)»?(?![\w'])"
)


def native_receipt_errors(body: str) -> list[str]:
    """Check the dependency disclosure. CI replays the study in three-studies.yml."""
    standard = {"propext", "Classical.choice", "Quot.sound"}
    native = {p: f"tested{p}._native.native_decide.ax_1_1" for p in PRIME_TESTS}
    expected = {
        "MRST.Eleven.upper": standard,
        **{f"MRST.Middle.upper{p}": standard | {native[p]} for p in PRIME_TESTS},
        **{f"MRST.Middle.{key}": standard | set(native.values())
           for key in ("allPrimeUpper", "mixedThreshold", "exactSizes")},
    }
    row = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
    matches = row.findall(body)
    if row.sub("", body).strip() or len(matches) != len(expected):
        return ["Invalid number or format of native study reports"]
    for name, deps in matches:
        items = [item.strip() for item in deps.split(",")]
        if len(set(items)) != len(items) or expected.pop(name, None) != set(items):
            return [f"Unexpected native study dependencies for {name}"]
    return []


def native_study_errors(root: Path, records: list[dict]) -> list[str]:
    """Check the complete study whenever using its computer-assisted classification."""
    folder = root / PRIME_STUDY
    selected = {r["path"] for r in records if r["tier"] == "computer-assisted"}
    missing = {PRIME_STUDY + name for name in NATIVE_SOURCES} - selected
    errors = [f"Missing native study source: {name}" for name in sorted(missing)]
    try:
        errors += native_receipt_errors((folder / "axioms.txt").read_text(encoding="utf-8"))
    except OSError as exc:
        errors.append(f"Missing native study receipt: {exc}")
    return errors


def lean_sources(root: Path):
    """Enumerate the working source tree, including new files visible to Git."""
    if (root / ".git").exists():
        result = subprocess.run(
            ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.lean"],
            cwd=root, check=True, stdout=subprocess.PIPE,
        )
        for name in sorted(set(result.stdout.split(b"\0")) - {b""}):
            path = root / os.fsdecode(name)
            if path.is_file():
                yield path
        return

    # An exported source tree has no Git index or per-checkout ignore configuration.
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(name for name in dirnames if name not in SKIP_DIRS)
        for name in sorted(filenames):
            if name.endswith(".lean"):
                yield Path(dirpath) / name


def audit_all() -> dict:
    records = []
    violations = []

    for fp in lean_sources(ROOT):
        rel = fp.relative_to(ROOT).as_posix()
        raw = fp.read_bytes().replace(b"\r\n", b"\n")
        code = mask_noncode(raw.decode("utf-8"))
        thms = re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", code, flags=re.M)
        keywords = keyword_view(code)
        axioms = axiom_names(code, keywords)
        sorries = len(SORRY.findall(keywords))
        admits = len(ADMIT.findall(keywords))
        native_decides = len(NATIVE_DECIDE.findall(keywords))
        fenced = rel in FENCED_SORRY_CAPS
        tier = "fenced-open-or-draft" if fenced else ("external-snapshot" if rel.startswith("opus-dossier/sources/") else "proved")

        pinned = NATIVE_SOURCES.get(rel.removeprefix(PRIME_STUDY)) if rel.startswith(PRIME_STUDY) else None
        if pinned is not None:
            tier = "computer-assisted"
            if hashlib.sha256(raw).hexdigest() != pinned:
                violations.append(f"Changed native study source: {rel}")
            expected = 0 if fp.name == "AllPrime.lean" else 1
            if native_decides != expected:
                violations.append(f"Unexpected native count in {rel}: {native_decides}")
        elif NATIVE_IMPORT.search(code):
            violations.append(f"Native study import outside its reviewed boundary: {rel}")

        rec = {
            "path": rel,
            "tier": tier,
            "theorems": len(thms),
            "sorries": sorries,
            "admits": admits,
            "axioms": axioms,
            "native_decides": native_decides,
        }
        if fenced:
            rec["sorry_cap"] = FENCED_SORRY_CAPS[rel][0]
            rec["fence_reason"] = FENCED_SORRY_CAPS[rel][1]
        records.append(rec)

        if axioms:
            violations.append(f"CUSTOM AXIOM in {rel}: {axioms}")
        if admits:
            violations.append(f"ADMIT in {rel}: {admits}")
        if native_decides and pinned is None:
            violations.append(f"NATIVE_DECIDE in {rel}: {native_decides}")
        if not fenced and sorries > 0:
            violations.append(f"UNFENCED SORRY in file {rel}: {sorries}")
        elif fenced and sorries > FENCED_SORRY_CAPS[rel][0]:
            violations.append(f"SORRY CAP EXCEEDED in {rel}: {sorries} > {FENCED_SORRY_CAPS[rel][0]}")

    assisted = [r for r in records if r["tier"] == "computer-assisted"]
    if assisted or (ROOT / PRIME_STUDY).is_dir():
        violations.extend(native_study_errors(ROOT, records))
    proved_files = [r for r in records if r["tier"] == "proved"]
    fenced_files = [r for r in records if r["tier"] == "fenced-open-or-draft"]
    return {
        "total_files": len(records),
        "computer_assisted_files": len(assisted),
        "proved_files": len(proved_files),
        "proved_theorems": sum(r["theorems"] for r in proved_files),
        "proved_sorries": sum(r["sorries"] for r in proved_files),
        "fenced_files": len(fenced_files),
        "fenced_sorries": sum(r["sorries"] for r in fenced_files),
        "total_axioms": sum(len(r["axioms"]) for r in records),
        "total_admits": sum(r["admits"] for r in records),
        "total_native_decides": sum(r["native_decides"] for r in records),
        "violations": violations,
        "files": records,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit Lean 4 sorry/axiom/native_decide fence across the repo.")
    ap.add_argument("--json", dest="json_out", help="Optional path to write JSON audit report")
    args = ap.parse_args()

    res = audit_all()
    if not res["computer_assisted_files"]:
        res["violations"].append("Missing mixed prime study from this Atlas checkout")
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print(
        f"Lean Fence Audit: {res['total_files']} files | "
        f"COMPUTER-ASSISTED: {res['computer_assisted_files']} files | "
        f"PROVED TIER: {res['proved_files']} files, {res['proved_theorems']} thms, {res['proved_sorries']} sorries | "
        f"FENCED OPEN/DRAFT: {res['fenced_files']} files, {res['fenced_sorries']} sorries | "
        f"axioms={res['total_axioms']}, admits={res['total_admits']}, native_decide={res['total_native_decides']} | "
        f"violations={len(res['violations'])}"
    )
    for v in res["violations"]:
        print("  VIOLATION:", v)
    return 1 if res["violations"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
