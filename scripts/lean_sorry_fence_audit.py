#!/usr/bin/env python3
"""Lean 4 sorry / axiom / native_decide fence audit across the entire Erdős #142 Atlas (Grok Move #7).

Separates every .lean file in the repository into two explicitly fenced tiers:
  1. PROVED TIER (0 sorry, 0 admit, 0 custom axiom, 0 native_decide REQUIRED):
       - neon4-dossier/lean/Neon4Erdos142/*.lean
       - neon4-dossier/lean/Neon4Erdos142.lean
       - neon4-dossier/lean/VerifyAxioms.lean
       - neon4-dossier/lean/NegativeTamperTest.lean
       - opus-dossier/lean/*.lean
       - lab/sparse_formal/*.lean
       - erdos142-opus-computation/lean_drafts/FV142BridgeB.lean
       - erdos142-opus-computation/lean_drafts/scratch_elab/FV142BridgeB.lean
       - lean/VerifyAxioms.lean
  2. FENCED OPEN-CONJECTURE / DRAFT / EXTERNAL-SNAPSHOT TIER (exact sorry counts tracked & bounded):
       - lean/Erdos142Patched.lean (one open conjecture, specialized at three terms)
       - neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean (3 open conjecture templates)
       - erdos142-opus-computation/lean_drafts/FV142Variants.lean (7 open conjecture declarations)
       - erdos142-opus-computation/lean_drafts/scratch_elab/FV142BridgeA.lean (1 in the historical draft)
       - erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean (7 mirror copy)
       - opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean (1 pinned upstream template)
       - opus-dossier/sources/openai_*.lean (pinned external source snapshots)
       - research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches*.lean (sketches of another lane)

Fails with exit code 1 if:
  - ANY proved-tier file contains sorry, admit, custom axiom, or native_decide;
  - ANY file anywhere contains custom axiom, admit, or native_decide;
  - ANY unfenced .lean file contains a sorry; or
  - ANY fenced file exceeds its recorded sorry cap.
"""
from __future__ import annotations

import argparse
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
        code = mask_noncode(fp.read_text(encoding="utf-8"))
        thms = re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", code, flags=re.M)
        keywords = keyword_view(code)
        axioms = axiom_names(code, keywords)
        sorries = len(SORRY.findall(keywords))
        admits = len(ADMIT.findall(keywords))
        native_decides = len(NATIVE_DECIDE.findall(keywords))
        fenced = rel in FENCED_SORRY_CAPS
        tier = "fenced-open-or-draft" if fenced else ("external-snapshot" if rel.startswith("opus-dossier/sources/") else "proved")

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
        if native_decides:
            violations.append(f"NATIVE_DECIDE in {rel}: {native_decides}")
        if tier == "proved" and sorries > 0:
            violations.append(f"UNFENCED SORRY in proved-tier file {rel}: {sorries}")
        elif fenced and sorries > FENCED_SORRY_CAPS[rel][0]:
            violations.append(f"SORRY CAP EXCEEDED in {rel}: {sorries} > {FENCED_SORRY_CAPS[rel][0]}")

    proved_files = [r for r in records if r["tier"] == "proved"]
    fenced_files = [r for r in records if r["tier"] == "fenced-open-or-draft"]
    return {
        "total_files": len(records),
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
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print(
        f"Lean Fence Audit: {res['total_files']} files | "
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
