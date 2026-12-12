# SPDX-License-Identifier: Apache-2.0
"""Run with lake env python -B replay.py in a Mathlib 4.35.0 environment."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "edge_transfer"
PRIOR = "Context Degree Obstruction RankBound Interp TwoSquares Compose Threshold".split()
MODULES = PRIOR + "Weights Alternating SquareRow SlackSum MomentBounds Separation ExactOrder".split()
HEADLINES = set("context_bounded interval_iff difference_sum signed_eval square_row slack_total "
                "signed_gate mass_moments witness_psd violation separates interval_separator "
                "Separator.rejects interval_exact_order".split())


def run(cmd, cwd, env):
    x = subprocess.run(cmd, cwd=cwd, env=env, encoding="utf8", errors="replace",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if x.returncode:
        raise SystemExit(f"{cmd[0]} failed ({x.returncode})\n{x.stdout}")
    return x.stdout.strip()


def main():
    env = dict(os.environ)
    lean = shutil.which(os.getenv("LEAN", "lean"))
    if lean is None:
        raise SystemExit("Lean 4.35.0 is required")
    version = run([lean, "--version"], HERE, env)
    if "version 4.35.0," not in version and "version 4.35.0 " not in version:
        raise SystemExit(version)
    print(version, flush=True)
    reports = set()
    with tempfile.TemporaryDirectory(prefix="edge-moments-") as dest:
        env["LEAN_PATH"] = os.pathsep.join([dest] + [
            str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p])
        digests = {name: digest for digest, name in
                   (line.split("  ", 1) for line in (BASE / "SHA256SUMS").read_text().splitlines())}
        for name in MODULES:
            src = (BASE if name in PRIOR else HERE) / (name + ".lean")
            data = src.read_bytes()
            if name in PRIOR and hashlib.sha256(data).hexdigest() != digests[src.name]:
                raise SystemExit("Base module differs from its manifest " + name)
            if re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe)\b", data):
                raise SystemExit("Forbidden construct in " + name)
            Path(dest, src.name).write_bytes(data)
            print(hashlib.sha256(data).hexdigest(), src.name, flush=True)
            out = run([lean, "-j1", "-DwarningAsError=true", "-o",
                       name + ".olean", src.name], dest, env)
            if out:
                print(out, flush=True)
            for thm, axioms in re.findall(r"'EdgeTransfer\.([^']+)' depends on axioms:\s*\[([^]]*)\]", out):
                if set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                    raise SystemExit("Unexpected dependency " + thm)
                reports.add(thm)
        if not HEADLINES <= reports:
            raise SystemExit("Axiom reports missing " + str(HEADLINES - reports))
        probe = Path(dest, "Negative.lean")
        probe.write_text("import ExactOrder\nopen EdgeTransfer\n"
                         "example : Transfer (Allowed 3 6) (Finset.range 3) 0 1 := by\n"
                         "  apply (interval_iff 3 0 0 6 1 (by decide) (by decide) (by decide)).mpr\n"
                         "  decide\n", encoding="utf8")
        bad = subprocess.run([lean, "-j1", probe.name], cwd=dest, env=env,
                             capture_output=True, encoding="utf8", errors="replace")
        if bad.returncode == 0 or "false" not in bad.stdout + bad.stderr:
            raise SystemExit("Negative control inconclusive\n" + bad.stdout + bad.stderr)
        print("PASS false order-one transfer at k=3, t=0 rejected")
        probe.write_text("import ExactOrder\nopen EdgeTransfer\n"
                         "example : ∃ Y : Site, Y.card = 0 ∧ ∀ g : Fn, Deg 2 g → "
                         "0 ≤ normalized (Finset.range 3) Y (fun S => (g S)^2) := by\n"
                         "  obtain ⟨Y, card, _, _, _, ex⟩ := interval_exact_order 3 0 0 6 "
                         "(by decide) (by decide) (by decide)\n"
                         "  refine ⟨Y, card, (ex 2).mpr ?_⟩\n  decide\n", encoding="utf8")
        bad = subprocess.run([lean, "-j1", probe.name], cwd=dest, env=env,
                             capture_output=True, encoding="utf8", errors="replace")
        if bad.returncode == 0 or "false" not in bad.stdout + bad.stderr:
            raise SystemExit("New negative control inconclusive\n" + bad.stdout + bad.stderr)
        print("PASS assertion of positivity at the first excluded order rejected")
    output = run([sys.executable, "-B", "verify.py"], BASE, env)
    if output != (BASE / "checks.txt").read_text(encoding="utf8").strip():
        raise SystemExit("Exact moment output differs")
    print("PASS", len(MODULES), "modules,", len(reports), "dependency reports, exact moment replay")


if __name__ == "__main__":
    main()
