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
MODULES = ("Context Collision Degree Obstruction RankBound Interp "
           "TwoSquares Compose Threshold Frontier Limit EdgeTransfer Squared Inverse InverseCutoff").split()
HEADLINES = set("collision obstruction transfer_upper transfer_rank isolated_iff "
                "interval_iff sharp_window cutoff_is_max sandwich grows cutoff_ratio squared inverse_density_limsup inverse_cutoff".split())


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
    with tempfile.TemporaryDirectory(prefix="edge-transfer-") as dest:
        env["LEAN_PATH"] = os.pathsep.join([dest] + [
            str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p])
        for name in MODULES:
            src = HERE / (name + ".lean")
            data = src.read_bytes()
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
        probe.write_text("import EdgeTransfer\nopen EdgeTransfer\n"
                         "example : Transfer (Allowed 3 6) (Finset.range 3) 0 1 := by\n"
                         "  apply (interval_iff 3 0 0 6 1 (by decide) (by decide) (by decide)).mpr\n"
                         "  decide\n", encoding="utf8")
        bad = subprocess.run([lean, "-j1", probe.name], cwd=dest, env=env,
                             capture_output=True, encoding="utf8", errors="replace")
        if bad.returncode == 0 or "false" not in bad.stdout + bad.stderr:
            raise SystemExit("Negative control inconclusive\n" + bad.stdout + bad.stderr)
        print("PASS false order-one transfer at k=3, t=0 rejected")
    output = run([sys.executable, "-B", "verify.py"], HERE, env)
    if output != (HERE / "checks.txt").read_text(encoding="utf8").strip():
        raise SystemExit("Exact moment output differs")
    print("PASS", len(MODULES), "modules,", len(reports), "dependency reports, exact moment replay")


if __name__ == "__main__":
    main()
