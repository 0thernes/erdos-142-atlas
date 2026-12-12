"""Clean, fail-closed replay. Supply a built Mathlib v4.35.0 checkout."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
MODULES = ("RampCriterion Curvature Cuts Sharp Envelopes Sampling Extremal "
           "Blocks Interval LogBudget Moment EverySplit Energy").split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    if p.returncode:
        sys.exit(p.stdout or f"Failed with status {p.returncode}")
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    git_head = run(["git", "rev-parse", "HEAD"], lib, env).strip()
    if git_head != PIN:
        sys.exit(f"Expected Mathlib {PIN}, got {git_head}")
    env["ELAN_TOOLCHAIN"] = (HERE / "lean-toolchain").read_text().strip()
    version = run([args.lean, "--version"], HERE, env).strip()
    if "version 4.35.0," not in version:
        sys.exit(f"Unexpected compiler: {version}")
    print("Lean 4.35.0  |  Mathlib", git_head, flush=True)
    reports = 0
    with tempfile.TemporaryDirectory(prefix="split-proof-") as directory:
        tmp = Path(directory).resolve()
        paths = [tmp] + [d / ".lake/build/lib/lean" for d in
                         [lib, *sorted((lib / ".lake/packages").iterdir())]]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths if p.is_dir())
        for name in MODULES:
            src = HERE / (name + ".lean")
            raw = src.read_bytes()
            code = raw.decode()
            if re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|(?m:^\s*(?:private\s+)?axiom\s)", code):
                sys.exit(f"Unexpected proof escape in {name}")
            shutil.copyfile(src, tmp / src.name)
            out = run([args.lean, "-DwarningAsError=true", "-j2", "-s65536",
                       "-o", name + ".olean", src.name], tmp, env)
            deps = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
            deps += [(n, "") for n in re.findall(r"'([^']+)' does not depend on any axioms", out)]
            if not deps or len(deps) != code.count("#print axioms") or "sorryAx" in out:
                sys.exit(f"Missing or invalid dependency report for {name}\n{out}")
            for theorem, names in deps:
                if names and set(names.split(", ")) - ALLOWED:
                    sys.exit(f"Unexpected dependency of {theorem}: {names}")
            reports += len(deps)
            print(name, hashlib.sha256(raw).hexdigest(), flush=True)
            print(out.strip(), flush=True)
        print(run([sys.executable, "-B", str(HERE / "Finite.py")], tmp, env).strip())
    print(f"PASS | {len(MODULES)} rebuilt modules | {reports} dependency reports")


if __name__ == "__main__":
    main()
