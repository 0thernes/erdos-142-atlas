"""Replay Roadmap 28 against a local Mathlib v4.35.0 build, or just Lean core."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOL = "leanprover/lean4:v4.35.0"
CORE = ["RampCriterion"]
REAL = ["Train", "Ceiling", "Profile", "Dips"]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def replay(mathlib: Path | None) -> str:
    paths = []
    if mathlib is not None:
        mathlib = mathlib.resolve()
        rev = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"],
                                      text=True).strip()
        if rev != REV:
            raise SystemExit(f"Expected Mathlib {REV}, got {rev}")
        packages = mathlib / ".lake/packages"
        paths = [str(d / ".lake/build/lib/lean") for d in [mathlib, *sorted(packages.iterdir())]
                 if d.is_dir()]
    receipt = []
    with TemporaryDirectory(dir=HERE) as temp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *paths]), LEAN_NUM_THREADS="1")
        for name in CORE + (REAL if mathlib is not None else []):
            source = HERE / (name + ".lean")
            shutil.copyfile(source, Path(temp) / source.name)
            text = source.read_text(encoding="utf-8")
            expected = re.findall(r"^#print axioms (\S+)", text, flags=re.MULTILINE)
            job = subprocess.run(["lean", "+" + TOOL, "-j1", "-DwarningAsError=true",
                                  "-o", name + ".olean", source.name],
                                 cwd=temp, env=env, capture_output=True, encoding="utf-8")
            if job.returncode:
                raise SystemExit(job.stdout + job.stderr)
            actual = []
            for line in job.stdout.splitlines():
                match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
                if not match or not set(match[2].split(", ")) <= ALLOWED:
                    raise SystemExit(f"Unexpected output in {name}: {line}")
                actual.append(match[1])
                receipt.append(line)
            if expected != actual:
                raise SystemExit(f"Missing audit output in {name}")
            print(f"{name}: compiled, {len(actual)} axiom reports")
    if len(receipt) != (18 if mathlib is not None else 9):
        raise SystemExit("Unexpected number of reports")
    return "\n".join(receipt) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--core", action="store_true", help="only the dependency-free criterion")
    mode.add_argument("--mathlib", type=Path, help="path to the pinned Mathlib checkout")
    args = parser.parse_args()
    reports = replay(args.mathlib)
    print(reports, end="")
    saved = (HERE / "axioms.txt").read_text(encoding="utf-8")
    if (saved != reports if args.mathlib else not saved.startswith(reports)):
        raise SystemExit("Axiom reports differ from axioms.txt")


if __name__ == "__main__":
    main()
