"""Rebuild from source in an empty directory and audit the named Lean results."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOL = "leanprover/lean4:v4.35.0"
STD = ("PathBound Six Slices Interface GeneralCover Iteration Recurrence Tensor Weight "
       "Fixed Offset Twelve Flexible Thin Two One").split()
MATH = "Prime Curvature Bridge Inverse Product".split()
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
BANNED = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx)\b")


def replay(mathlib: Path | None) -> str:
    paths = []
    if mathlib is not None:
        mathlib = mathlib.resolve()
        rev = sp.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"],
                              text=True).strip()
        if rev != REV:
            raise SystemExit(f"Expected Mathlib {REV}, got {rev}")
        packages = mathlib / ".lake/packages"
        paths = [str(d / ".lake/build/lib/lean") for d in [mathlib, *sorted(packages.iterdir())]
                 if d.is_dir()]
    receipt = []
    with TemporaryDirectory(dir=HERE) as temp:
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        for name in STD + (MATH if mathlib is not None else []):
            env["LEAN_PATH"] = os.pathsep.join([temp] + (paths if name in MATH else []))
            source = HERE / (name + ".lean")
            shutil.copyfile(source, Path(temp) / source.name)
            text = source.read_text(encoding="utf-8")
            forbidden = BANNED.search(text)
            if forbidden:
                raise SystemExit(f"Review {name} for {forbidden.group()}")
            expected = re.findall(r"^#print axioms (\S+)", text, flags=re.MULTILINE)
            for attempt in range(3):
                job = sp.run(["lean", "+" + TOOL, "-j1", "-DwarningAsError=true",
                              "-o", name + ".olean", source.name],
                             cwd=temp, env=env, capture_output=True, encoding="utf-8")
                if not job.returncode or "failed to read file" not in job.stdout + job.stderr:
                    break
                print(f"{name}: toolchain read failure on attempt {attempt+1}", flush=True)
            if job.returncode:
                raise SystemExit(job.stdout + job.stderr)
            actual = []
            for line in job.stdout.splitlines():
                match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
                if match and set(match[2].split(", ")) <= ALLOWED:
                    actual.append(match[1])
                elif match := re.fullmatch(r"'([^']+)' does not depend on any axioms", line):
                    actual.append(match[1])
                else:
                    raise SystemExit(f"Unexpected output in {name}: {line}")
                receipt.append(line)
            if len(actual) != len(expected) or any(
                a != e and not a.endswith("." + e) for e, a in zip(expected, actual)
            ):
                raise SystemExit(f"Missing or unexpected audit output in {name}")
            print(f"{name}: compiled, {len(actual)} axiom reports", flush=True)
    return "\n".join(receipt) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--core", action="store_true", help="saturation theorem with Lean alone")
    mode.add_argument("--mathlib", type=Path, help="all modules, with pinned Mathlib checkout")
    args = parser.parse_args()
    reports = replay(args.mathlib)
    saved = (HERE / "axioms.txt").read_text(encoding="utf-8")
    if (saved != reports if args.mathlib else not saved.startswith(reports)):
        raise SystemExit("Axiom reports differ from axioms.txt")
    print(f"Checked {len(reports.splitlines())} reports")


if __name__ == "__main__":
    main()
