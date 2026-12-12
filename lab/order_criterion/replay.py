"""Build the two-power comparisons in a clean directory using a local Mathlib build."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOL = "leanprover/lean4:v4.35.0"
SUPPORT = ['Interval', 'Envelope', 'Criterion', 'Rigidity', 'Cesaro', 'Oscillation']
MODULES = ['GeneralRigid', 'Calibrate', 'Linear', 'Slope', 'Sparse', 'Converse', 'Identify', 'Order', 'Product', 'Smooth', 'Signed', 'Lower', 'Corollary']
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def replay(lib, lean):
    head = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"],
                                   text=True).strip()
    if head != REV:
        raise SystemExit(f"Expected Mathlib {REV}, found {head}")
    subprocess.run(["git", "-C", str(lib), "diff", "--quiet", "HEAD", "--"], check=True)
    tool = [str(lean.resolve())] if lean else ["lean", "+" + TOOL]
    version = subprocess.check_output(tool + ["--version"], text=True).strip()
    if not re.search(r"version 4\.35\.0[,\s)]", version):
        raise SystemExit(f"Unexpected Lean version: {version}")
    print(version)
    print("Mathlib", head)
    packages = lib / ".lake/packages"
    paths = [str(d / ".lake/build/lib/lean") for d in [lib, *sorted(packages.iterdir())]
             if d.is_dir()]
    receipt = []
    with TemporaryDirectory(dir=HERE) as temp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *paths]), LEAN_NUM_THREADS="1")
        for name in SUPPORT + MODULES:
            src = (HERE.parent / "power_residual" if name in SUPPORT else HERE) / (name + ".lean")
            shutil.copyfile(src, Path(temp) / src.name)
            raw = src.read_text(encoding="utf-8")
            namespace = "Defect142." if name in SUPPORT else "Order142."
            expected = [namespace + s for s in re.findall(r"^#print axioms (\S+)", raw, re.M)]
            if not expected or re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", raw):
                raise SystemExit(f"Review proof source: {src.name}")
            for attempt in range(5):
                job = subprocess.run(tool + ["-j1", "-DwarningAsError=true", "-o",
                                             name + ".olean", src.name], cwd=temp, env=env,
                                     capture_output=True, encoding="utf-8")
                # Retry only a failed import read. Every successful run must still
                # produce exactly the dependency reports checked below.
                if (not job.returncode or attempt == 4 or
                        "failed to read file" not in job.stdout + job.stderr):
                    break
                print(f"{name} import read failed, retrying", flush=True)
                time.sleep(2 ** attempt)
            if job.returncode or job.stderr:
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
            print(f"{name} compiled with {len(actual)} dependency reports", flush=True)
    return "\n".join(receipt) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", required=True, type=Path, help="clean built Mathlib checkout")
    parser.add_argument("--lean", type=Path, help="direct Lean executable in place of elan")
    args = parser.parse_args()
    reports = replay(args.mathlib.resolve(), args.lean)
    print(reports, end="")
    if reports != (HERE / "axioms.txt").read_text(encoding="utf-8"):
        raise SystemExit("Axiom reports differ from axioms.txt")
    print("Verified all modules and dependency reports.")
