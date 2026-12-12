"""Run angle 16 from a clean build directory. Requires Lean 4.35.0 and Python 3.9+."""
import argparse
import gzip
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = "leanprover/lean4:v4.35.0"
DUAL_DIGEST = {
    23: "0832d18dd0c2e68d55dd07c223492aa3b14edf7b51d8c1e5ff03cbc7e7cc82e1",
    29: "565bbeafb41e3e075898d32e227e8978f8d07c3a5915d8747c580c5d3084173f",
}


def primal(p, path):
    with gzip.open(HERE / f"primal{p}.json.gz", "rt", encoding="ascii") as stream:
        obj = json.load(stream)
    masks = sorted(sum(1 << i for i in s)
                   for k in range(3) for s in combinations(range(p), k))
    rows = [[obj["S"]], masks] + obj["L"]
    rows += sorted([int(k), v] for k, v in obj["mu"].items())
    raw = "".join(" ".join(map(str, r)) + "\n" for r in rows)
    path.write_bytes(raw.encode("ascii"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval-only", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix=".angle16-", dir=HERE) as tmp:
        work = Path(tmp)
        (work / "lean-toolchain").write_text(PIN + "\n", encoding="ascii")
        env = dict(os.environ, LEAN_PATH=str(work), TEMP=tmp, TMP=tmp, TMPDIR=tmp)

        def run(*cmd):
            p = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf-8")
            if p.stdout:
                print(p.stdout.rstrip(), flush=True)
            p.check_returncode()
            if "sorryAx" in p.stdout or "Lean.ofReduceBool" in p.stdout:
                raise ValueError("unexpected axiom")
            return p.stdout

        if "version 4.35.0," not in run("lean", "--version"):
            raise ValueError("wrong Lean toolchain")
        modules = ["Lasserre3Theory", "Angle16Primal", "IntervalEightUpper",
                   "IntervalEightLower", "Angle16Interval"]
        if not args.interval_only:
            modules.extend(["Angle16Cyclic", "RunCyclic"])
        for mod in modules:
            source = (ROOT / "lean" if mod == "Lasserre3Theory" else HERE) / (mod + ".lean")
            shutil.copyfile(source, work / source.name)
            run("lean", "-j1", "-s65536", "-o", mod + ".olean", source.name)
        print("Kernel proof complete for the interval and its minimality.", flush=True)
        if args.interval_only:
            return
        run(sys.executable, "-B", HERE / "verify.py")
        run(sys.executable, "-B", HERE / "verify_anchors.py", "--self-test")
        print("Cyclic checks below are executable evaluations of the proved checker.", flush=True)
        for p in (23, 29):
            primal(p, work / "lo.txt")
            run(sys.executable, "-B", HERE / "emit_dual.py", "--p", str(p),
                "--output", "hi.txt")
            if sha256((work / "hi.txt").read_bytes()).hexdigest() != DUAL_DIGEST[p]:
                raise ValueError("unexpected dual serialization")
            run("lean", "-j1", "-s65536", "--run", "RunCyclic.lean", str(p),
                "lo.txt", "hi.txt")


if __name__ == "__main__":
    main()
