"""Run the standalone Lean check and both exact finite searches. Python 3.10+."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(*args):
    return subprocess.check_output(args, cwd=HERE, encoding="utf-8")


def main():
    version = run("lean", "--version")
    if "version 4.35.0," not in version:
        raise ValueError(version)
    actual = run("lean", "-j1", "-DwarningAsError=true", "TernaryObstruction.lean")
    if actual.splitlines() != (HERE / "axioms.txt").read_text(encoding="utf-8").splitlines():
        raise ValueError("Lean axiom report changed")
    if "sorryAx" in actual or "ofReduceBool" in actual:
        raise ValueError("unexpected axiom")
    print("Lean elaboration and dependency report agree.", flush=True)
    calculated = json.loads(run(sys.executable, "-B", "heavy.py"))
    if calculated != json.loads((HERE / "heavy.json").read_text(encoding="utf-8")):
        raise ValueError("first enumeration differs from the saved results")
    print("First enumeration reproduced the saved table and examples.", flush=True)
    subprocess.run([sys.executable, "-B", "check_heavy.py"], cwd=HERE, check=True)


if __name__ == "__main__":
    main()
