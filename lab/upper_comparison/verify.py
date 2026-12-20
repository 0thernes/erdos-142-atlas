"""Replay the exact scalar checks and the Lean statements, independently of the caller directory."""
from pathlib import Path
import json, subprocess, sys
base=Path(__file__).resolve().parent
def run(*args):
    return subprocess.check_output(args, cwd=base).decode("utf8")
actual=json.loads(run(sys.executable, "-I", "-B", "audit.py"))
if actual != json.loads((base/"expected.json").read_text(encoding="utf8")):
    raise SystemExit("Scalar results changed")
if actual["countertest"][1] >= 0:
    raise SystemExit("Failed to reject the proposed 27/100 parameters")
log=run("lean", "+leanprover/lean4:v4.35.0", "-j1", "-DwarningAsError=true", "Ordering.lean")
if log.split() != (base/"AXIOMS.txt").read_text(encoding="utf8").split():
    raise SystemExit("Lean outputs changed")
print("PASS: four scalar systems, failing parameter trial and four Lean declarations")
