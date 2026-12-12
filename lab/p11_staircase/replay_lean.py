"""Recompile every P11 module using only Std. No imports from previous builds."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TARGETS = ("Lift", "Digits", "Energy", "Transfer", "Four")
PIN = "+leanprover/lean4:v4.35.0"
NEED = {"P11.noFive", "P11.liftFive", "P11.wordValue_inj", "P11.wordValue_bounds",
        "P11.digitAP", "P11.Four.strict_iff", "P11.Four.no_strict"}


def main():
    seen = set()
    with tempfile.TemporaryDirectory(dir=ROOT) as out:
        env = dict(os.environ, LEAN_PATH=out)
        for name in TARGETS:
            args = ["lean", PIN, "-DwarningAsError=true", "-o",
                    str(Path(out)/(name+".olean")), name+".lean"]
            proc = subprocess.run(args, cwd=ROOT/"lean", env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf8")
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            for theorem, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
                names = {x.strip() for x in axioms.split(",")}
                if names - {"propext", "Classical.choice", "Quot.sound"}:
                    raise ValueError((theorem, names))
                seen.add(theorem)
            seen.update(re.findall(r"'([^']+)' does not depend on any axioms", proc.stdout))
    if NEED - seen:
        raise ValueError(("missing axiom reports", NEED - seen))


if __name__ == "__main__":
    main()
