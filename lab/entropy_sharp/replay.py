# SPDX-License-Identifier: Apache-2.0
"""Rebuild and kernel-check the modules of the sharp deletion study.

Requires Python 3.10+, Lean 4.35.0 and the corresponding built Mathlib.
Set LEAN_PATH for Mathlib, or use lake env python from its project.
The source inputs are hashed. The temporary build is private to the run.
"""
from pathlib import Path
import hashlib
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SIBLINGS = {"Cover": "entropy_e1", "Deletion": "entropy_distance",
            "CycleWitness": "entropy_distance"}
MODULES = ("Cover", "Deletion", "CycleWitness", "HighDegree", "Matching",
           "CoverMatching", "Finner", "Average", "Masks", "Ports", "Perfect", "Accounting",
           "Unmatched", "BiasedPair", "Residual", "Credit")


def main():
    sys.stdout.reconfigure(encoding="utf8", line_buffering=True)
    with tempfile.TemporaryDirectory(dir=HERE, prefix="check-") as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (tmp, env.get("LEAN_PATH"))))
        env["TEMP"] = env["TMP"] = env["TMPDIR"] = tmp

        def run(args):
            result = subprocess.run(args, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf8")
            print(result.stdout, end="")
            result.check_returncode()
            if "sorryAx" in result.stdout:
                raise RuntimeError("Unexpected placeholder dependency")
            return result.stdout

        if "version 4.35.0," not in run(["lean", "--version"]):
            raise RuntimeError("Lean 4.35.0 is required")
        for mod in MODULES:
            source = (HERE.parent / SIBLINGS[mod] if mod in SIBLINGS else HERE) / (mod + ".lean")
            # Normalize CRLF to match Git blobs on Windows checkouts.
            data = source.read_bytes().replace(b"\r\n", b"\n")
            print("Compiling", mod, hashlib.sha256(data).hexdigest())
            (Path(tmp) / source.name).write_bytes(data)
            run(["lean", "-j1", "-s32768", "-DwarningAsError=true", "-o", mod + ".olean", source.name])
        for mod in MODULES:
            print("Replaying", mod)
            run(["leanchecker", mod])
        print(f"Compiled and replayed {len(MODULES)} modules.")
        print("The general upper bound in Accounting.lean assumes StageExists.")
        print("Credit.sharp_count requires the charge budget and degree bound.")


if __name__ == "__main__":
    main()
