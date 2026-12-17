# SPDX-License-Identifier: Apache-2.0
"""Compile in order and replay the proof modules. Run in a Lean 4.35 Mathlib environment."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("Cover", "Price", "Deletion", "CycleWitness", "Triangle", "CycleCount", "CycleCover", "Main", "Threshold", "RealEndpoint")


def main():
    # Keep build products out of the published sources.
    with tempfile.TemporaryDirectory(prefix="e1-", dir=HERE) as out:
        env = os.environ.copy()
        lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = out + (os.pathsep + lp if lp else "")
        env["TMP"] = env["TEMP"] = out

        def run(args, cwd=HERE):
            proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8")
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            if "sorryAx" in proc.stdout:
                raise RuntimeError("Unexpected placeholder dependency")
            return proc.stdout

        if "version 4.35.0," not in run(["lean", "--version"]):
            raise RuntimeError("Use Lean v4.35.0 and the corresponding Mathlib release")
        for m in MODULES:
            print(f"Compiling {m}", flush=True)
            run(["lean", "-j1", "-DwarningAsError=true", "-o", str(Path(out)/(m+".olean")),
                 m+".lean"], cwd=HERE.parent / "entropy_e1" if m == "Cover" else HERE)
        for m in MODULES:
            print(f"Replaying {m}", flush=True)
            run(["leanchecker", m])
        print("All proof modules compiled and replayed.")


if __name__ == "__main__":
    main()
