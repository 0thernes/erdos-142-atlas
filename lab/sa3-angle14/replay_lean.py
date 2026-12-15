#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay in a temporary directory using the Atlas pinned Lean toolchain."""
import os
from pathlib import Path
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
LEAN = BASE.parents[1] / "lean"


def main():
    version = subprocess.check_output(["lean", "--version"], cwd=LEAN, text=True)
    print(version.strip(), flush=True)
    if "version 4.35.0," not in version:
        raise RuntimeError("Use the Atlas Lean 4.35.0 toolchain")
    with tempfile.TemporaryDirectory(dir=BASE) as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in ["SAHierarchyExact", "RookFolnerSA", "Angle14", "SubadditiveLimit"]:
            src = (BASE if module in ("Angle14", "SubadditiveLimit") else LEAN) / (module + ".lean")
            dest = Path(tmp) / (module + ".olean")
            print("Checking", module, flush=True)
            subprocess.run(["lean", "-j2", "-s65536", "--root=" + str(src.parent),
                            "-o", str(dest), str(src)], cwd=LEAN, env=env, check=True)


if __name__ == "__main__":
    main()
