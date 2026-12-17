"""Compile the real interval theorem after run_all.sh and check its axiom reports."""
from pathlib import Path
import hashlib
import os
import shutil
import subprocess
import sys

from check_named import HERE, WORK, validate

NAMES = tuple("GrokU.FullLimit." + name for name in (
    "feasible_six", "lower", "finite_bound", "exact_limit", "tends", "positive_infimum"
))


def main():
    study = HERE.parents[1] / "docs/research/interrupted-audit"
    src = study / "FullLimit.lean"
    subprocess.run([sys.executable, "-B", "check_full.py"], cwd=study, check=True)
    for name in ("FV142BridgeB", "GrokU", "GrokCor54", "GrokThm513"):
        if not (WORK / (name + ".olean")).stat().st_size:
            raise RuntimeError(f"Missing dependency {name}")
    print(hashlib.sha256(src.read_bytes()).hexdigest(), src.name, flush=True)
    shutil.copyfile(src, WORK / src.name)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(WORK), env.get("LEAN_PATH"))))
    result = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--root=" + str(WORK),
         "-o", str(WORK / "FullLimit.olean"), str(WORK / src.name)],
        cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8"
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    validate(result.stdout, NAMES)
    print("Verified all six real pair-lift reports.")


if __name__ == "__main__":
    main()
