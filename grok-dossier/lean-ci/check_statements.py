"""Recompile the count proof and type-check independent interval statements.

Run with lake env after run_all.sh, check_named.py and check_full_ci.py.
The proof dependencies live in work. The three new objects use a fresh directory.
"""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_named import HERE, WORK, validate

STUDY = HERE.parents[1] / "docs/research/interrupted-audit"
REPORTS = {
    "CountDoubling": ("CountDoubling", "existsExtremal lift quadruple obstruction frequent"),
    "RawCount": ("CountDoubling", "pack_iff canonical fourfold no_interpolation refute_raw"),
    "AtlasStatements": (
        "AtlasStatements",
        "existsExtremal digit growth squared frequent packing canonical fourfold "
        "interpolation raw witness lower finite limit convergence infimum",
    ),
}
PACKET = ("CountDoubling.lean", "RawCount.lean", "RawCount.tex", "RawCount.pdf", "AtlasStatements.lean")


def check_packet(study=STUDY):
    receipt = (study / "RawCount.txt").read_text(encoding="utf-8")
    sha = "\n".join(sha256((study / f).read_bytes()).hexdigest() + "  " + f for f in PACKET)
    if receipt.count("\nSHA-256\n") != 1 or receipt.split("\nSHA-256\n")[-1] != sha + "\n":
        raise ValueError("Count paper, proofs or receipt changed. Review and replay the packet.")


def names(module):
    ns, labels = REPORTS[module]
    return tuple(f"{ns}.{name}" for name in labels.split())


def compile_module(module, out, env):
    src = STUDY / (module + ".lean")
    copy = out / src.name
    obj = out / (module + ".olean")
    shutil.copyfile(src, copy)
    print(sha256(copy.read_bytes()).hexdigest(), src.name, flush=True)
    result = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--root=" + str(out),
         "-o", str(obj), str(copy)],
        cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if not obj.stat().st_size:
        raise RuntimeError(f"Empty module {obj.name}")
    validate(result.stdout, names(module))


def main():
    check_packet()
    for module in ("GrokChallenges", "FullLimit"):
        if not (WORK / (module + ".olean")).stat().st_size:
            raise RuntimeError(f"Missing build for {module}")
    with TemporaryDirectory(dir=WORK) as scratch:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (scratch, str(WORK), env.get("LEAN_PATH"))))
        for module in REPORTS:
            compile_module(module, Path(scratch), env)
    print("Verified 10 count reports and 16 independent interval statements.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
