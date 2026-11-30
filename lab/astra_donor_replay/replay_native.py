"""Replay the two native Windows CPU donors and verify the entire output matrix."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ESHKOL = "690b8453253b030e7abb307d2d93c65e0664e486"
TENSOR = "553823c7c56807f70ef3f628e491ba307df43b7d"


def run(args, cwd=None):
    completed = subprocess.run([str(a) for a in args], cwd=cwd, capture_output=True)
    if completed.returncode:
        raise RuntimeError((completed.stdout + completed.stderr).decode(errors="replace"))
    return completed.stdout.decode("utf-8-sig", errors="replace")


def check_output(text, reference):
    lines = [s.strip() for s in text.splitlines() if re.fullmatch(r"\d+(?:,\d+){55}", s.strip())]
    matrix = ("\n".join(lines)+"\n").encode("ascii")
    if len(lines) != 56 or matrix != reference:
        raise ValueError("native phase matrix disagrees with all-cell reference")
    return hashlib.sha256(matrix).hexdigest()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--eshkol-source", type=Path, required=True)
    parser.add_argument("--eshkol-launcher", type=Path, required=True)
    parser.add_argument("--tensorcore-source", type=Path, required=True)
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--powershell", default="pwsh")
    options = parser.parse_args()
    for path, commit in ((options.eshkol_source, ESHKOL), (options.tensorcore_source, TENSOR)):
        if run(["git","-C",path,"rev-parse","HEAD"]).strip() != commit:
            raise ValueError(f"unexpected donor revision in {path}")
    kernel = "lib/ops/gemm_cpu_avx2.cpp"
    run(["git","-C",options.tensorcore_source,"diff","--exit-code","HEAD","--",kernel,"include"])
    reference = (HERE/"seams.csv").read_bytes().replace(b"\r\n",b"\n")
    with tempfile.TemporaryDirectory(prefix="erdos142-seams-") as tmp:
        source = Path(tmp)/"seams.esk"
        shutil.copyfile(HERE/"seams.esk", source)
        esh = run([options.powershell,"-NoProfile","-File",options.eshkol_launcher,
                   "--no-stdlib","-r",source], cwd=options.eshkol_source)
        print("Eshkol", check_output(esh, reference))
        exe = Path(tmp)/"seams.exe"
        run([options.compiler,"-O3","-std=c++17","-mavx2","-mfma","-I",
             options.tensorcore_source/"include",HERE/"seams_tensor.cpp",
             options.tensorcore_source/kernel,"-o",exe])
        print("tensorcore", check_output(run([exe]), reference))
    print(run([sys.executable,"-B",HERE/"verify.py"]).strip())
