"""Replay the nine-step tower study in a disposable directory. Python 3.10+."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FILES = frozenset("""
.gitignore Certificate.lean IntegerTransfer.lean README.md axioms.txt check.py
dual.py generate.py independent.txt independent_dual.py lean-toolchain mass.py
paper.pdf paper.tex replay.py verified.txt verify.py
""".split())
WITNESS = "fab9ee77e4d573e609a192df8a5cd163abf9485d6402b02735f5df3334ef2d58"
TABLE = "2cb13e54209146ef933dac2c59c8a9bb1c3ece34984646c2a83e715a3ed642ce"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inputs():
    sources = {}
    normalized = []
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="ascii").splitlines():
        key, _, name = line.partition("  ")
        require(name in FILES and name not in sources, "unexpected or repeated file " + name)
        data = (ROOT / name).read_bytes()
        if digest(data) != key and name != "paper.pdf":
            data = data.replace(b"\r\n", b"\n")
            normalized.append(name)
        require(digest(data) == key, "checksum mismatch in " + name)
        sources[name] = data
    require(sources.keys() == FILES, f"incomplete manifest {FILES - sources.keys()}")
    print("PASS", len(sources), "tracked files,", len(normalized), "CRLF conversions", flush=True)
    return sources


def table(source):
    rows = [list(map(int, p.split(","))) for p in re.findall(r"⟨([0-9, -]+)⟩", source.decode())]
    require(len(rows) == 514, "unexpected band count")
    lo, hi = 58050965917, 58050965990
    left, right = [], []
    for _, _, m, big_m, r, s, u, v, x, y, _ in rows:
        left.append(10**8 * (r + x) - 917000 * big_m - lo * u)
        right.append(990000 * m + hi * v - 10**8 * (s + y))
    data = json.dumps(dict(hash=WITNESS, LO=lo, HI=hi, min_left_slack=min(left),
                           min_right_slack=min(right), rows=rows)).encode()
    require(digest(data) == TABLE, "derived JSON digest")
    print("PASS 514 Lean rows, derived JSON", TABLE, flush=True)
    return data


def full(sources, data, work):
    for name, contents in sources.items():
        (work / name).write_bytes(contents)
    (work / "record_cert_data.json").write_bytes(data)
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)

    def run(*cmd):
        print("Running", *cmd[1:], flush=True)
        proc = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding="utf8")
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        return proc.stdout

    for module, count in (("Certificate", 17), ("IntegerTransfer", 10)):
        out = run("lean", "+" + sources["lean-toolchain"].decode().strip(),
                  "-s65536", "-j1", "-DwarningAsError=true", "-o", module + ".olean",
                  module + ".lean")
        reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
        require(len(reports) == count, "incomplete axiom audit in " + module)
        for name, axioms in reports:
            require(set(axioms.split(", ")) <= {"", "propext", "Classical.choice", "Quot.sound"},
                    "unexpected axiom for " + name)

    witness = "record_witness.bin"
    run(sys.executable, "-B", "generate.py", witness)
    require(digest((work / witness).read_bytes()) == WITNESS, "witness digest")
    first = run(sys.executable, "-B", "verify.py", witness)
    second = run(sys.executable, "-I", "-B", "independent_dual.py", witness, "Certificate.lean")
    for output, log in [(first, "verified.txt"), (second, "independent.txt")]:
        require(output.strip() == sources[log].decode().strip(), "output differs from " + log)
    print("PASS both Lean modules, 27 axiom reports, nine steps and both 514-band replays")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check tracked inputs and derived JSON only")
    options = parser.parse_args()
    sources = inputs()
    data = table(sources["Certificate.lean"])
    if not options.check:
        with tempfile.TemporaryDirectory(prefix="tower-", dir=ROOT) as tmp:
            full(sources, data, Path(tmp))


if __name__ == "__main__":
    main()
