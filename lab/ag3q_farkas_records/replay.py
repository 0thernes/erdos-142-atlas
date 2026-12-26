"""Replay the affine proof from source, in a clean temporary directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = (
    "Affine3DGeom", "AsymptoticBound", "ParityFarkasCerts", "JamisonBrouwerSchrijver",
    "FiniteFieldBridge", "ResidueEnvelope", "Order19",
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def manifest():
    expected = {"lean-toolchain", "VerifyAxioms.lean", "AXIOMS.txt",
                "AG3QFarkasRecords.pdf", "AG3QFarkasRecords.tex", "README.md",
                "verify_ag3q_records.py", "dp_cert_q19_b733.json", "replay.py"}
    expected.update(name + ".lean" for name in MODULES)
    lines = (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    for line in lines:
        digest, filename = line.split("  ")
        require(filename in expected, f"Unexpected or duplicate file {filename}")
        require(hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() == digest,
                f"Digest mismatch for {filename}")
        expected.remove(filename)
    require(not expected, f"Missing manifest entries {sorted(expected)}")
    print(f"Checked {len(lines)} file hashes.", flush=True)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arithmetic-only", action="store_true",
                        help="check file hashes and integer certificates without calling Lean")
    args = parser.parse_args()
    manifest()
    subprocess.run([sys.executable, "-I", "-B", "-X", "utf8",
                    str(ROOT / "verify_ag3q_records.py")], check=True)
    if args.arithmetic_only:
        return
    with tempfile.TemporaryDirectory(prefix="ag3q-") as tmp:
        work = Path(tmp)
        for name in (*MODULES, "VerifyAxioms"):
            shutil.copyfile(ROOT / (name + ".lean"), work / (name + ".lean"))
        shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=str(work))

        def call(*cmd, capture=False):
            print(*cmd, flush=True)
            return subprocess.run(cmd, cwd=work, env=env, check=True,
                                  stdout=subprocess.PIPE if capture else None,
                                  text=True, encoding="utf-8").stdout

        version = call("lean", "--version", capture=True)
        require("version 4.35.0," in version, f"Unexpected toolchain {version}")
        for name in MODULES:
            call("lean", "-j2", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean")
        report = call("lean", "-j2", "-DwarningAsError=true", "VerifyAxioms.lean", capture=True)
        require(report.splitlines() == (ROOT / "AXIOMS.txt").read_text(encoding="utf-8").splitlines(),
                "Axiom report changed")
        names = set()
        for line in report.splitlines():
            entry = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
            require(entry and entry[1] not in names, f"Unexpected or duplicate report {line}")
            names.add(entry[1])
            if entry[2]:
                require(set(entry[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, line)
        require(len(names) == 55 and {"AG3Q.r_ag3_19_le_6125", "AG3Q.concrete_fin19_le_6125"} <= names,
                "Missing theorem reports")
        for name in MODULES:
            call("leanchecker", "--fresh", name)
        print(f"Verified {len(MODULES)} modules and {len(names)} named axiom reports.", flush=True)


if __name__ == "__main__":
    run()
