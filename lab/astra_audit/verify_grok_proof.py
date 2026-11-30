"""Replay one archived Grok DRUP proof against an independently reconstructed CNF."""
import argparse
import gzip
import hashlib
import json
import shutil
import subprocess
import tempfile
import zipfile
from contextlib import ExitStack
from pathlib import Path

from verify_grok_encoding import ROOT, formula


def replay(k, n, trace, checker):
    source = ROOT / "grok-dossier" / "lab" / f"g2_k{k}.jsonl"
    rows = [json.loads(line) for line in source.read_text("utf8").splitlines()]
    row = next((r for r in rows if r["N"] == n), None)
    if row is None or "cnf_sha256" not in row:
        raise ValueError(f"No nontrivial archived upper proof at k={k}, N={n}")
    cnf, _, _ = formula(k, n, row["claimed_r"] + 1)
    if hashlib.sha256(cnf).hexdigest() != row["cnf_sha256"]:
        raise ValueError("Reconstructed DIMACS digest mismatch")

    with tempfile.TemporaryDirectory(prefix="erdos142-trace-") as temp, ExitStack() as stack:
        root = Path(temp)
        input_file = root / "instance.cnf"
        proof_file = root / "proof.drup"
        input_file.write_bytes(cnf)
        if trace.suffix == ".zip":
            archive = stack.enter_context(zipfile.ZipFile(trace))
            raw = stack.enter_context(archive.open(f"k{k}/n{n:03d}.drup"))
        elif trace.suffix == ".gz":
            raw = stack.enter_context(gzip.open(trace, "rb"))
        else:
            raw = stack.enter_context(trace.open("rb"))
        h = hashlib.sha256()
        with proof_file.open("wb") as dest:
            while block := raw.read(1024 * 1024):
                h.update(block)
                dest.write(block)
        if h.hexdigest() != row["proof_sha256"]:
            raise ValueError("The proof bytes differ from Grok's historical trace")
        result = subprocess.run([checker, input_file, proof_file], capture_output=True)
        if result.returncode != 0 or b"s VERIFIED" not in result.stdout.splitlines():
            raise ValueError(f"Proof checker did not verify the input (status {result.returncode})")
        print(f"Verified k={k}, N={n}, exclusion threshold {row['claimed_r'] + 1}")
        print(f"CNF SHA-256 {row['cnf_sha256']}")
        print(f"DRUP SHA-256 {row['proof_sha256']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, choices=(3, 4, 5, 6))
    parser.add_argument("n", type=int)
    parser.add_argument("trace", type=Path, help="raw DRUP, gzip-compressed DRUP, or the small-case ZIP")
    parser.add_argument("--checker", default="drat-trim", help="path or command name for drat-trim")
    args = parser.parse_args()
    program = shutil.which(args.checker)
    if program is None:
        parser.error(f"Cannot find checker {args.checker!r}")
    replay(args.k, args.n, args.trace, program)

