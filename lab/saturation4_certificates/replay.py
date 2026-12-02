"""Regenerate the five CNFs and replay the deposited DRUP proofs.

Pass both checker paths for a full proof replay. With no arguments check the
formula and trace identities only. Temporary files use the caller's temp root.
"""
import argparse
import gzip
import hashlib
import io
import json
import subprocess
import tempfile
from pathlib import Path

from verify import formula, maximal

HERE = Path(__file__).resolve().parent
CASES = {(25, 8, False), (25, 9, True), (26, 9, False), (27, 9, False), (33, 11, True)}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run_checker(command, verdict):
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, errors="replace", check=False)
    if result.returncode or verdict not in [line.strip() for line in result.stdout.splitlines()]:
        raise RuntimeError(f"{command[0]} failed:\n{result.stdout[-1500:]}")


def replay(drat=None, cake=None):
    if (drat is None) != (cake is None):
        raise ValueError("Supply both checker paths.")
    rows = json.loads((HERE / "receipts.json").read_text(encoding="utf-8"))
    keys = [(r["n"], r["cap"], r["except_witness"] is not None) for r in rows]
    if len(keys) != len(CASES) or set(keys) != CASES:
        raise ValueError("The receipt set is incomplete or repeated.")
    for row in rows:
        n, cap, witness = row["n"], row["cap"], row["except_witness"]
        name = f"s4-{n}-atmost-{cap}" + ("-other" if witness is not None else "")
        if name != row["name"]:
            raise ValueError(f"Wrong case name: {name}")
        cnf = formula(n, cap)
        if witness is not None:
            if len(witness) != cap or not maximal(n, witness):
                raise ValueError(f"Bad exceptional witness: {name}")
            cnf.append([-x if x in witness else x for x in range(1, n+1)])
        stream = io.StringIO()
        cnf.to_fp(stream)
        encoded = stream.getvalue().encode("ascii")
        proof = gzip.decompress((HERE / "proofs" / (name + ".drup.gz")).read_bytes())
        for kind, data in [("cnf", encoded), ("drup", proof)]:
            if len(data) != row[kind + "_bytes"] or digest(data) != row[kind + "_sha256"]:
                raise ValueError(f"Hash or length mismatch for {name}.{kind}")
        if drat is not None:
            with tempfile.TemporaryDirectory() as tmp:
                base = Path(tmp)
                input_file, drup, lrat = (base / p for p in ("input.cnf", "proof.drup", "proof.lrat"))
                input_file.write_bytes(encoded)
                drup.write_bytes(proof)
                run_checker([drat, input_file, drup, "-L", lrat], "s VERIFIED")
                run_checker([cake, input_file, lrat], "s VERIFIED UNSAT")
        print(name, "VERIFIED UNSAT (two checkers)" if drat else "formula and trace hashes match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--drat-trim")
    parser.add_argument("--cake-lpr")
    options = parser.parse_args()
    replay(options.drat_trim, options.cake_lpr)
