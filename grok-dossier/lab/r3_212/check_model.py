"""Replay a complete SAT assignment against the emitted frontier CNFs."""
import bisect
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
GENERATOR = HERE / "gen_cnf.py"
TABLE = HERE.parent / "bA003002.txt"
WITNESS = HERE.parents[2] / "lab/witness211/N212_K43_witness.json"


def total_model(n, target, sites):
    """Use the encoder's public variable order; derive counts directly from sites."""
    ordered = sorted(sites)
    if len(set(ordered)) != len(ordered) or any(type(x) is not int or not 1 <= x <= n for x in ordered):
        raise ValueError("expected distinct integer sites inside the interval")
    if not 0 <= target <= n:
        raise ValueError("invalid threshold")
    if bisect.bisect_right(ordered, n // 2) > target // 2:
        ordered = sorted(n + 1 - x for x in ordered)
    occupied = set(ordered)
    bits = bytearray([0])  # variable indices start at one
    bits.extend(i in occupied for i in range(1, n + 1))
    for i in range(1, n + 1):
        count = bisect.bisect_right(ordered, i)
        bits.extend(count >= v for v in range(1, min(i, target) + 1))
    return bits


def evaluate(path, bits):
    """Read the encoder's strict one-clause-per-line DIMACS and evaluate every clause."""
    if not bits or any(bit not in (0, 1) for bit in bits):
        raise ValueError("expected a total Boolean model")
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        fields = header.split()
        if len(fields) != 4 or fields[:2] != [b"p", b"cnf"]:
            raise ValueError("invalid DIMACS header")
        variables, clauses = map(int, fields[2:])
        if variables != len(bits) - 1 or clauses < 0:
            raise ValueError("DIMACS dimensions disagree with model")
        rows = rejected = 0
        for rows, line in enumerate(stream, start=1):
            digest.update(line)
            literals = list(map(int, line.split()))
            if not literals or literals.pop() != 0:
                raise ValueError(f"missing terminator on clause {rows}")
            if any(not 1 <= abs(lit) <= variables for lit in literals):
                raise ValueError(f"invalid literal on clause {rows}")
            if not any(bool(bits[abs(lit)]) == (lit > 0) for lit in literals):
                rejected += 1
        if rows != clauses:
            raise ValueError("incorrect clause count")
    return {"variables": variables, "clauses": clauses, "false_clauses": rejected,
            "cnf_sha256": digest.hexdigest(), "model_sha256": hashlib.sha256(bits[1:]).hexdigest()}


def generate(n, target, path):
    subprocess.run([sys.executable, str(GENERATOR), str(n), str(target), str(TABLE), str(path)],
                   check=True, stdout=subprocess.DEVNULL)


def replay():
    raw = WITNESS.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "41377c0db2e50f2d7753434ac472e82d831d093013562a477fffb068f117eb28":
        raise ValueError("archived witness differs from the source digest")
    sites = json.loads(raw)["A"]
    receipt = {"inputs": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in (GENERATOR, TABLE, WITNESS)}, "instances": []}
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "problem.cnf"
        for n, target in ((211, 43), (212, 43), (212, 44)):
            generate(n, target, path)
            checked = evaluate(path, total_model(n, target, sites))
            if checked["false_clauses"] != int(target == 44):
                raise ValueError(f"unexpected model verdict at ({n}, {target})")
            receipt["instances"].append({"length": n, "target": target, **checked})
    return receipt


if __name__ == "__main__":
    receipt = replay()
    if receipt != json.loads((HERE / "model-replay.json").read_bytes()):
        raise SystemExit("mismatch with archived model replay")
    print(json.dumps(receipt, indent=2))
