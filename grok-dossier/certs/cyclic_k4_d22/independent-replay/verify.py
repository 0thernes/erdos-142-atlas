"""Compare freshly checked cyclic LRAT receipts with the original 26 cases."""
import argparse
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "results.jsonl"
CASE_FIELDS = ("k", "D", "P", "w", "vars", "clauses", "cnf_bytes", "cnf_sha256",
               "lrat_bytes", "lrat_sha256", "cadical", "cadical_exit", "cake_lpr")


def load_rows(path):
    return [json.loads(line) for line in path.read_bytes().splitlines() if line.strip()]


def compare(original, observed, periods):
    if [row.get("P") for row in observed] != periods:
        raise ValueError("fresh receipt has missing, duplicated, unexpected or unsorted periods")
    for archived, fresh in zip(original, observed, strict=True):
        p = fresh["P"]
        if (fresh["k"], fresh["D"], fresh["w"]) != (4, 22, 11 * p // 27 + 1):
            raise ValueError(f"P={p}: wrong instance or weight threshold")
        if (fresh.get("cadical_exit"), fresh.get("cadical")) != (20, "UNSATISFIABLE"):
            raise ValueError(f"P={p}: missing CaDiCaL UNSAT verdict")
        if type(fresh.get("cake_exit")) is not int or (fresh["cake_exit"], fresh.get("cake_lpr")) != (0, "s VERIFIED UNSAT"):
            raise ValueError(f"P={p}: missing positive checker verdict or wrong exit")
        for key in CASE_FIELDS:
            if fresh.get(key) != archived[key]:
                raise ValueError(f"P={p}: fresh {key} differs from the archive")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--observed", type=Path, default=HERE / "results.jsonl",
                        help="JSON lines emitted by the current prove_cyclic.py")
    parser.add_argument("--period", type=int, choices=range(23, 49), help="check a single-period replay")
    args = parser.parse_args()
    metadata = json.loads((HERE / "provenance.json").read_bytes())
    if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != metadata["archived_receipts_sha256"]:
        raise ValueError("the historical receipt bytes changed")
    control = metadata["empty_proof_control"]
    if (control["period"], control["bytes"], control["exit"], control["stdout"],
        control["stderr"].strip()) != (23, 0, 0, "", "c empty clause not derived at end of proof"):
        raise ValueError("the empty-proof negative control changed")
    original = load_rows(ARCHIVE)
    if [row["P"] for row in original] != list(range(23, 49)):
        raise ValueError("the historical archive must contain periods 23 through 48 exactly once")
    totals = (len(original), sum(row["cnf_bytes"] for row in original), sum(row["lrat_bytes"] for row in original))
    if totals != (metadata["verified_periods"], metadata["input_bytes"], metadata["proof_bytes"]):
        raise ValueError("the replay totals differ from the historical periods or byte counts")
    saved = HERE / "results.jsonl"
    if hashlib.sha256(saved.read_bytes()).hexdigest() != metadata["replay_receipts_sha256"]:
        raise ValueError("the deposited independent replay receipt bytes changed")
    if args.period is not None:
        original = [row for row in original if row["P"] == args.period]
    observed = load_rows(args.observed)
    compare(original, observed, [row["P"] for row in original])
    print(f"Matched {len(original)} cyclic CNFs, LRAT digests, proof lengths and checker verdicts; "
          f"{sum(row['lrat_bytes'] for row in original):,} proof bytes.")


if __name__ == "__main__":
    main()
