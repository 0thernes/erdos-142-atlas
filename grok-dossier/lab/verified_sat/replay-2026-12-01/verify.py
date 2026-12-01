#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare this replay's portable receipts with the G2 and CakeML archives."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
COLUMNS = ("k", "N", "threshold", "cnf_sha256", "drup_sha256", "lrat_sha256",
           "lrat_bytes", "drat_trim", "cake_lpr")


def records(path):
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


def check_witness(row, k):
    n = row["N"]
    witness = row["witness"]
    if (row["k"] != k or any(type(x) is not int or not 1 <= x <= n for x in witness)
            or len(witness) != row["claimed_r"] or len(set(witness)) != len(witness)):
        raise ValueError(f"Invalid lower-bound witness at k={k}, N={n}")
    # Any progression has two distinct initial sites, both in the support.
    sites = set(witness)
    for first in sites:
        for second in sites:
            d = second - first
            if d > 0 and all(first + i * d in sites for i in range(2, k)):
                raise ValueError(f"Forbidden progression at k={k}, N={n}, start={first}, step={d}")


def check(table, archive_dir):
    original = {}
    for k, last_n in ((3, 77), (4, 67), (5, 102), (6, 80)):
        lengths = []
        for row in records(archive_dir.parent / f"g2_k{k}.jsonl"):
            check_witness(row, k)
            lengths.append(row["N"])
            if "cnf_sha256" not in row:
                if row.get("unsat") == "trivial (T>N)" and row["claimed_r"] == row["N"]:
                    continue
                raise ValueError(f"Missing nontrivial source hash at k={k}, N={row['N']}")
            key = k, row["N"]
            if row["k"] != k or key in original:
                raise ValueError(f"Duplicate or misfiled G2 source row {key}")
            original[key] = row
        if sorted(lengths) != list(range(1, last_n + 1)):
            raise ValueError(f"Missing or duplicate interval length in the k={k} witness ledger")

    reference = {}
    for row in records(archive_dir / "results.jsonl"):
        key = row["k"], row["N"]
        if key in reference:
            raise ValueError(f"Duplicate archived LRAT row {key}")
        reference[key] = row
    if len(original) != 312 or original.keys() != reference.keys():
        raise ValueError("G2 inputs and archived LRATs must cover the same 312 cases")

    seen = set()
    total = 0
    with table.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if reader.fieldnames != list(COLUMNS):
            raise ValueError(f"Unexpected columns in {table}")
        for fresh in reader:
            if None in fresh or any(value is None for value in fresh.values()):
                raise ValueError(f"Malformed case row at line {reader.line_num}")
            key = int(fresh["k"]), int(fresh["N"])
            if key in seen or key not in original:
                raise ValueError(f"Duplicate or unknown fresh case {key}")
            source, prior = original[key], reference[key]
            threshold = source["claimed_r"] + 1
            if (prior["claimed_r"] + 1 != threshold or prior["threshold"] != threshold
                    or int(fresh["threshold"]) != threshold):
                raise ValueError(f"Threshold mismatch at {key}")
            for column, expected in (
                    ("cnf_sha256", source["cnf_sha256"]),
                    ("drup_sha256", source["proof_sha256"]),
                    ("lrat_sha256", prior["lrat_sha256"]),
                    ("lrat_bytes", str(prior["lrat_bytes"])),
                    ("drat_trim", "VERIFIED"),
                    ("cake_lpr", "s VERIFIED UNSAT")):
                if fresh[column] != expected:
                    raise ValueError(f"{column} mismatch at {key}")
            if prior["cake_lpr"] != "s VERIFIED UNSAT" or prior["drat_trim"] != "VERIFIED":
                raise ValueError(f"Missing archived checker verdict at {key}")
            seen.add(key)
            total += prior["lrat_bytes"]
    if seen != original.keys():
        raise ValueError(f"Missing fresh cases: {sorted(original.keys() - seen)}")
    return dict(sorted(Counter(k for k, _ in seen).items())), total


def check_manifest(manifest, table, by_k, total):
    counts = {str(k): count for k, count in by_k.items()}
    # Windows checkouts may expand LF to CRLF in a text file.
    digest = sha256(table.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    expected = {"cases_tsv_sha256": digest, "cases": sum(by_k.values()),
                "cases_by_k": counts, "lrat_bytes": total,
                "lower_bound_witnesses_checked": 326, "trivial_upper_bound_rows": 14}
    for field, value in expected.items():
        if manifest.get(field) != value:
            raise ValueError(f"Published {field} differs from the checked case and witness tables")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, default=HERE / "cases.tsv")
    args = parser.parse_args()
    by_k, total = check(args.table, HERE.parent)
    if args.table == HERE / "cases.tsv":
        manifest = json.loads((HERE / "run.json").read_bytes())
        check_manifest(manifest, args.table, by_k, total)
    print(f"{sum(by_k.values())} finite cases, {total:,} LRAT bytes, cases by k = {by_k}")
