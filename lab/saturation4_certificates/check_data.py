"""Cross-check four-term saturation data, with optional full replay of the projected counts."""
import argparse
import json
from itertools import combinations
from pathlib import Path

from verify import enumerate_supports, maximal

HERE = Path(__file__).resolve().parent


def fixed_count(n, size):
    """Enumerate symmetric supports directly from pairs, without a SAT solver."""
    middle = n // 2 + 1
    if n % 2 == 0 and size % 2:
        return 0
    center = [middle] if size % 2 else []
    return sum(maximal(n, [*left, *(n + 1 - x for x in left), *center])
               for left in combinations(range(1, n // 2 + 1), size // 2))


def check(recount=False):
    rows = json.loads((HERE / "counts.json").read_text(encoding="utf-8"))
    if [r["n"] for r in rows] != list(range(25, 36)):
        raise ValueError("Expected one minimizer census for each length 25 through 35.")
    for row in rows:
        n, size = row["n"], row["minimum"]
        if (len(row["witness"]) != size or not maximal(n, row["witness"])
                or fixed_count(n, size) != row["reflection_fixed"]
                or row["minimizers"] + row["reflection_fixed"] != 2 * row["reflection_orbits"]):
            raise ValueError(f"Invalid census at length {n}.")
        if recount and row != enumerate_supports(n, size):
            raise ValueError(f"The SAT census differs at length {n}.")
    native = json.loads((HERE / "intervals.json").read_text(encoding="utf-8"))
    if [r["n"] for r in native] != list(range(45, 55)):
        raise ValueError("Expected one native witness for each length 45 through 54.")
    for row in native:
        if len(row["witness"]) != row["minimum"] or not maximal(row["n"], row["witness"]):
            raise ValueError(f"Invalid native witness for {row['n']}.")
    print(f"{len(rows)} reflection counts and {len(rows)+len(native)} witnesses verified.")
    if recount:
        print(f"All {len(rows)} SAT minimizer counts and least-mask witnesses reproduced.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--recount", action="store_true")
    check(p.parse_args().recount)
