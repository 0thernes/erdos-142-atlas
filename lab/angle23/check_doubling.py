"""Check the cutoff doubling data using only exact integer operations.

The upper bounds in ROWS are imported Atlas results, identified by BOUND_ZOO.csv
IDs. This script rechecks the matching periodic lower witnesses and division.
It does not replay the large upper-bound certificates.
"""
from __future__ import annotations

import argparse
import csv
import json
from fractions import Fraction as F
from pathlib import Path

# (start, end, upper bound, Atlas ID, period, occupied residues).
# Sources of lower witnesses, in order:
#   grok-dossier/beta_ladder/ladder.json (26, 27, 28, 29, 37)
#   lab/astra_prefix_crosscheck/cutoff39.md
#   lean/Cutoff{52,65,69}Plateau.lean and lean/CutoffFrontierV021.lean
W = (0, 1, 3, 4, 9, 10, 12, 13)
ROWS = (
    (26, 26, F(8, 27), "B052", 27, W),
    (27, 27, F(2, 7), "ASB10", 28, W),
    (28, 28, F(8, 29), "ASB11", 29, W),
    (29, 36, F(10, 37), "ASB12", 37, (0, 1, 3, 7, 17, 24, 25, 28, 29, 35)),
    (37, 38, F(10, 39), "ASB13", 39, (0, 1, 3, 7, 17, 25, 26, 29, 30, 37)),
    (39, 51, F(3, 13), "ASB14", 52, (0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43)),
    (52, 64, F(14, 65), "NW11B1", 65,
     (0, 1, 7, 8, 17, 18, 21, 22, 31, 32, 38, 39, 51, 53)),
    (65, 68, F(14, 69), "NW14B1", 69,
     (0, 4, 9, 11, 17, 20, 27, 28, 35, 38, 44, 46, 51, 55)),
    (69, 84, F(1, 5), "NW14B2", 85,
     (0, 2, 6, 11, 13, 14, 18, 29, 32, 33, 38, 39, 41, 42, 54, 61, 77)),
    (85, 90, F(5, 26), "AG21B8", 91,
     (0, 5, 9, 12, 14, 20, 30, 33, 34, 37, 39, 47, 49, 53, 83, 88, 90)),
)


def require(ok: bool, message: object) -> None:
    if not ok:
        raise ValueError(message)


def ladder() -> dict[int, tuple[F, F]]:
    out = {}
    for a, b, upper, ref, p, seq in ROWS:
        support = set(seq)
        require(len(support) == len(seq) > 0 and 0 <= min(seq) <= max(seq) < p, ref)
        require(b + 1 == p, ref)
        for x in support:
            for d in range(1, b + 1):
                if (x + d) % p in support and (x + 2*d) % p in support:
                    raise ValueError((ref, "forbidden triple", x, d))
        lower = F(len(seq), p)
        require(0 < lower <= upper and (lower == upper) == (b <= 84), ref)
        for k in range(a, b + 1):
            require(k not in out, (ref, "overlap", k))
            out[k] = lower, upper
    require(list(out) == list(range(26, 91)), "missing or unordered cutoff")
    return out


def check(table: Path, atlas: Path | None) -> None:
    bounds = ladder()
    expected = [["D", "beta_D", "beta_2D_lo", "beta_2D_hi", "Q_lo", "Q_hi"]]
    for d in range(26, 46):
        base, hi = bounds[d]
        require(base == hi > 0, d)
        lo2, hi2 = bounds[2*d]
        expected.append(list(map(str, (d, base, lo2, hi2, lo2/base, hi2/base))))
    with table.open(encoding="utf-8", newline="") as stream:
        got = list(csv.reader(stream))
    require(len(got) == len(expected), "row count")
    for index, (row, want) in enumerate(zip(got, expected), 1):
        require(row == want, (index, row, want))
    # Independent comparisons across the last exact plateau and the first
    # three enclosures. Every admissible quotient lies strictly between the
    # two exact ranges. Both endpoint differences are exact rationals.
    ratios = {int(row[0]): (F(row[4]), F(row[5])) for row in got[1:]}
    early = max(ratios[d][1] for d in range(26, 39))
    late = min(ratios[d][0] for d in range(39, 43))
    require((early, late) == (F(259, 325), F(13, 15)), "plateau extrema")
    for d in range(43, 46):
        lo, hi = ratios[d]
        require(early < lo <= hi < late, ("separation", d))
        require((ratios[42][0] - hi, ratios[42][1] - lo) ==
                (F(1, 30), F(2, 35)), ("drop interval", d))
    if atlas:
        # Independently compare with the Atlas output, never used as input.
        with atlas.open(encoding="utf-8") as stream:
            data = json.load(stream)
        rows = data["doubling"]
        for d, base, _, _, lo, hi in expected[1:]:
            matches = [r for r in rows if r["D"] == int(d)]
            require(len(matches) == 1, ("Atlas row", d))
            row = matches[0]
            require((row["beta_D"], row["ratio_lower"], row["ratio_upper"]) ==
                    (base, lo, hi) and row["exact"] is (lo == hi), ("Atlas ratio", d, row))
    print("PASS: 10 periodic witnesses, 17 exact quotients, 3 enclosures, strict separation")
    print("Upper bounds imported from the Atlas, no upper-certificate replay.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, default=Path(__file__).with_name("doubling.csv"))
    parser.add_argument("--atlas", type=Path, help="optional beta_decay.json comparison")
    args = parser.parse_args()
    check(args.table, args.atlas)
