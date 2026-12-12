#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact affine dual. No floating point, optimization package or network."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
TARGET = Fraction(7776, 20165)
WIDTH = 30
COUNT = 35


def canonical(sites):
    s = sorted(set(sites))
    if len(s) <= 1:
        return tuple(s if not s else [0])
    if any(i+k == 2*j for i,j,k in combinations(s, 3)):
        return None
    gaps = [v-u for u,v in zip(s, s[1:])]
    divisor = gcd(*gaps)
    q = tuple(x // divisor for x in gaps)
    return min(q, q[::-1])


def check(rows):
    if len(rows) != COUNT:
        raise ValueError("row count")
    total = Counter()
    max_site = 0
    for row in rows:
        if len(row) != 7 or not all(type(x) is int for x in row):
            raise ValueError("integer row format")
        weight, a, d, x, y, z, mask = row
        edge = (a, a+d, a+2*d)
        u = (x, y, z)
        if not (weight > 0 and d > 0 and x < y < z and 0 <= mask < 8
                and min(edge+u) >= 0 and max(edge+u) <= WIDTH):
            raise ValueError("invalid lift")
        max_site = max(max_site, *edge, *u)
        pos = [v for i,v in enumerate(u) if mask & (1 << i)]
        neg = [v for v in u if v not in pos]
        for r in range(len(neg)+1):
            for part in combinations(neg, r):
                sites = pos + list(part)
                coefficient = weight * (-1)**r
                total[canonical(sites)] += 2*coefficient
                for v in edge:
                    total[canonical(sites+[v])] -= coefficient
    # Any term containing an arithmetic progression vanishes by lifting
    # on the other two points and, if present, the fourth site.
    total.pop(None, None)
    constant = total.pop(())
    slope = -total.pop((0,))
    residues = {k: v for k,v in total.items() if v}
    if residues != {(2,9,12): -54} or max_site != WIDTH or slope <= 0 or Fraction(constant, slope) != TARGET:
        raise ValueError((constant, slope, residues))
    return constant, slope


def main():
    rows = json.loads((HERE/"upper.json").read_text(encoding="utf-8"))
    c, s = check(rows)
    print(f"{len(rows)} lifts on [0,{WIDTH}]. Sum = {c} - {s} a - 54 y(0,2,11,23). Upper = {TARGET}.")
    for col, bad in ((0, rows[0][0]+1), (2, 0), (4, rows[0][3]), (6, 8)):
        altered = [row.copy() for row in rows]
        altered[0][col] = bad
        try:
            check(altered)
        except (KeyError, ValueError):
            continue
        raise RuntimeError(f"accepted corrupted column {col}")
    print("Four corruption tests rejected.")


if __name__ == "__main__":
    main()
