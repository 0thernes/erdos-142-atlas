#!/usr/bin/env python3
"""Replay two anchored cyclic Lasserre upper certificates using only integer arithmetic."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sys


def check(condition, message):
    if not condition:
        raise ValueError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def verify(data, p):
    check(p in (23, 29) and data["p"] == p, "unexpected modulus")
    H, basis, rows, reps, claimed = (
        data[k] for k in ("H", "basis", "terms", "orbits", "tot")
    )
    check(len(rows) == 2 and all(len(r) == len(basis) for r in rows), "row shape")
    check(all(type(v) is int for row in [H, basis, *rows, reps, claimed] for v in row),
          "noninteger data")
    check(all(0 < s < 1 << p for s in basis + reps), "out-of-range mask")
    check(H == [a for a in range(1, p) if pow(a, 11 if p == 23 else 7, p) == 1],
          "unexpected multiplier subgroup")
    points = range(p)

    def image(s, a, b=0):
        return sum(1 << ((a * i + b) % p) for i in bits(s))

    def free(s):
        # Distinct endpoints in the odd prime field have a third, distinct midpoint.
        return all(s & (1 << ((i+j) * ((p+1)//2) % p)) == 0
                   for i, j in combinations(bits(s), 2))

    # Enumerate all affine images. Completeness follows by sending any ordered
    # pair to (0, 1) and testing every choice of at most three additional points.
    check(reps[:2] == [1, 3], "singleton/pair order")
    orbit = {}
    for index, rep in enumerate(reps):
        check(bin(rep).count("1") <= 5 and free(rep), "invalid orbit representative")
        for a in range(1, p):
            for b in points:
                mask = image(rep, a, b)
                check(orbit.setdefault(mask, index) == index, "duplicate orbit")
    for k in range(4):
        for tail in combinations(range(2, p), k):
            mask = 3 | sum(1 << i for i in tail)
            check((mask in orbit) == free(mask), "missing normalized orbit")

    # Expand both polynomials in the ordinary Boolean quotient. Use distinct
    # images so the fixed singleton contributes exactly once per row.
    columns = {}
    for j, s in enumerate(basis):
        for t in {image(s, a) for a in H}:
            check(t not in columns, "overlapping multiplier classes")
            columns[t] = j
    expected = {m for m in orbit if m & 1 and bin(m).count("1") <= 3}
    check(columns.keys() == expected, "incomplete or invalid anchored basis")
    tot = [0] * len(reps)
    for s, i in columns.items():
        for t, j in columns.items():
            u = s | t
            if u in orbit:
                tot[orbit[u]] += sum(row[i] * row[j] for row in rows)
            else:
                check(not free(u), "unaccounted product")
    check(tot == claimed, "coefficient mismatch")
    check(tot[0] > 0 and all(v < 0 for v in tot[1:]), "wrong residual signs")
    den = -tot[1]
    num = den + (p - 1) * tot[0]
    bound = Fraction(num, den)
    check(bound < (Fraction(6901, 1000) if p == 23 else Fraction(8391, 1000)),
          "insufficient separation")
    counts = dict(sorted(Counter(bin(mask).count("1") for mask in reps).items()))
    return (f"p={p}  basis={len(basis)}  expanded={len(columns)}  orbits={counts}  "
            f"max residual={max(tot[2:])}  L3+ <= {num}/{den} = {bound}")


def main():
    for p in (23, 29):
        payload = Path(__file__).with_name(f"anchor{p}.json").read_text(encoding="utf-8")
        print(verify(json.loads(payload), p))
        if "--self-test" in sys.argv:
            for test in ("term", "orbit", "H", "tot"):
                bad = json.loads(payload)
                if test == "term":
                    bad["terms"][0][0] += 1
                elif test == "orbit":
                    bad["orbits"].pop()
                    bad["tot"].pop()
                elif test == "H":
                    bad["H"].pop()
                else:
                    bad["tot"][0] += 1
                try:
                    verify(bad, p)
                except ValueError:
                    continue
                raise AssertionError(f"accepted tampering at p={p}, {test}")
            print(f"p={p}  rejected 4/4 tamper tests")


if __name__ == "__main__":
    main()
