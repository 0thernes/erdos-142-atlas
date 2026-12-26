"""Standalone check using just tables.json and Python 3.10+.

The original Gram factors, orbit labels and affine product witnesses are not
needed. An integer triangular factor is reconstructed directly from the
printed moments. See CyclicGaps.tex for the proof and the complete tables.
"""
from functools import lru_cache
from itertools import combinations
import json
from math import isqrt
from pathlib import Path


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def factor(p, mu):
    basis = [sum(1 << i for i in t) for k in range(3) for t in combinations(range(p), k)]
    s = 10**7
    rows = []
    pivots = []
    for i, a in enumerate(basis):
        row = []
        for j in range(i+1):
            other = row if j == i else rows[j]
            value = s*s*(mu.get(a | basis[j], 0) - int(i == j))
            value -= sum(x*y for x, y in zip(row, other))
            if i == j:
                check(value > 0, "nonpositive pivot")
                pivots.append(value)
                row.append(isqrt(value))
            else:
                row.append(value // other[j])
        rows.append(row)
    # The remainders from divmod are all smaller than the corresponding
    # diagonal, so the shift by the identity pays for all off-diagonal terms.
    largest = max(row[i] for i, row in enumerate(rows))
    margin = s*s - (len(rows)-1)*largest
    check(margin > 0, "insufficient dominance")
    return min(pivots), largest, margin


def verify(p, table):
    check(p in (23, 29), "unsupported modulus")
    expected = {23: (69208495, 94875586135, 13750022385, 11, 221),
                29: (84286180, 146822797541, 17499266953, 7, 365)}
    v, n, q, order, count = expected[p]
    h = table["generator"]
    check(type(h) is int and 1 < h < p and pow(h, order, p) == 1, "generator")
    check(all(type(t) is int for key in ("moments", "squares")
              for row in table[key] for t in row), "noninteger")
    triples = {sum(1 << ((a+i*d) % p) for i in range(3))
               for a in range(p) for d in range(1, p)}

    def points(m):
        return tuple(i for i in range(p) if m >> i & 1)

    def image(xs, a, b):
        return sum(1 << ((a*x+b) % p) for x in xs)

    @lru_cache(None)
    def label(m):
        if any(t & m == t for t in triples):
            return None
        xs = points(m)
        if len(xs) < 2:
            return len(xs)
        # Normalize each ordered pair of distinct points to (0,1).
        return min(image(xs, r, -r*x)
                   for x in xs for y in xs if y != x for r in [pow(y-x, -1, p)])

    mu = {}
    for m, value in table["moments"]:
        check(0 <= m < 2**p and m.bit_count() <= 4 and label(m) is not None, "support")
        check(0 < value <= 10**7, "moment value")
        orbit = {image(points(m), a, b) for a in range(1, p) for b in range(p)}
        check(orbit.isdisjoint(mu), "overlapping orbits")
        mu.update(dict.fromkeys(orbit, value))
    check(mu.get(0) == 10**7, "normalization")
    check(sum(mu.get(1 << i, 0) for i in range(p)) == v, "singleton objective")
    cols = {}
    for m, c, d in table["squares"]:
        check(0 < m < 2**p and m & 1 and m.bit_count() <= 3, "column")
        orbit = {image(points(m), pow(h, j, p), 0) for j in range(order)}
        check(orbit.isdisjoint(cols), "overlapping columns")
        cols.update(dict.fromkeys(orbit, (c, d)))
    check(len(cols) == count, "column count")
    totals = {}
    for a, (c, d) in cols.items():
        for b, (u, w) in cols.items():
            j = label(a | b)
            if j is not None:
                totals[j] = totals.get(j, 0) + c*u + d*w
    c = totals.pop(1)
    check(totals.pop(3) == -q and q+(p-1)*c == n, "dual leading terms")
    check(max(totals.values()) < 0 and n*10**7 < q*v, "dual remainder or gap")
    pivot, largest, margin = factor(p, mu)
    print(f"{p}: {len(mu)} nonzero moments, minimum radicand {pivot}, "
          f"largest diagonal {largest}, dominance margin >= {margin}")
    print(f"    {count**2} ordered products, C={c}, Q={q}, "
          f"{len(totals)} residual classes, largest coefficient {max(totals.values())}")
    print(f"    {n}/{q} < {v}/10000000, cross-product difference {q*v-n*10**7}")
    return mu


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("tables.json").read_bytes())
    for prime in (23, 29):
        verify(prime, data[str(prime)])
