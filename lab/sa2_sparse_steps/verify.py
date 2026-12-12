# SPDX-License-Identifier: Apache-2.0
"""Exact regression checks for Sparse steps suffice at round two (stdlib Python 3.9+)."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd

# Earlier project certificates in Interval142.tex, written as (weight, step, pin, pin).
SMALL = {
    3: [(2,4,6,8),(1,4,4,6),(3,5,5,10),(1,5,6,9)],
    5: [(1,2,6,10),(1,2,2,8),(3,2,5,10),(2,2,3,6),
        (10,2,6,8),(3,1,0,6),(3,2,2,10),(3,2,5,8)],
    7: [(15,3,15,18),(1,3,3,21),(3,2,8,9),(6,2,7,8),(2,3,18,21),
        (3,3,9,21),(3,1,12,13),(3,2,12,16),(3,2,7,14),(2,3,4,18),
        (2,3,7,21),(3,1,2,12),(4,3,6,15),(1,3,3,18),(3,1,1,13)]
}


def require(test, error):
    if not test:
        raise ValueError(error)


def rows(k):
    """Yield weight, first, step and unordered pins of each primitive row."""
    if k in SMALL:
        for w, d, u, v in SMALL[k]:
            yield w, 0, d, u, v
        return
    if k % 2 == 0:
        yield 1, 2-k, 2, 0, k
        yield 1, 1-k, 2, 0, k
        yield 1, 1-k, 1, 0, k
    else:
        h = k//2
        for j in range(1, k):
            yield 2, k, k, 0, 2*j
        for i in range(3, k+1):
            yield 2, 0, 2, 0, i*k
        for j in range(-h, h+1):
            if j:
                yield 1, (2-k)*k, 2*k, 0, 2*j
        for i in range(2-k, k+1, 2):
            if abs(i) != 1:
                yield 1, 1-k, 2, 0, i*k
        yield 2, 1-k, 1, 0, k
    for j in range(1, k):
        w = 1 if k % 2 == 0 else (2 if j % 2 else 6)
        yield w, 0, 1, 0, j
        yield w, 1, 1, 0, j


def lift(k, row):
    """Expand (sum X_e - 1) times two pinned literals in vacancy variables."""
    w, a, d, u, v = row
    edge = range(a, a+k*d, d)
    require(w > 0 and d > 0 and u != v, row)
    require(max(edge[-1], u, v)-min(a, u, v) <= 3*k*k, row)
    inside = tuple(t for t in (u, v) if t in edge)
    outside = frozenset((u, v)).difference(inside)
    coeff = Counter()
    for i in range(len(inside)+1):
        for subset in combinations(inside, i):
            sites = outside.union(subset)
            weight = w*(-1)**i
            coeff[sites] -= weight
            for t in edge:
                coeff[sites.union((t,))] += weight
    return len(inside), coeff


def check(k, data):
    # Project AFTER expansion. The expected identity in the three remaining
    # coordinates (total mass, singleton, pair) is h L - f U, divided by k-1.
    D, C = k*k-k+1, k*k-3*k+3
    Q = (k-1)*C+D
    total, counts = Counter(), Counter()
    for row in data:
        pins, poly = lift(k, row)
        counts[pins] += row[0]
        for sites, value in poly.items():
            key = len(sites)
            if key == 3:
                x, y, z = sorted(sites)
                t = min(y-x, z-y)
                g = gcd(t, z-x)
                key = (t//g, (z-x)//g)
            total[key] += value
    h, f = counts[0], counts[2]
    require(f > 0 and 4*(C*f-D*h) >= f, (k, "margin"))
    require(not any(v for key, v in total.items() if isinstance(key, tuple)), (k, "triple"))
    require([(k-1)*total[j] for j in range(3)] ==
            [-f*(k-1), -h*k+f*(k*(k-1)-(k-2)), h*D-f*C], (k, "projection"))
    require(total[0]*Q+total[1]*D+total[2]*k == 0, (k, "witness"))
    return sum(isinstance(t, tuple) for t in total)


def primal(k):
    # Test every pin assignment and every choice of pins that lie in the edge.
    D = k*k-k+1
    Q = k**3-3*k*k+5*k-2
    mass = [1, k-1, (k-1)*(k-2), (k-1)*(k-2)*(k-3)]
    atoms = {bits: mass[sum(bits)] for bits in product(range(2), repeat=3)}
    require(min(atoms.values()) >= 0 and sum(atoms.values()) == Q, k)
    for i, expected in enumerate((Q, D, k, 1)):
        require(sum(v for bits, v in atoms.items() if not any(bits[:i])) == expected, k)
    for bits in product(range(2), repeat=2):
        for mask in product(range(2), repeat=2):
            fixed = sum(a*b for a, b in zip(bits, mask))
            weight = atoms[bits+(0,)]+atoms[bits+(1,)]
            require((k-1-fixed)*weight >= (k-sum(mask))*atoms[bits+(1,)], k)
    return Fraction(Q-D, Q)


def check_padding():
    for k in range(3, 9):
        for n in range(1, 16):
            for step in range(1, 6):
                width = (k-1)*step
                size = width+n
                for start in range(size):
                    edge = [(start+j*step) % size for j in range(k)]
                    require(len(set(edge)) == k, "collision")
                    require(max(edge) >= n or edge == sorted(edge), "wrapped edge")


def main():
    check_padding()
    count = mutations = 0
    for k in range(3, 102):
        cert = list(rows(k))
        keys = check(k, cert)
        count += len(cert)
        value = primal(k)
        if k in SMALL:
            require(keys == {3: 3, 5: 7, 7: 21}[k], (k, keys))
        if k == 7:
            require(value == Fraction(186, 229), "wrong interval target")
        if k in (3, 4, 5, 7, 8, 9, 17, 18, 101):
            print(f"k={k:3d}   R={str(value):>14}   rows={len(cert):4d}   shapes={keys}")
        if k in (3, 4, 5, 7, 9):
            for i, row in enumerate(cert):
                modified = cert.copy()
                modified[i] = (row[0]+1, *row[1:])
                try:
                    check(k, modified)
                except ValueError:
                    mutations += 1
                else:
                    raise AssertionError((k, i, "accepted modified weight"))
    print(f"PASS 99 lengths, {count} lifted rows, {mutations} rejected weight mutations")
    print("Scope: finite arithmetic, shape and padding tests. Universal estimates are in the paper.")


if __name__ == "__main__":
    main()
