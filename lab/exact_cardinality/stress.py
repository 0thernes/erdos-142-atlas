# SPDX-License-Identifier: Apache-2.0
"""Exact small checks of the fixed-cardinality transformation.

Run with Python >= 3.9, no third-party packages:
    python -B stress.py

Two overlapping 14-point sets U are each progression-free. On each U take
weight 4096 per subset of each size 9..13 and weight -1 on U itself. Add
the two signed measures with relative multipliers 1 and 2 to avoid uniform
singleton masses. The negative atoms contribute to the transformed moments.
All subsets are represented by bits indexed by their actual interval label.
The ground set V is the union of the two supports, so both labels and triples
can be recovered directly. Embedding V into [0,38) sets all unused bits to 0.

For a multilinear g, the average on the t-subsets of U has degree at
most deg(g) in t. Each squarefree monomial of degree j supported on U
averages to (t)_j/(14)_j. Others vanish. Interpolate g(U) as a linear
combination of layer averages. For each exponent k, weighted Cauchy-Schwarz
then bounds (14-m-2r)^k*g(U)^2 by a checked constant times the sum of
(|A|-m-2r)^k*g(A)^2 on positive layers. We test every exponent in PowerPSD,
plus ordinary positivity up to degree 2r and the linear localizer up to
degree 2r-1. All arithmetic uses integers and fractions. The signed input
is normalized by its total mass, which cancels from the final ratio.

These are regression tests of the finite transfer. They cannot certify the
existence of asymptotic input witnesses.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

BASE = (0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37)
SUPPORTS = (BASE, tuple(sorted((set(BASE) - {12}) | {21})))
V = tuple(sorted(set(BASE) | {21}))
LAYER_WEIGHT = 4096
LAYERS = tuple(range(9, 14))


def fall(x, k):
    result = 1
    for j in range(k):
        result *= x - j
    return result


def mask(xs):
    return sum(1 << i for i in xs)


def subsets(xs, k):
    return [mask(s) for s in combinations(xs, k)]


EDGES = [mask((i, j, k)) for i, j, k in combinations(V, 3) if i+k == 2*j]


def input_check(r, m):
    assert m >= 2*r > 0 and min(LAYERS) >= m + 2*r
    for k in range(2*r + 1):
        used = [t for t in LAYERS if (t-m-2*r)**k > 0]
        coeffs = [(-1)**(13-t)*comb(len(used), 14-t) for t in used]
        degree = max(r, 2*r-k)
        assert len(used) > degree
        for j in range(degree + 1):
            expected = sum(c * Fraction(fall(t, j), fall(14, j))
                           for c, t in zip(coeffs, used))
            assert expected == 1
        scale = sum(Fraction(c*c*(14-m-2*r)**k, comb(14, t)*(t-m-2*r)**k)
                    for c, t in zip(coeffs, used))
        assert 0 < scale < LAYER_WEIGHT
    assert EDGES and all(mask(U) & e != e for e in EDGES for U in SUPPORTS)
    # A signed mass that is too negative fails the shifted test on g=1.
    positive = sum(comb(14, t)*LAYER_WEIGHT*(t-m-2*r) for t in LAYERS)
    changed = 1 + positive // (14-m-2*r)
    assert positive - changed*(14-m-2*r) < 0


def input_matrices(r, m, layers, y):
    """Independent direct enumeration and exact checks of every shifted matrix."""
    n = len(V)
    positions = {v: i for i, v in enumerate(V)}
    def compact(S):
        return mask(i for v, i in positions.items() if S & (1 << v))

    weights = [0]*(1 << n)
    for mult, U in enumerate(SUPPORTS, 1):
        for t in LAYERS:
            for S in subsets(U, t):
                weights[compact(S)] += mult*LAYER_WEIGHT
        weights[compact(mask(U))] -= mult
    assert sum(weights) == 3*(LAYER_WEIGHT*sum(comb(14, t) for t in LAYERS)-1) > 0
    assert sorted(z for z in weights if z < 0) == [-2, -1]
    sizes = [bin(i).count('1') for i in range(1 << n)]

    def moments(f):
        z = [w*f(t) for w, t in zip(weights, sizes)]
        for i in range(n):
            b = 1 << i
            for S in range(1 << n):
                if not S & b:
                    z[S] += z[S | b]
        return z

    for s, family in enumerate(layers):
        direct = moments(lambda t: fall(m, s)*fall(t-s, 2*r-s))
        assert all(direct[compact(S)] == y[S] for S in family)
    rows = [compact(S) for family in layers[:r+1] for S in family]
    for k in range(2*r+1):
        z = moments(lambda t: (t-m-2*r)**k)
        if k == 0:
            assert all(z[compact(S)] >= 0 for S in layers[-1])
        active = [I for I in rows if z[I]]
        assert all(z[I | J] == 0 for I in rows if not z[I] for J in rows)
        assert positive_definite([[z[I | J] for J in active] for I in active])


def integer_moments(r, m):
    """Aggregate raw signed weights of supersets at each support size.

    A fixed s-subset of U has binom(14-s,t-s) supersets of size t.
    This orbit count includes both contributions on overlapping supports.
    """
    layers = [subsets(V, s) for s in range(2*r+1)]
    hosts = [mask(u) for u in SUPPORTS]
    values = {}
    total = 0
    for s, family in enumerate(layers):
        for S in family:
            c = sum(i+1 for i, host in enumerate(hosts) if S & host == S)
            entries = [(t, c*comb(14-s, t-s)*LAYER_WEIGHT) for t in LAYERS]
            entries.append((14, -c))
            assert sum(w for _, w in entries) >= 0
            # Fraction-free numerator for the tilted and thinned moments.
            v = sum(w*fall(m, s)*fall(t-s, 2*r-s) for t, w in entries)
            if not S:
                total = sum(w*fall(t, 2*r) for t, w in entries)
                assert total > 0 and v == total
            if c:
                assert entries[-1][1]*fall(m, s)*fall(14-s, 2*r-s) < 0
            assert v >= 0
            if any(S & e == e for e in EDGES):
                assert v == 0
            values[S] = v
    assert len({values[1 << i] for i in V}) >= 3
    assert sum(Fraction(values[1 << i], total) for i in V) == m
    return layers, values, total


def positive_definite(a):
    """Exact Sylvester test by symmetric fraction-free Bareiss elimination."""
    a = [row[:] for row in a]
    prev = 1
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                num = pivot*a[i][j] - a[k][i]*a[k][j]
                q, rem = divmod(num, prev)
                assert rem == 0
                a[i][j] = q
        prev = pivot
    return True


def check(r, m):
    input_check(r, m)
    layers, y, den = integer_moments(r, m)
    input_matrices(r, m, layers, y)
    top = layers[r]
    active = [A for A in top if y[A]]
    assert all(y[I | J] == 0 for I in top if not y[I] for J in top)
    rows = [S for L in layers[:r+1] for S in L]

    def consistent(z):
        return all(sum(z[S | (1 << i)] for i in V) == m*z[S]
                   for L in layers[:-1] for S in L)

    assert consistent(y)
    assert not consistent(y | {1: y[1]+1})
    counts = Counter()
    for I in top:
        for J in top:
            # Use bit counts available in Python 3.9 too.
            h = bin(I & J).count('1')
            counts[h] += 1
            for t in LAYERS + (14,):
                direct = fall(m, 2*r-h)*fall(t-2*r+h, h)
                terms = [comb(h, j)*fall(m, 2*r-j)*fall(t-m, j)
                         for j in range(h+1)]
                assert direct == sum(terms)
                if h:
                    assert direct != sum(terms[:-1])
    assert set(counts) == set(range(r+1))
    matrix = [[y[I | J] for J in active] for I in active]
    assert positive_definite(matrix)
    matrix[0][1] = matrix[1][0] = matrix[0][0] + matrix[1][1]
    assert not positive_definite(matrix)

    # The lifted rows prove PSD of the full matrix by congruence.
    lift_count = 0
    for i, family in enumerate(layers[:r]):
        for I in family:
            supersets = [K for K in top if I & K == I]
            for J in rows:
                assert sum(y[K | J] for K in supersets) == comb(m-i, r-i)*y[I | J]
                lift_count += 1
    print(f'r={r} m={m} powers=0..{2*r} denominator={den} active_top={len(active)}/{len(top)} '
          f'full_rows={len(rows)} lift_entries={lift_count} '
          f'overlap_counts={sorted(counts.items())}')


if __name__ == '__main__':
    for r, m in [(1, 2), (2, 4), (2, 5)]:
        check(r, m)
    print('Signed input, normalization, zeros, size, overlap, PSD and lift checks passed.')
    print('Rejected excessive negative weight, changed singleton, dropped term, bad off-diagonal.')
