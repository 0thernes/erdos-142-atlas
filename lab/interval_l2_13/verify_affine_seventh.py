"""Exact all-interval m=7 affine SOS certificate. Python 3, standard library.

Run python -B verify_affine_seventh.py.  See PROOF.md for the support reduction
and the group translation argument. No tolerance, solver or numerical library.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations


def require(test, message):
    if not test:
        raise ValueError(message)


def orbit_forms(s):
    # Homogeneous forms up to sign. The arguments here are all primitive.
    return sorted({max(t, tuple(-x for x in t)) for t in permutations(s)})


A = orbit_forms((1, 1, -1, -1))
B = orbit_forms((1, -1, 2, -2))
AP = orbit_forms((1, 1, -2, 0))
OVERLAP = [(1, 0, 0, -1), (1, 0, -1, 0), (0, 1, -1, 0), (0, 1, 0, -1)]
ID = (Q(0), Q(1))


def candidates():
    """Intersect the overlap and AP lines with all exceptional lines."""
    points = set()
    for _, a, b, c in OVERLAP + AP:
        for _, d, e, f in OVERLAP + AP + A + B:
            det = b * f - c * e
            if det:
                x, y = Q(c * d - a * f, det), Q(a * e - b * d, det)
                if x < y:
                    points.add((x, y - x))
    return points


def moment(xs):
    u = sorted(set(xs))
    if any(a + c == 2 * b for a, b, c in combinations(u, 3)):
        return 0
    if len(u) < 4:
        return 4 * 7 ** (4 - len(u))
    return 4 + sum(w * (sum(i * t for i, t in zip(form, u)) == 0)
                   for forms, w in [(A, 2), (B, 1)] for form in forms)


def features(row):
    v = Counter({('mass', 0): 7 ** (2 - len(row))})
    for a in row:
        v['mid', a] += 2 * 7 ** (2 - len(row))
        v['end', a] += 4 * 7 ** (2 - len(row))
    if len(row) == 2:
        a, b = row
        v['mid', Q(a + b, 2)] -= 1
        v['end', 2 * a - b] -= 1
        v['end', 2 * b - a] -= 1
        v['gap', b - a] += 1
        v['gap', Q(b - a, 2)] += 1
        v['mix', 2 * a + b] += 1
        v['mix', a + 2 * b] += 1
    return v


def residual(e, f):
    u, v = features(e), features(f)
    weights = {'mass': 4, 'mid': 2}
    return moment(e + f) - sum(weights.get(key[0], 1) * z * v[key] for key, z in u.items())


def quotient(g, h):
    x, t = g
    y, s = h
    return ((y - x) / t, s / t)


def orbit(g):
    x, t = g
    r = (1 - x - t, t)
    return {g, r, quotient(g, ID), quotient(r, ID)}


def rep(g):
    return min(orbit(g))


# Coefficients of squares times the integer weights, at shifts id, g, h.
# Shifts are (offset, scale). The last row is a binomial.
CERT = [
    (14, -1, 2, -1, (-1, 1), (-2, 2)),
    (5, 2, -1, -1, (-1, 1), (1, 1)),
    (36, 2, -1, -1, (-1, 1), (Q(1, 2), Q(1, 2))),
    (12, -1, 1, -1, (-1, 1), (Q(1, 3), Q(1, 3))),
    (8, 2, -1, -1, (-2, 2), (-1, 2)),
    (10, -1, 2, -1, (-2, 2), (-2, 4)),
    (6, -1, -1, 2, (-2, 2), (-3, 5)),
    (4, -1, 2, -1, (-2, 2), (Q(-1, 2), 1)),
    (26, 2, -1, -1, (0, Q(1, 2)), (-1, 2)),
    (12, -1, 1, -1, (0, Q(1, 2)), (Q(-1, 3), Q(2, 3))),
    (6, -1, 2, -1, (0, Q(1, 2)), (-2, 1)),
    (1, -1, -1, 2, (2, 1), (Q(1, 2), 2)),
    (24, 1, 1, 0, (-1, Q(3, 2)), (0, 1)),
]


def expand(cert):
    result = Counter()
    for weight, a, b, c, g, h in cert:
        require(weight > 0 and g[1] > 0 and h[1] > 0, 'bad weight or shift')
        r = [(ID, a), (tuple(map(Q, g)), b), (tuple(map(Q, h)), c)]
        for u, s in r:
            for v, t in r:
                if s * t:
                    result[rep(quotient(u, v))] += weight * s * t
    return {g: x for g, x in result.items() if x}


def main():
    require((len(A), len(B), len(AP)) == (3, 12, 12), 'form count')
    points = candidates()
    row = {g: r for g in points if (r := residual((0, 1), (g[0], sum(g))))}
    require(len(row) == 53 and row[ID] == 136, 'support or diagonal')
    require(sum(abs(r) for g, r in row.items() if g != ID) == 212, 'absolute sum')
    target = Counter()
    for g, r in row.items():
        require(all(row.get(h) == r for h in orbit(g)), 'asymmetric residual')
        target[rep(g)] += 6 * r
    require(len(target) == 16 and dict(target) == expand(CERT), 'coefficient mismatch')
    require(dict(target) != expand(CERT[:-1]), 'missing binomial undetected')
    # Additional cross-check on an actual finite restriction. This is not
    # used in the general proof, which works on all rational pairs.
    sites = list(range(17))
    rows = [()] + [(i,) for i in sites] + list(combinations(sites, 2))
    for e in rows:
        for f in rows:
            expected = 0
            if len(e) == len(f) == 2:
                g = quotient((Q(e[0]), Q(e[1] - e[0])), (Q(f[0]), Q(f[1] - f[0])))
                expected = row.get(g, 0)
            require(residual(e, f) == expected, f'finite restriction mismatch {e}, {f}')
    print(f'PASS {len(points)} candidates, 53 nonzero shifts, 16 orbits, 13 squares')
    print('PASS residual diagonal 136, off-diagonal absolute sum 212, SOS coefficient error 0')
    print('PASS omitted square rejected, all 23716 moment entries checked at N=17')


if __name__ == '__main__':
    main()
