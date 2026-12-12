"""Exact affine orbit sum-of-squares verifier for the interval L2 limit.

Only the Python standard library is used. No sign constraint on the moments.
"""
import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path


def shape(points):
    """Canonical support up to rational translations, scalings and reflection."""
    if len(points) <= 1:
        return (0,) * len(points)
    if any(a + c == 2*b for a, b, c in combinations(points, 3)):
        return None
    delta = [b - a for a, b in zip(points, points[1:])]
    unit = gcd(*delta)
    gaps = tuple(d // unit for d in delta)
    return (0,) + min(gaps, gaps[::-1])


def load(path):
    with path.open('r', encoding='ascii') as stream:
        n, width, scale = map(int, stream.readline().split())
        if n < 8 or width <= 0 or scale <= 0:
            raise ValueError('invalid certificate dimensions or scale')
        rows = [tuple(map(int, line.split())) for line in stream]
    if len(rows) != 1+n+n*(n-1)//2 or any(len(row) != width for row in rows):
        raise ValueError('invalid Gram factor')
    return n, scale, rows


def check(path):
    n, scale, rows = load(path)
    denom = scale ** 2
    masks = [sum(1 << i for i in row) for k in range(3)
             for row in combinations(range(n), k)]
    # First collect distinct **unscaled** supports. This also gives the
    # coefficient mass needed for the quantitative finite-N error term.
    coeff = {masks[1]: denom}
    for i, (mask, h) in enumerate(zip(masks, rows)):
        for j in range(i+1):
            union = mask | masks[j]
            dot = sum(map(int.__mul__, h, rows[j]))
            coeff[union] = coeff.get(union, 0) + (1 if i == j else 2)*dot
    reduced = {}
    mass = 0
    for mask, value in coeff.items():
        points = []
        while mask:
            bit = mask & -mask
            points.append(bit.bit_length()-1)
            mask -= bit
        orbit = shape(points)
        if orbit is not None:
            reduced[orbit] = reduced.get(orbit, 0) + value
            if points:
                mass += abs(value)
    constant = reduced.pop(())
    residual = sum(map(abs, reduced.values()))
    bound = Fraction(constant+residual, denom)
    print('window', n, 'rows', len(rows), 'columns', len(rows[0]), 'scale', scale)
    print('nonempty orbits', len(reduced), 'mass', mass, 'constant', constant,
          'residual', residual, 'denominator', denom)
    print('density <=', bound, '<=', Fraction(-(-bound.numerator*10**9 // bound.denominator), 10**9))
    # The singleton coefficient may be moved to the left. Every nonempty
    # support of size >= 2 is a union of two pairs, possibly equal.
    # For n >= 8 the pair projection gives b <= 56a/125.
    r1 = reduced.pop((0,))
    r2 = reduced.pop((0, 1))
    tail = sum(map(abs, reduced.values()))
    lhs = 125*(denom - r1) - 56*max(0, r2+tail)
    if lhs <= 0:
        return bound
    refined = Fraction(125*constant, lhs)
    print('singleton', r1, 'pair', r2, 'higher absolute sum', tail)
    print('refined density <=', refined, '<=', Fraction(-(-refined.numerator*10**9 // refined.denominator), 10**9))
    return min(refined, bound)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('factor', type=Path)
    parser.add_argument('--below', type=Fraction)
    args = parser.parse_args()
    upper = check(args.factor)
    if args.below is not None and upper >= args.below:
        raise SystemExit('claimed strict bound does not follow from this factor')
