"""Independent integer replay of an affine-invariant 3-AP Lasserre-2 bound.

The file contains n, rank and D followed by integer rows of H. Row labels
are the empty set, singletons, then lexicographic pairs from range(n).
With y_empty = 1, y_singleton = a, and M[I,J] = y_(I union J), the PSD
inequality <H H^T, M> >= 0 gives

    D^2 a <= c_empty + sum_T r_T y_T <= c_empty + sum_T |r_T|.

Here T ranges over nonempty affine classes, forbidden supports vanish,
and r_T includes D^2 in the singleton class. The last step only needs
|y_T| <= 1, so higher moments may be negative. This checks the inequality
for affine-invariant moments. Transferring it to intervals is a separate
averaging argument.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from operator import mul
from pathlib import Path


def integers(line, count, line_no):
    fields = line.split()
    if len(fields) != count:
        raise ValueError(f"line {line_no} requires {count} integers, got {len(fields)}")
    for field in fields:
        digits = field[1:] if field.startswith(("+", "-")) else field
        if not digits.isdecimal():
            raise ValueError(f"invalid integer on line {line_no}")
    return tuple(map(int, fields))


def read_rows(path):
    with path.open(encoding="ascii") as stream:
        n, rank, scale = integers(stream.readline(), 3, 1)
        if n < 8 or min(rank, scale) <= 0:
            raise ValueError("need n >= 8 with positive rank and D")
        rows = []
        for size in (0, 1, 2):
            for support in combinations(range(n), size):
                vector = integers(stream.readline(), rank, len(rows) + 2)
                rows.append((frozenset(support), vector))
        if stream.read().strip():
            raise ValueError("unexpected data after the final pair")
    return n, rank, scale, rows


def shape(support):
    """Classify by primitive consecutive gaps up to reversal.

    The empty tuple denotes the singleton orbit. The empty support is
    handled separately, and None denotes a support containing a 3-AP.
    """
    points = sorted(support)
    if len(points) == 1:
        return ()
    if any(b - a == c - b for a, b, c in combinations(points, 3)):
        return None
    gaps = [b - a for a, b in zip(points, points[1:])]
    divisor = gcd(*gaps)
    primitive = tuple(d // divisor for d in gaps)
    return min(primitive, primitive[::-1])


def verify(path):
    n, rank, scale, rows = read_rows(path)
    denominator = scale * scale
    constant = sum(x * x for x in rows[0][1])
    residual = Counter({(): denominator})
    for i in range(1, len(rows)):
        support_i, h_i = rows[i]
        for j in range(i + 1):
            support_j, h_j = rows[j]
            key = shape(support_i | support_j)
            if key is not None:
                dot = sum(map(mul, h_i, h_j))
                residual[key] += dot if i == j else 2 * dot
    error = sum(abs(v) for v in residual.values())
    numerator = constant + error
    bound = Fraction(numerator, denominator)
    high = sum(abs(z) for k,z in residual.items() if len(k) >= 2)
    left = 125 * (denominator - residual[()]) - 56 * max(0, residual[(1,)] + high)
    refined = Fraction(125 * constant, left) if left > 0 else bound
    return {
        "refined": str(refined),
        "higher_l1": high,
        "pair_residual": residual[(1,)],
        "n": n,
        "rank": rank,
        "D": scale,
        "classes_nonempty": len(residual),
        "constant_num": constant,
        "singleton_residual_num": residual[()],
        "residual_l1_num": error,
        "upper_num": numerator,
        "upper_den": denominator,
        "bound": f"{bound.numerator}/{bound.denominator}",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(verify(args.certificate), indent=2))
    except (OSError, ValueError, OverflowError) as exc:
        parser.error(str(exc))
