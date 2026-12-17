"""Independent rational check of the fourteen winding paths in the paper.

Run with Python 3.9 or newer. If a TeX source is given as an argument, the
fourteen table lines must also match the checked data. Uses only the
standard library. No external solver or Lean installation is needed.
"""

from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import re
import sys


TABLE = (
    ("00001", "4306"),
    ("12222", "1033"),
    ("12234", "0031 3304 2102 3002"),
    ("11222", "0122 1022"),
    ("11233", "0335 1213 3304 4517"),
    ("11223", "0122 0223 1213 2203 2102"),
    ("12233", "0021 0122 0223 3304 2102 1213"),
    ("01111", "3417"),
    ("11122", "0133"),
    ("00111", "2102 2315"),
    ("00122", "2102 3304 3002 0031"),
    ("00123", "4104 2235 2113 0122"),
    ("00112", "2102 3315 1213 3304 2001 1335 0021 0122"),
    ("12344", "1213 2113 3326 3013 2102 3002"),
)

# Each tuple encodes a*x + b*y + c*z <= d.
CUBE = (
    (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1),
    (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0),
)


def vertices(planes):
    """Return distinct feasible vertices via integer determinants."""
    result = set()
    for (a, b, c, d), (e, f, g, h), (r, s, t, u) in combinations(planes, 3):
        det = a*(f*t-g*s) + b*(g*r-e*t) + c*(e*s-f*r)
        if not det:
            continue
        x = d*(f*t-g*s) + b*(g*u-h*t) + c*(h*s-f*u)
        y = d*(g*r-e*t) + a*(h*t-g*u) + c*(e*u-h*r)
        z = d*(e*s-f*r) + a*(f*u-h*s) + b*(h*r-e*u)
        if det < 0:
            x, y, z, det = -x, -y, -z, -det
        if all(i*x + j*y + k*z <= l*det for i, j, k, l in planes):
            result.add((Fraction(x, det), Fraction(y, det), Fraction(z, det)))
    return result


def verify_path(winding, point):
    x, y, z = point
    h = tuple(map(int, winding))
    lower = [v + (v % 2)*(1-y) for v in h]
    upper = [v + (z if v % 2 else x) for v in h]
    step = max([Fraction(0)] + [
        (lower[j] - upper[i])/(j-i) for i, j in combinations(range(5), 2)
    ])
    start = max(lower[i] - i*step for i in range(5))
    if not (step <= 1 and all(
        lower[i] <= start + i*step <= upper[i] for i in range(5)
    )):
        raise ValueError(("failed row", winding, point, start, step))


def check():
    cases = []
    total = 0
    for k, (winding, codes) in enumerate(TABLE):
        p = [int(c) % 2 for c in winding]
        cost = p[0] + p[4] - 2*p[2]
        if (1 if k < 7 else -1)*cost <= 0:
            raise ValueError(("incorrect cost", winding))
        tests = tuple(tuple(map(int, word)) for word in codes.split())
        cases.append(tests)
        region = CUBE + ((-5, -5, -5, -11),) + tuple(
            tuple(-v for v in test) for test in tests
        )
        points = vertices(region)
        if not points:
            raise ValueError(("empty region", winding))
        for point in points:
            verify_path(winding, point)
        total += len(points)

    counts = []
    for half in (cases[:7], cases[7:]):
        count = 0
        for choice in product(*half):
            for point in vertices(CUBE + choice):
                if 5*sum(point) > 11:
                    raise ValueError(("coverage failure", choice, point))
            count += 1
        counts.append(count)
    if (total, *counts) != (107, 960, 1536):
        raise ValueError(("unexpected certificate size", total, counts))
    print(f"PASS. 14 winding paths, {total} vertex tests, "
          f"{counts[0]} positive and {counts[1]} negative coverage tests.")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        source = Path(sys.argv[1]).read_text(encoding="utf-8")
        lines = re.findall(
            r"\\mathtt\{([0-9]{5})\}\$\s*&\s*\\texttt\{([0-9 ]+)\}", source
        )
        if tuple(lines) != TABLE:
            raise ValueError("The paper's winding table differs from the checked data.")
    check()
