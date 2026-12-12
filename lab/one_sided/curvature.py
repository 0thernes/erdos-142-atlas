"""Check one-sided interpolation bounds for the pinned step-61 witness.

Run with Python 3.10+ and the path to new_witness.bin. This script checks
derivative bounds, independently of the nodal integral replay.
"""

import argparse
import hashlib
import sys
from array import array
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path


SHA256 = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"
N, M = 32768, 128
LO, HI = F(-3, 8), F(5, 8)
TL, TH = F(-5, 4), F(3, 4)
A = F(336557, 500000)
K = F(4679, 16384)
R = K + F(1, 256)
G, E = A * (1 / (2 * K) - 2), F(-1711, 10**6)
H, C, D0 = F(1723, 10**6), F(916, 10**6), F(-26, 10**6)
BREAKS = (LO, F(0), F(1, 4), K, R, HI)


def require(test, label):
    if not test:
        raise ValueError(label)


def displacement(s, t, strip):
    # Adjacent formulas are separately evaluated on their shared boundary.
    if strip < 2:
        return G * s + E * t
    if strip == 2:
        return (G + 2 * A) * s - A / 2 + E * t
    if strip == 3:
        return E * t + 256 * (s - K) * (H * t + C * R + D0)
    return (E + H) * t + C * s + D0


def geometry():
    """Bound endpoint ranges by the corners of the multi-affine pieces."""
    require(all(((x - LO) * N).denominator == 1 for x in BREAKS), "s grid")
    left_a = []
    for i, (left, right) in enumerate(zip(BREAKS, BREAKS[1:])):
        for t in (TL, TH):
            if i:
                require(displacement(left, t, i) == displacement(left, t, i - 1),
                        "matching boundary values")
            for s in (left, right):
                v = displacement(s, t, i)
                low = v - A / 3
                high = low + 2 * A * (F(1, 2) + min(s, 0))
                end = 2 * A / 3 - 2 * v
                start = end - 4 * A * max(0, min(F(1, 4), s))
                require(LO <= low <= high <= HI and LO <= start <= end <= HI,
                        "integration domain")
                require(low <= 0, "A range")
                if i == 0:
                    require(start == end, "empty second integral")
                    left_a.append(low)
                else:
                    require(high >= R and end >= R, "B and D ranges")
                if i >= 2:
                    require(start <= 0, "E range")
    return floor((min(left_a) - LO) * N), ceil((max(left_a) - LO) * N)


def index(s):
    return int((s - LO) * N)


def check_witness(path, left_a):
    raw = path.read_bytes()
    require(len(raw) == 8 * (N + 1) * (M + 1), "witness length")
    require(hashlib.sha256(raw).hexdigest() == SHA256, "witness SHA-256")
    f = array("q")
    require(f.itemsize == 8, "signed integer width")
    f.frombytes(raw)
    if sys.byteorder != "little":
        f.byteswap()
    require(0 < min(f) and max(f) <= 10**10, "witness value bounds")

    ls = lt = 0
    neg_min = a_min = 10**20
    global_min = 0
    tail_max = -10**20
    zero, tail = index(0), index(R)
    for j in range(M + 1):
        row = f[j * (N + 1):(j + 1) * (N + 1)]
        slopes = [(b - a) * N for a, b in zip(row, row[1:])]
        global_min = min(global_min, min(slopes))
        ls = max(ls, max(slopes), -global_min)
        neg_min = min(neg_min, min(slopes[:zero]))
        a_min = min(a_min, min(slopes[left_a[0]:left_a[1]]))
        tail_max = max(tail_max, max(slopes[tail:]))
        if j:
            lt = max(lt, max(abs(x - y) for x, y in zip(prev, row)) * (M // 2))
        prev = row
    require((ls, lt) == (15832645632, 15441088), "coordinate slope bounds")
    require(neg_min >= 11 * 10**9 and a_min >= 14 * 10**9, "lower endpoint slopes")
    require(global_min >= -13 * 10**7 and tail_max <= 0, "remaining slopes")
    print(f"Ls={ls} Lt={lt} min_global={global_min} min_left={neg_min} "
          f"min_A={a_min} max_tail={tail_max}")
    return ls, lt


def errors(ls, lt):
    """Upper bounds for chord minus function. Negative curvature is harmless."""
    # s <= 0. Only [A,B] contributes.
    ms = (ls * (G + 2 * A)**2 - 14 * 10**9 * G**2) / (2 * A)
    ms += lt * (abs(G) + abs(G + 2 * A)) / A
    mt = (ls - 14 * 10**9) * E**2 / (2 * A)
    left = max(F(0), ms) / (8 * N**2) + max(F(0), mt) / (2 * M**2)

    # 0 <= s <= 1/4. The only possible positive square term comes from E.
    p, q = 11 * 10**9, 13 * 10**7
    ms = q * (-2 * G - 4 * A)**2 / (4 * A)
    ms += lt * (4 * abs(G) + abs(-2 * G - 4 * A)) / A
    mt = (-p + 2 * q) * E**2 / (2 * A)
    require(mt <= 0, "middle t curvature")
    middle = ms / (8 * N**2)

    # s >= 1/4. The s and t endpoint derivatives are (x,x,-2x,-2x).
    # Bound -u*x^2 + b*|x| by completing the square, including inside [K,R].
    u, b = 3 * p / (2 * A), 6 * lt / A
    right = b**2 / (4 * u * 8 * N**2)
    require(left < 2 and middle < F(4, 100) and right < F(23, 10**6),
            "one-sided chord errors")
    print(f"Chord excess on [-3/8,0] <= {left}")
    print(f"Chord excess on [0,1/4] <= {middle}")
    print(f"Chord excess on [1/4,5/8] <= {right}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    args = parser.parse_args()
    ls, lt = check_witness(args.witness, geometry())
    errors(ls, lt)
    print("PASS one-sided interpolation allowance 2")


if __name__ == "__main__":
    main()
