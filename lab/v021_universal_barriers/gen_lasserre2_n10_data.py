#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Verify exact scale-and-shift invariant 28-line intersection census for
`Lasserre2SharpN10.lean`: `L_2(H_3(N)) >= L_2^+(H_3(N)) >= N / 10` (`D = 60,000`).

Checks that:
1. All 28 lines (4 overlap + 12 3-AP + 12 shadow) have exact integer forms
   `A*(c - a) + B*(d - a) = C*(b - a)`.
2. Every non-parallel pair `(i, j)` with `i < 16` (`ov ∪ ap`), `j < 28`, `i < j`,
   normalized to `q > 0`, `q*(c-a) = p1*(b-a)`, `q*(d-a) = p2*(b-a)` with `p1 < p2`
   and `(p1, p2) != (0, q)`, either has `evalPointR10(q, p1, p2) == 0` OR lands on
   one of the 52 exact affine points `pts52`.
3. `sum(|evalPointR10(q, p1, p2)| for (q, p1, p2) in pts52) == 416 < 478 == R(e, e)` (margin +62!).
"""
from __future__ import annotations

from math import gcd
import json
from pathlib import Path


# Exact 28 lines: A*(c-a) + B*(d-a) = C*(b-a)  <=>  (-A-B+C)*a + (-C)*b + A*c + B*d = 0
# Let u = c - a, v = d - a, h = b - a > 0. Then A*u + B*v = C*h!
LINES_28: list[tuple[str, int, int, int]] = [
    # 0..3: 4 overlap lines
    ("c = a",              1,  0,  0),
    ("d = a",              0,  1,  0),
    ("c = b",              1,  0,  1),
    ("d = b",              0,  1,  1),
    # 4..15: 12 3-AP lines (exact order of crossCount in Lasserre2LinearBarrier)
    ("a + b = 2c",         2,  0,  1),
    ("a + b = 2d",         0,  2,  1),
    ("c + d = 2a",         1,  1,  0),
    ("c + d = 2b",         1,  1,  2),
    ("2a - b = c",         1,  0, -1),
    ("2b - a = c",         1,  0,  2),
    ("2a - b = d",         0,  1, -1),
    ("2b - a = d",         0,  1,  2),
    ("2c - d = a",         2, -1,  0),
    ("2d - c = a",        -1,  2,  0),
    ("2c - d = b",         2, -1,  1),
    ("2d - c = b",        -1,  2,  1),
    # 16..27: 12 shadow lines
    ("a + b = c + d",      1,  1,  1),  # smm (weight 2)
    ("2a - b = 2c - d",    2, -1, -1),  # pairEE 0
    ("2a - b = 2d - c",   -1,  2, -1),  # pairEE 1
    ("2b - a = 2c - d",    2, -1,  2),  # pairEE 2
    ("2b - a = 2d - c",   -1,  2,  2),  # pairEE 3
    ("b - a = d - c",     -1,  1,  1),  # gap eq (weight 2)
    ("d - c = 2(b - a)",  -1,  1,  2),  # gap 2x
    ("b - a = 2(d - c)",  -2,  2,  1),  # gap 1/2x
    ("2a + b = 2c + d",    2,  1,  1),  # w 0
    ("2a + b = c + 2d",    1,  2,  1),  # w 1
    ("a + 2b = 2c + d",    2,  1,  2),  # w 2
    ("a + 2b = c + 2d",    1,  2,  2),  # w 3
]


def eval_point_r10(q: int, p1: int, p2: int) -> int:
    """Exact residual rPair10 at (a, b, c, d) = (0, q, p1, p2) with q > 0, p1 < p2."""
    a, b, c, d = 0, q, p1, p2
    ov = int(a == c) + int(a == d) + int(b == c) + int(b == d)
    cross = (
        int(a + b == 2 * c) + int(a + b == 2 * d) + int(c + d == 2 * a) + int(c + d == 2 * b) +
        int(2 * a - b == c) + int(2 * b - a == c) + int(2 * a - b == d) + int(2 * b - a == d) +
        int(2 * c - d == a) + int(2 * d - c == a) + int(2 * c - d == b) + int(2 * d - c == b)
    )
    smm = int(a + b == c + d)
    pair_ee = (
        int(2 * a - b == 2 * c - d) + int(2 * a - b == 2 * d - c) +
        int(2 * b - a == 2 * c - d) + int(2 * b - a == 2 * d - c)
    )
    gap = 2 * int(b - a == d - c) + int(d - c == 2 * (b - a)) + int(b - a == 2 * (d - c))
    w = (
        int(2 * a + b == 2 * c + d) + int(2 * a + b == c + 2 * d) +
        int(a + 2 * b == 2 * c + d) + int(a + 2 * b == c + 2 * d)
    )
    sh = 2 * smm + pair_ee + gap + w
    q_val = 6 + 54 * ov - 6 * cross + sh
    pts = sorted({a, b, c, d})
    if len(pts) == 2:
        mu = 600
    elif len(pts) == 3:
        x, y, z = pts
        mu = 0 if x + z == 2 * y else 60
    else:
        assert len(pts) == 4
        x, y, z, t = pts
        has3 = (x + z == 2 * y) or (x + t == 2 * y) or (x + t == 2 * z) or (y + t == 2 * z)
        if has3:
            mu = 0
        else:
            smm4 = int(x + t == y + z)
            see4 = 0
            for (u0, u1), (v0, v1) in [((x, y), (z, t)), ((x, z), (y, t)), ((x, t), (y, z))]:
                for e1 in (2 * u0 - u1, 2 * u1 - u0):
                    for e2 in (2 * v0 - v1, 2 * v1 - v0):
                        if e1 == e2:
                            see4 += 1
            mu = 6 + 2 * smm4 + see4
    return mu - q_val


def main() -> None:
    diag = eval_point_r10(1, 0, 1)
    assert diag == 478, diag
    pts_set: set[tuple[int, int, int]] = set()
    for i in range(16):  # at least one line in ov ∪ ap (0..15)
        _, A1, B1, C1 = LINES_28[i]
        for j in range(i + 1, 28):
            _, A2, B2, C2 = LINES_28[j]
            det = A1 * B2 - A2 * B1
            if det == 0:
                continue
            num_u = C1 * B2 - C2 * B1
            num_v = A1 * C2 - A2 * C1
            if det < 0:
                det, num_u, num_v = -det, -num_u, -num_v
            g = gcd(det, gcd(abs(num_u), abs(num_v)))
            q, p1, p2 = det // g, num_u // g, num_v // g
            if p1 >= p2:
                continue
            if p1 == 0 and p2 == q:
                continue
            r = eval_point_r10(q, p1, p2)
            if r != 0:
                pts_set.add((q, p1, p2))
    pts52 = sorted(pts_set)
    tot = sum(abs(eval_point_r10(q, p1, p2)) for q, p1, p2 in pts52)
    print(f"Verified diag={diag}, |pts52|={len(pts52)}, sum|r|={tot}, margin={diag - tot:+d}")
    assert len(pts52) == 52 and tot == 416
    out = Path(__file__).resolve().parent / "lasserre2_n10_pts52.json"
    out.write_text(json.dumps({
        "diag": diag, "sum_abs_r": tot, "margin": diag - tot,
        "pts52": [{"q": q, "p1": p1, "p2": p2, "r": eval_point_r10(q, p1, p2)} for q, p1, p2 in pts52],
    }, indent=2) + "\n", encoding="utf-8")
    print(f"Saved {out}")


if __name__ == "__main__":
    main()
