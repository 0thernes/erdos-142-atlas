#!/usr/bin/env python3
"""
Independent Zero-Float Exact-Rational Oracle for Breakthrough VI (`SignedTowerBehrend`).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Independently verifies `witness_8192.json` using ONLY `fractions.Fraction` (zero floats
in any certification step):
1. All 7 exact rational parameter axioms for W = 339/500, G = -1/6, T = 7/1000, R = 679/25000.
2. Exact chord-error curvature factor max(f1, f2, f3) < 4/5 across all 4 inactive affine regimes.
3. Exact cumulative prefix integrity, strict positivity, and step Lipschitz bound dmax = 224789.
4. All 10,990 inactive grid evaluations + 4 non-grid breakpoints (bp2, bp3) with allowance (4/5)*dmax/8192.
5. All 5,398 active grid evaluations for exact active constant (3/(4W)) * int_{-W/3}^{2W/3} f_1.
6. Exact Taylor-series bounds certifying:
   - 2 * sqrt(2 * log2(1 / lambda*)) < 2.5053376  (lambda* = 58051709 / 10^8)
   - sqrt(8 * log(1 / lambda*)) < 2.0858304.
"""

from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path


def main():
    base = Path(__file__).resolve().parent
    wpath = base / "witness_8192.json"
    raw = wpath.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    M = 8192
    LEFT, RIGHT = Q(-3, 8), Q(5, 8)
    W, G, T, R = Q(339, 500), Q(-1, 6), Q(7, 1000), Q(679, 25000)
    SLOPES = (Q(1), 1 - R)
    CUTS = (5456, 5532)
    RATE = Q(5805171, 10000000)
    LAMBDA_STAR = Q(58051709, 100000000)

    # 1. Parameter axioms
    Lshift = -G * T / (2 * W)
    assert Q(0) < Lshift < Q(1, 100)
    assert R * W / 3 + Lshift < T
    assert (T - G * RIGHT) / (2 * W) < Q(1, 10)
    assert LEFT < -W / 3 - Q(1, 8) < 2 * W / 3 + Q(1, 8) < RIGHT
    assert Q(0) < (1 - R) + G / (2 * W)
    assert -2 * Lshift > Q(-1, 10)
    assert Q(3, 4) + (T - G * RIGHT) / (2 * W) + Lshift < Q(9, 10)

    # 2. Exact curvature factors across all 4 regimes
    for sl in SLOPES:
        f1 = (G**2 + (G + 2 * W * sl) ** 2) / (16 * W)
        f2 = (2 * G**2) / (16 * W) + ((-2 * G) ** 2 + (-2 * G - 4 * W * sl) ** 2) / (32 * W)
        f3 = (2 * (G + 2 * W * sl) ** 2) / (16 * W) + (2 * (-2 * (G + 2 * W * sl)) ** 2) / (32 * W)
        assert max(f1, f2, f3) < Q(4, 5)

    rows = data["rows"]
    prefs = data["prefs"]
    dmax = data["dmax"]
    umax = data["umax"]
    assert len(rows) == 2 and len(prefs) == 2
    for i in range(2):
        assert len(rows[i]) == M + 1 and len(prefs[i]) == M + 1
        assert prefs[i][0] == 0
        for j in range(M):
            assert prefs[i][j + 1] == prefs[i][j] + rows[i][j] + rows[i][j + 1]
            assert abs(rows[i][j + 1] - rows[i][j]) <= dmax
        for j in range(M + 1):
            assert 0 < rows[i][j] <= umax

    def prim(i, z):
        assert LEFT <= z <= RIGHT
        pos = (z - LEFT) * M
        j = min(M - 1, int(pos))
        a = pos - j
        return (prefs[i][j] + 2 * a * rows[i][j] + a * a * (rows[i][j + 1] - rows[i][j])) / (2 * M)

    def val(i, z):
        pos = (z - LEFT) * M
        j = min(M - 1, int(pos))
        a = pos - j
        return rows[i][j] + a * (rows[i][j + 1] - rows[i][j])

    allow = Q(4 * dmax, 5 * M)
    act_val = Q(3, 4) / W * (prim(1, 2 * W / 3) - prim(1, -W / 3))

    inact_checks = 0
    act_checks = 0
    for i, sl in enumerate(SLOPES):
        cut = LEFT + Q(CUTS[i], M)
        crossing = (Q(1, 4) + T / (2 * W)) / (sl + G / (2 * W))
        assert LEFT + Q(CUTS[i] - 1, M) < crossing <= cut
        bpts = [Q(1, 4) / sl, Q(1, 4) / (sl + G / (2 * W))]
        for z in [LEFT + Q(j, M) for j in range(CUTS[i] + 1)] + bpts:
            s = sl * z
            p = max(Q(0), min(s - Q(1, 4), -G * z / (2 * W)))
            a = G * z + 2 * W * p - W / 3
            b = a + W + 2 * W * min(Q(0), s)
            e = -2 * a
            d = e - 4 * W * max(Q(0), min(Q(1, 4), s))
            op = (prim(0, b) - prim(0, a)) / (2 * W) + (prim(0, e) - prim(0, d)) / (4 * W)
            assert op - allow >= RATE * val(i, z), f"Inact fail at i={i}, z={z}"
            inact_checks += 1
        for j in range(CUTS[i], M + 1):
            assert act_val >= RATE * rows[i][j], f"Act fail at i={i}, j={j}"
            act_checks += 1

    # 6. Exact rational Taylor bounds matching Main.lean
    q_up = Q(543836039, 1000000000)
    assert Q(1) / LAMBDA_STAR < sum(q_up**k / factorial(k) for k in range(15))
    q_log2 = Q(6931471805, 10000000000)
    exp_ub = sum(q_log2**k / factorial(k) for k in range(15)) + q_log2**15 * Q(16, factorial(15) * 15)
    assert exp_ub < Q(2)
    assert 2 * (q_up / q_log2) < (Q(25053376, 10000000) / 2) ** 2
    assert 8 * q_up < Q(20858304, 10000000) ** 2

    receipt = {
        "oracle": "verify_signed_tower_8192.py (zero-float fractions.Fraction)",
        "witness_sha256": digest,
        "M": M,
        "W": "339/500",
        "G": "-1/6",
        "T": "7/1000",
        "R": "679/25000",
        "cuts": list(CUTS),
        "dmax": dmax,
        "umax": umax,
        "certified_rate": "5805171/10000000",
        "lambda_star": "58051709/100000000",
        "C2_upper": "2.5053376",
        "Ce_upper": "2.0858304",
        "inact_checks": inact_checks,
        "act_checks": act_checks,
        "status": "PASS",
    }
    (base / "oracle_receipt.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
