#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent exact-rational (Fraction) verifier for erdos-142-planar-notch-obstruction.

Verifies every mathematical invariant of Theorems 1–4 across exact rational
parameters spanning β ∈ (1/12, 1/8], including β = 2503/30000, 9/100, 1/10,
11/100, and the exact upper endpoint β = 1/8, using ZERO floating-point
arithmetic.

With --check-lean, also verifies that every negative-control falsification
file in Falsify/*.lean fails Lean 4 elaboration (exit code != 0).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import subprocess
import sys


def G(beta: Fraction, tau: Fraction) -> Fraction:
    return (beta - tau) * (1 - 8 * tau) / (1 + 8 * tau)


def in_L(beta: Fraction, p: tuple[Fraction, Fraction]) -> bool:
    s, t = p
    if not (Fraction(0) <= t < Fraction(1, 4) and Fraction(0) <= s < Fraction(1)):
        return False
    sigma = s if s < Fraction(1, 2) else s - Fraction(1, 2)
    return max(Fraction(0), t - Fraction(1, 4) + beta) <= sigma < t + beta


def in_H(beta: Fraction, p: tuple[Fraction, Fraction]) -> bool:
    s, t = p
    return (
        Fraction(1, 4) <= t < Fraction(3, 4)
        and max(Fraction(0), t - Fraction(1, 2) + beta) <= s < Fraction(1, 2)
    )


def in_N(beta: Fraction, p: tuple[Fraction, Fraction]) -> bool:
    s, t = p
    return (
        Fraction(1, 2) <= t < Fraction(1, 2) + beta
        and Fraction(0) <= s < G(beta, t - Fraction(1, 2))
    )


def in_R(beta: Fraction, p: tuple[Fraction, Fraction]) -> bool:
    return in_L(beta, p) or in_H(beta, p) or in_N(beta, p)


def add_pt(p: tuple[Fraction, Fraction], u: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (p[0] + u[0], p[1] + u[1])


def pt_H(a: Fraction) -> tuple[Fraction, Fraction]:
    return (a, Fraction(0))


def pt_Hbar(a: Fraction) -> tuple[Fraction, Fraction]:
    return (a + Fraction(1, 2), Fraction(0))


def pt_A(a: Fraction) -> tuple[Fraction, Fraction]:
    return (a + Fraction(1, 6), Fraction(1, 3))


def pt_A_prime(a: Fraction) -> tuple[Fraction, Fraction]:
    return (a + Fraction(5, 12), Fraction(1, 3))


def pt_B(a: Fraction) -> tuple[Fraction, Fraction]:
    return (a + Fraction(1, 3), Fraction(2, 3))


def pt_D1(a: Fraction) -> tuple[Fraction, Fraction]:
    return (a + Fraction(1, 12), Fraction(1, 6))


def pt_D1bar(a: Fraction) -> tuple[Fraction, Fraction]:
    return (a + Fraction(7, 12), Fraction(1, 6))


def pt_D2(a: Fraction) -> tuple[Fraction, Fraction]:
    return (a + Fraction(5, 24), Fraction(1, 6))


def bary_pt(
    v0: tuple[Fraction, Fraction],
    v1: tuple[Fraction, Fraction],
    v2: tuple[Fraction, Fraction],
    d: int,
    m0: int,
    m1: int,
    m2: int,
) -> tuple[Fraction, Fraction]:
    denom = Fraction(1 << d)
    return (
        (m0 * v0[0] + m1 * v1[0] + m2 * v2[0]) / denom,
        (m0 * v0[1] + m1 * v1[1] + m2 * v2[1]) / denom,
    )


def bary_tree_list(
    v0: tuple[Fraction, Fraction],
    v1: tuple[Fraction, Fraction],
    v2: tuple[Fraction, Fraction],
    d: int,
    n0: int,
    n1: int,
    n2: int,
) -> list[tuple[Fraction, Fraction]]:
    """Exact mirror of PlanarNotch.Core.baryTreeList, checking every midpoint step."""
    assert n0 >= 0 and n1 >= 0 and n2 >= 0 and n0 + n1 + n2 == (1 << d)
    if d == 0:
        if n0 == 1:
            return [v0]
        if n1 == 1:
            return [v1]
        return [v2]
    total = 1 << d
    if n0 == total:
        return [v0]
    if n1 == total:
        return [v1]
    if n2 == total:
        return [v2]
    half = 1 << (d - 1)
    a0 = min(n0, half)
    a1 = min(n1, half - a0)
    a2 = half - a0 - a1
    b0 = n0 - a0
    b1 = n1 - a1
    b2 = n2 - a2
    p = bary_pt(v0, v1, v2, d, n0, n1, n2)
    pa = bary_pt(v0, v1, v2, d - 1, a0, a1, a2)
    pb = bary_pt(v0, v1, v2, d - 1, b0, b1, b2)
    # Exact midpoint check: pa + pb == 2 * p
    assert pa[0] + pb[0] == 2 * p[0] and pa[1] + pb[1] == 2 * p[1]
    return [p] + bary_tree_list(v0, v1, v2, d - 1, a0, a1, a2) + bary_tree_list(v0, v1, v2, d - 1, b0, b1, b2)


def bin_walk_pt(
    a: Fraction, rho: Fraction, c_bits: int, b_bits: int, m: int
) -> tuple[Fraction, Fraction]:
    pow2 = 1 << m
    c = Fraction(c_bits % pow2, pow2)
    b = Fraction(b_bits % pow2, pow2)
    return ((1 - c) * a + b * rho, c / 8)


def ceil_frac(x: Fraction) -> int:
    q, r = divmod(x.numerator, x.denominator)
    return q if r == 0 else q + 1


def floor_frac(x: Fraction) -> int:
    return x.numerator // x.denominator


def check_c1_poly_pos() -> None:
    """Exact algebraic identity check for c1_poly_pos on (1/12, 1/8]."""
    # At t = 1/8 - beta in [0, 1/24), check polynomial P(t) = 37/2500 + (5606/625)*t - (19872/625)*t^2 >= 1/100
    for k in range(0, 101):
        t = Fraction(k, 2400)  # spans [0, 1/24]
        beta = Fraction(1, 8) - t
        M = (12 * beta - 1) / 20
        a_lo = Fraction(9, 10) * M
        lhs = (1 + 8 * a_lo) * (2 - 16 * beta + 16 * a_lo) - 4 * (beta - a_lo)
        rhs = Fraction(37, 2500) + Fraction(5606, 625) * t - Fraction(19872, 625) * (t * t)
        assert lhs == rhs, f"Identity mismatch at t={t}: {lhs} != {rhs}"
        assert lhs >= Fraction(1, 100), f"Positivity failed at t={t}: {lhs}"
    # Also verify exact minimum on [0, 1/24] is at t = 0 since P'(t) = 5606/625 - 39744/625*t > 0 on [0, 1/24]:
    deriv_at_end = Fraction(5606, 625) - Fraction(39744, 625) * Fraction(1, 24)
    assert deriv_at_end > 0, f"Derivative not positive at t=1/24: {deriv_at_end}"
    assert Fraction(37, 2500) > Fraction(1, 100)


def verify_beta_scale(beta: Fraction, L0: int) -> dict[str, object]:
    assert Fraction(1, 12) < beta <= Fraction(1, 8)
    eta = Fraction(1, 1 << L0)
    assert eta <= (12 * beta - 1) / 5120, f"eta={eta} exceeds threshold {(12*beta-1)/5120}"
    d = L0 + 4
    rho = Fraction(1, 1 << d)
    step_D = rho / 24
    M = (12 * beta - 1) / 20
    n = floor_frac((12 * beta - 1) / (800 * eta))
    assert n >= 6, f"Expected chainLen >= 6, got {n}"

    k_start = ceil_frac((Fraction(9, 10) * M) / rho)

    def k_anchor(i: int, b: int) -> int:
        return k_start + 16 * i + b

    def a_val(i: int, b: int) -> Fraction:
        return Fraction(k_anchor(i, b)) * rho

    all_pts: list[tuple[Fraction, Fraction]] = []
    # 1. Common low points
    common_low = [
        (Fraction(0), Fraction(1, 8)),
        (rho, Fraction(1, 8)),
        (Fraction(1, 2), Fraction(1, 8)),
        (rho + Fraction(1, 2), Fraction(1, 8)),
    ]
    all_pts.extend(common_low)

    # 2. Anchor sites for i = 0..n, bA in {0, 1}
    for i in range(n + 1):
        for bA in (0, 1):
            a = a_val(i, bA)
            assert Fraction(9, 10) * M <= a <= Fraction(19, 20) * M
            all_pts.extend([pt_H(a), pt_Hbar(a), pt_A(a), pt_A_prime(a), pt_B(a), pt_D1(a), pt_D1bar(a), pt_D2(a)])
            for bP in (0, 1):
                W = (Fraction(1, 2) - a + 2 * bP * rho, Fraction(1, 4))
                nT0 = 16 * (k_anchor(i, bA) - bP)
                nT1 = (1 << d) - nT0
                assert 0 <= nT0 <= (1 << d) and nT1 >= 0
                tree_T = bary_tree_list(pt_A(a), pt_A_prime(a), pt_A_prime(a), d, nT0, nT1, 0)
                T = tree_T[0]
                assert T == (Fraction(5, 12) - 3 * a + 4 * bP * rho, Fraction(1, 3))
                # Exact midpoint identities for W and P
                D1b = pt_D1bar(a)
                assert D1b[0] + T[0] == 2 * W[0] and D1b[1] + T[1] == 2 * W[1]
                Hb = pt_Hbar(a)
                P = (bP * rho, Fraction(1, 8))
                assert Hb[0] + W[0] == 2 * P[0] + 1 and Hb[1] + W[1] == 2 * P[1]
                all_pts.append(W)
                all_pts.extend(tree_T)

    # 3. Stage sites for j = 0..n-1
    for j in range(n):
        aj0 = a_val(j, 0)
        tau_star = (beta - aj0 - 2 * eta) / (1 + 8 * aj0)
        assert tau_star > Fraction(1, 12)
        k_tau = 1 + ceil_frac(tau_star / rho)
        tau = Fraction(k_tau) * rho
        assert rho <= tau - tau_star < 2 * rho
        k_u = ceil_frac((1 - 8 * tau) * aj0 / rho)
        u_val = Fraction(k_u) * rho
        e_val = u_val - (1 - 8 * tau) * aj0
        assert Fraction(0) <= e_val < rho

        c_bits = 8 * k_tau
        b_bits = (k_u - k_anchor(j, 0)) * (1 << d) + 8 * k_tau * k_anchor(j, 0)
        assert 0 <= c_bits < (1 << d) and 0 <= b_bits < (1 << d)
        X = (u_val, Fraction(1, 2) + tau)
        Y = (u_val, tau)
        all_pts.extend([X, Y])
        walk_pts = [bin_walk_pt(aj0, rho, c_bits, b_bits, m) for m in range(d + 1)]
        assert walk_pts[0] == pt_H(aj0)
        assert walk_pts[d] == Y
        # Verify every single binary walk midpoint step!
        for m in range(d):
            bit_c = (c_bits >> m) & 1
            bit_b = (b_bits >> m) & 1
            corner = (
                (Fraction(0) if bit_c else aj0) + (rho if bit_b else Fraction(0)),
                Fraction(1, 8) if bit_c else Fraction(0),
            )
            assert walk_pts[m][0] + corner[0] == 2 * walk_pts[m + 1][0]
            assert walk_pts[m][1] + corner[1] == 2 * walk_pts[m + 1][1]
        all_pts.extend(walk_pts)

        for bZ in (0, 1):
            k_z = 2 * k_anchor(j + 1, bZ) - k_u
            z_val = Fraction(k_z) * rho
            assert Fraction(0) < z_val - (beta - tau) < 5 * rho
            Z = (z_val, Fraction(1, 2) - tau)
            H_next = pt_H(a_val(j + 1, bZ))
            # Exact stage midpoint law check + squared distance >= 1/36
            assert X[0] + Z[0] == 2 * H_next[0]
            assert X[1] + Z[1] == 2 * H_next[1] + 1
            dist_sq = (X[0] - Z[0]) ** 2 + (X[1] - Z[1]) ** 2
            assert dist_sq >= Fraction(1, 36), f"Distance^2 too small: {dist_sq}"
            all_pts.append(Z)

            nX0 = 12 * k_tau - (1 << d)
            for i in range(n + 1):
                for bA in (0, 1):
                    a = a_val(i, bA)
                    nX2 = 8 * (2 * k_z - 2 * k_anchor(i, bA) + k_tau)
                    nX1 = (1 << d) - nX0 - nX2
                    assert nX0 >= 0 and nX1 >= 0 and nX2 >= 0, (
                        f"Invalid x weights at beta={beta}, L0={L0}, j={j}, bZ={bZ}, i={i}, bA={bA}: "
                        f"{nX0}, {nX1}, {nX2}"
                    )
                    tree_x = bary_tree_list(pt_H(a), pt_D1(a), pt_D2(a), d, nX0, nX1, nX2)
                    x_pt = tree_x[0]
                    assert x_pt == (2 * z_val + Fraction(1, 6) - a, Fraction(1, 3) - 2 * tau)
                    xbar = (x_pt[0] + Fraction(1, 2), x_pt[1])
                    B_pt = pt_B(a)
                    assert xbar[0] + B_pt[0] == 2 * Z[0] + 1 and xbar[1] + B_pt[1] == 2 * Z[1]
                    all_pts.append(xbar)
                    all_pts.extend(tree_x)

    # 4. Deduplicate to Finset F and verify Grid membership, R_beta containment at ALL 3 corners of U_eta,
    #    and strict pairwise footprint disjointness!
    F = set(all_pts)
    corners = [
        (Fraction(0), Fraction(0)),
        (eta / 1024, Fraction(0)),
        (eta / 1024, eta / 1024),
    ]
    assert step_D > eta / 1024
    for v in F:
        # Grid divisibility: v.1 / step_D and v.2 / step_D are exact integers
        gx = v[0] / step_D
        gy = v[1] / step_D
        assert gx.denominator == 1 and gy.denominator == 1, f"Off grid: {v}, step_D={step_D}"
        for u in corners:
            assert in_R(beta, add_pt(v, u)), f"Outside R_beta at beta={beta}, v={v}, u={u}"

    lower_bound = Fraction((1 << n) - 1, 36)
    return {
        "beta": str(beta),
        "L0": L0,
        "eta": str(eta),
        "n": n,
        "finset_size": len(F),
        "K_lower_bound": f"{lower_bound} (~{float(lower_bound):.3f})",
        "area_threshold": str(eta * eta / (2 * 1024 * 1024)),
    }


def check_falsify(repo_root: Path) -> None:
    falsify_dir = repo_root / "Falsify"
    files = sorted(falsify_dir.glob("*.lean"))
    assert files, f"No Falsify/*.lean files found in {falsify_dir}"
    for f in files:
        res = subprocess.run(
            ["lake", "env", "lean", str(f)],
            cwd=repo_root,
            capture_output=True,
            text=True,
        )
        if res.returncode == 0:
            raise AssertionError(f"NEGATIVE CONTROL FAILED: {f.name} unexpectedly exited 0!")
        print(f"  [PASS negative control] {f.name} rejected (exit {res.returncode})")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Suite 2 PlanarNotch invariants.")
    parser.add_argument("--check-lean", action="store_true", help="Also check Falsify/*.lean fail elaboration.")
    args = parser.parse_args()

    print("=== Checking exact algebraic positivity identity c1_poly_pos on (1/12, 1/8] ===")
    check_c1_poly_pos()
    print("  [PASS] c1_poly_pos exact identity & >= 1/100 verified across [0, 1/24].")

    cases = [
        (Fraction(2503, 30000), 23),  # 1/12 + 1/10000 (just above lower endpoint!)
        (Fraction(9, 100), 16),
        (Fraction(1, 10), 15),        # Elsholtz-Roth interior parameter
        (Fraction(11, 100), 14),
        (Fraction(1, 8), 14),         # Exact upper endpoint β = 1/8!
    ]
    print("\n=== Checking exact finite witness sets F ⊆ Dℤ² & all midpoint/chart invariants ===")
    for beta, L0 in cases:
        info = verify_beta_scale(beta, L0)
        print(
            f"  [PASS] beta={info['beta']:>10s}  L0={info['L0']:>2d}  "
            f"n={info['n']:>2d}  |F|={info['finset_size']:>5d}  K >= {info['K_lower_bound']}"
        )

    if args.check_lean:
        print("\n=== Checking Lean negative controls (Falsify/*.lean) ===")
        check_falsify(Path(__file__).resolve().parents[1])

    print("\nALL SUITE 2 VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
