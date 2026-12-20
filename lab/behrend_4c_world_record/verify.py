#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact zero-float rational certificate for the Behrend 4c construction:
    lambda = 145129586 / 250000000 = 0.580518344
    C_4c <= sqrt(8 * log_2(250000000 / 145129586)) < 2.505332615
    (C_nat <= sqrt(8 * ln(250000000 / 145129586)) < 2.085826309)

Strictly improves Alex Gu's [Gu2026] merged teorth/optimizationproblems PR #840 record
(lambda = 14512951/25000000 = 0.58051804, C_4c < 2.505333822*) by:
  1. Jointly optimizing (a, B, T, kappa) at grid resolution n = 49152,
  2. Certifying an exact affine upper envelope W'(s) <= b0 + b1*s on [A_lo, A_hi] (replacing
     the coarse global Lipschitz quadratic constant 1/2 by the exact affine density gamma0 + gamma1*x),
  3. Certifying an exact affine proxy S(s) ~ alpha0 + alpha1*s across every exact breakpoint
     of W(g*s - 1/3) in [A_lo, A_hi] (reducing mixed residual eps_m from 1/20 to 1/500, 25x tighter),
  4. Splitting the one-sided chi-triangle area bound across x <= 0 (low branch only) and x > 0
     with exact local W/(2*lam) <= 9/40.

Standard library only; zero floating-point arithmetic in any verification step.
Run:
    python3 -I -B verify.py
    python3 -I -B verify.py --controls
"""

from __future__ import annotations

import sys
from fractions import Fraction as Q
from math import isqrt, lcm

# Exact rational parameters
n = 49152
j0, j1 = 18116, 20702
pieces, step = 20, 22
q = pieces * step  # 440
a = Q(n, 4 * j0)
B = Q(n, 2 * j1)
g = B - 2 * a
T = q * B / n
L, R = -Q(1, 2), Q(5, 6)
lo, hi = -Q(1, 3), Q(2, 3)

lam = Q(145129586, 250000000)  # 0.580518344
aux = Q(580518355, 10**9)      # aux - lam = 11e-9
unit = step * 10**15
first = n // 2 + j1            # 45278
last = 4 * n // 3              # 65536
knots = [i * T / pieces for i in range(pieces + 1)]
kappa = Q(67, 10000)
r = Q(j0, n)

# Analytic tightening constants (all verified rigorously against final witness W!)
b0 = Q(13, 10)                 # W'(s) <= b0 + b1*s on [A_lo, A_hi]
b1 = Q(43, 50)
alpha0 = Q(26764, 100000)      # S(s) ~ alpha0 + alpha1*s on [A_lo, A_hi]
alpha1 = Q(-15179, 100000)
eps_m = Q(1, 500)              # mixed |x*h| error constant (vs 1/20 in Gu)
c_chi = Q(9, 40)               # local f_{-kx}/(2*lam) bound on chi support (vs 1/4 in Gu)

gamma0 = (b0 + b1 * (kappa - Q(1, 3))) / (4 * lam)
gamma1 = (b1 * g) / (4 * lam)
c_h2_max = gamma0 + gamma1 * L  # max of gamma0 + gamma1*x on [-1/2, r] since gamma1 < 0

p1 = alpha0 - alpha1 * Q(1, 3)
p2 = alpha1 * g

chi_neg = Q(4153, 100000)      # >= c_chi / (4*(B - g))
chi_pos = Q(12457, 100000)     # >= 3*c_chi / (4*(B - g))
mixed_coeff = Q(317, 1000000)  # >= eps_m * (13/144 + r^2/2)

TARGET_C4C_NUM = 2505332615    # strict upper bound 2.505332615
TARGET_C4C_DEN = 10**9
TARGET_CNAT_NUM = 2085826309   # strict upper bound 2.085826309
TURNS = 80


def need(ok: bool, msg: str = "comparison failed") -> None:
    if not ok:
        raise ArithmeticError(msg)


def geometry(lam_v: Q = lam, aux_v: Q = aux, b0_v: Q = b0) -> None:
    need(Q(2, 3) < a < Q(7, 10), "a range")
    need(-Q(17, 100) < g < -Q(4, 25), "g range")
    need(0 < T < Q(11, 1000), "T range")
    need(Q(229, 200) < B * (1 - 3 * T) < B < Q(6, 5), "b(t) range")
    need((Q(1, 2) + T) / (B * (1 - 3 * T)) < hi, "high branch inside J")
    need(Q(9, 25) < r == 1 / (2 * (B - g)) < Q(37, 100), "r identity & range")
    need(kappa < -g / (2 * B), "p = (t'-gx)/2 >= h/2 on bx > 1/2")
    need(-g * (1 / (2 * B)) + kappa < Q(1, 12), "A_h > -5/12 => D_h < 5/6")
    need(0 < j0 < j1 and first + q < last, "grid ordering")
    need(c_chi / (4 * (B - g)) <= chi_neg, "chi_neg bound")
    need(3 * c_chi / (4 * (B - g)) <= chi_pos, "chi_pos bound")
    need(eps_m * (Q(13, 144) + r * r / 2) <= mixed_coeff, "mixed_coeff bound")
    # The |x| cusp and the endpoint r are grid nodes. Only jumps in the
    # interior of an interpolation cell enter its chord estimate.
    need(-n * L == 24576 and n * (r - L) == 42692, "chord grid alignment")
    need(-2 * kappa**2 * mixed_coeff == Q(-1423013, 50000000000000), "jump at zero")
    # Section 5.3 chord allowance on each smooth piece:
    # Lip(R_B W') <= (108/100)*(B^2 + (2B)^2/2) = 1.08 * 3 * B^2 < 4.57; Lip(Delta_B') < 0.18 => <= 475/100
    need(Q(108, 100) * 3 * B * B + Q(18, 100) <= Q(475, 100), "piecewise derivative Lipschitz bound <= 4.75")
    # Upward jump at x_* = (r - 2/3)/B: kappa*(2/3 - r)*S(r)/2 < 1/4000 (using S(r) < 1/4)
    need(kappa * (hi - r) * Q(1, 4) / 2 < Q(1, 4000), "upward jump < 1/4000")
    need(Q(475, 100 * 8 * n * n) + Q(1, 4000 * 4 * n) <= Q(3, 20) * (aux_v - lam_v), "chord allowance")
    # Section 5.4 concavity of b(t)*[G_hat(t) - lam*H(t)]
    r_max = 1 / (2 * (B * (1 - 3 * T) - g))
    need(r_max < Q(2, 5), "r_b < 2/5")
    need(hi - B / 3 > Q(1, 4), "2/3 - b/3 > 1/4")
    need(-Q(4, 5) / 18 + Q(17, 100) * Q(2, 5) ** 3 < -Q(1, 32), "Psi'' < -1/32")
    need(Q(3, 4) * 9 * B * B * (Q(1, 32) - Q(1, 200)) / lam_v > 6 * lam_v * B / 16, "concavity < 0")
    need(b0_v > 0 and b1 > 0, "affine slope signs")


def edges(x: Q, b: Q) -> tuple[Q, Q, Q, Q]:
    z = b * x
    A = max(g * x, z - Q(1, 2)) + lo
    U = A + 1 + min(Q(0), (b - g) * x)
    D = -2 * A
    E = D - 2 * min(Q(1, 2), max(Q(0), (b - g) * x))
    need(L < A < U < R and L < E <= D < R, "edges inside I")
    return A, U, D, E


def quad_int(u: Q, g0: Q, g1: Q) -> Q:
    return g0 * (r - u) + g1 * (r * r - u * u) / 2


def coeffs(x: Q, b: Q, side_pos: bool, g0: Q, g1: Q) -> tuple[tuple[Q, Q, Q, Q], Q, Q, Q]:
    A, U, D, E = edges(x, b)
    E0 = min(r, E)
    points = (min(r, U), A, r, E0)
    chi_c = chi_pos if side_pos else chi_neg
    charge = quad_int(A, g0, g1) / 2 + quad_int(E0, g0, g1) + chi_c
    return points, charge, A, E0


def primitives(w: list[int]):
    sums = [0]
    sums2 = [0]
    sums3 = [0]
    for u, v in zip(w, w[1:]):
        sums3.append(sums3[-1] + 4 * sums2[-1] + 6 * sums[-1] + 3 * u + v)
        sums2.append(sums2[-1] + 3 * sums[-1] + 2 * u + v)
        sums.append(sums[-1] + u + v)

    def at(x: Q) -> tuple[Q, Q, Q]:
        i, t = divmod(n * (x - L), 1)
        need(0 <= i < last, "primitive index")
        delta = w[i + 1] - w[i]
        p = sums[i] + 2 * w[i] * t + delta * t * t
        h = sums2[i] + 3 * sums[i] * t + 3 * w[i] * t * t + delta * t**3
        j = sums3[i] + 4 * sums2[i] * t + 6 * sums[i] * t * t + 4 * w[i] * t**3 + delta * t**4
        return p / (2 * n * unit), h / (6 * n * n * unit), j / (24 * n**3 * unit)

    return sums, at


def mark_values(w: list[int], at, rate: Q, lam_v: Q, g0: Q, g1: Q) -> list[Q]:
    def average(x: Q, y: Q) -> Q:
        px, hx, _ = at(x)
        if x == y:
            return px
        return (at(y)[1] - hx) / (y - x)

    def correction(x: Q, y: Q, b: Q) -> Q:
        side_pos = x >= 0
        ps, _, Ax, E0x = coeffs(x, b, side_pos, g0, g1)
        qs, _, Ay, E0y = coeffs(y, b, side_pos, g0, g1)
        d2, d3, d4, d5 = ((y**j - x**j) / j for j in (2, 3, 4, 5))

        def line(p: Q, q_: Q) -> tuple[Q, Q]:
            m = (q_ - p) / (y - x)
            return m, p - m * x

        def moment(p: Q, q_: Q) -> Q:
            m, c = line(p, q_)
            v = g * p + lo
            if m:
                _, hx, jx = at(v)
                _, hy, jy = at(g * q_ + lo)
                s = g * m
                mass = (y * hy - x * hx) / s - (jy - jx) / (s * s)
            else:
                mass = d2 * at(v)[0]
            poly2 = m * m * d4 + 2 * m * c * d3 + c * c * d2
            poly3 = m**3 * d5 + 3 * m * m * c * d4 + 3 * m * c * c * d3 + c**3 * d2
            return (mass / g + kappa * (p1 * poly2 / 2 + p2 * poly3 / 3)) / (2 * lam_v)

        t_m, u_m, v_m, z_m = map(moment, ps, qs)

        def int_x2_quad(p: Q, q_: Q) -> Q:
            m, c = line(p, q_)
            return (
                (g0 * r + g1 * r * r / 2) * d3
                - g0 * (m * d4 + c * d3)
                - (g1 / 2) * (m * m * d5 + 2 * m * c * d4 + c * c * d3)
            )

        chi_c = chi_pos if side_pos else chi_neg
        charge_int = int_x2_quad(Ax, Ay) / 2 + int_x2_quad(E0x, E0y) + chi_c * d3
        return kappa * (t_m - u_m - v_m + z_m) / 2 - kappa * kappa * (charge_int + mixed_coeff * abs(d2))

    area = sum(w[first + i] + w[first + i + 1] for i in range(q)) * B / (2 * n * unit)

    def value(t: Q) -> Q:
        b = B * (1 - 3 * t)
        cut = (hi - r) / b
        xs = (lo, -cut, Q(0), cut / 2, 1 / (2 * (b - g)), 1 / (2 * b))
        mass = hi + (area - Q(1, 2) - T) / b
        for x, y in zip(xs, xs[1:]):
            need(x < y, "split order")
            A, U, D, E = map(average, edges(x, b), edges(y, b))
            mass += ((y - x) * (2 * (U - A) + D - E) / 4 + correction(x, y, b)) / rate
        return 3 * mass / 4

    return [value(t) for t in knots]


def build_and_verify(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0,
    tamper_w_idx: int | None = None,
    verbose: bool = True,
) -> dict[str, object]:
    geometry(lam_v, aux_v, b0_v)
    g0 = (b0_v + b1 * (kappa - Q(1, 3))) / (4 * lam_v)
    g1 = (b1 * g) / (4 * lam_v)
    ch2_max = g0 + g1 * L

    den = lcm(3, B.denominator, g.denominator)

    def locate(x: Q, d: int) -> tuple[int, int]:
        t = n * (x - L) * d
        need(t.denominator == 1, "exact locate")
        return divmod(t.numerator, d)

    rows = []
    c0 = 1 / (8 * n * den * den * aux_v)
    for i in range(first + 1):
        x = L + Q(i, n)
        base = tuple(locate(v, den) for v in edges(x, B))
        points, charge, _, _ = coeffs(x, B, x > 0, g0, g1)
        inner = tuple(locate(g * v + lo, den * den) for v in points)
        c1 = kappa * x / (8 * lam_v * g * n * den**4 * aux_v)
        t_p, u_p, v_p, y_p = points
        poly_F = p1 * (t_p**2 - u_p**2 - v_p**2 + y_p**2) / 2 + p2 * (t_p**3 - u_p**3 - v_p**3 + y_p**3) / 3
        c2 = unit * kappa * kappa / aux_v * (x * poly_F / (4 * lam_v) - charge * x * x - mixed_coeff * abs(x))
        d = lcm(c0.denominator, c1.denominator, c2.denominator)
        rows.append((base, inner, int(c0 * d), int(c1 * d), int(c2 * d), d))

    def extend(w_ord: list[int], h_vals: list[int]) -> list[int]:
        w_out = list(w_ord)
        for u, v in zip(h_vals, h_vals[1:]):
            need((v - u) % step == 0, "step divisibility")
            w_out.extend(u + i * ((v - u) // step) for i in range(1, step + 1))
        w_out.extend([unit] * (last + 1 - len(w_out)))
        return w_out

    w = extend([0] * (first + 1), [0] * pieces + [unit])
    for turn in range(TURNS + 1):
        if turn == TURNS and tamper_w_idx is not None:
            w[tamper_w_idx] += 10**13
        sums, at = primitives(w)

        def primitive(i: int, t: int, d: int) -> int:
            return d * d * sums[i] + 2 * d * t * w[i] + t * t * (w[i + 1] - w[i])

        ordinary = []
        for base, inner, c0_i, c1_i, c2_i, d_i in rows:
            A, U, D, E = (primitive(i, t, den) for i, t in base)
            p_v, q1, s_v, v_v = (primitive(i, t, den * den) for i, t in inner)
            ordinary.append((c0_i * (2 * (U - A) + D - E) + c1_i * (p_v - q1 - s_v + v_v) + c2_i) // d_i)
        if turn == TURNS:
            need(all(v >= u for v, u in zip(ordinary, w)), "fixedpoint R_B^* W >= aux*W failed")
            break
        ordinary[-1] -= ordinary[-1] % step
        vals_aux = mark_values(w, at, aux_v, lam_v, g0, g1)
        h_next = [ordinary[-1]] + [step * (v * unit // (aux_v * step)) for v in vals_aux[1:-1]] + [unit]
        w = extend(ordinary, h_next)

    need(len(w) == last + 1, "length")
    need(min(w) * 20 >= 3 * unit and max(w) <= unit, "3/20 <= W <= 1")
    need(n * max(abs(v - u) for u, v in zip(w, w[1:])) <= Q(108, 100) * unit, "Lip(W) <= 108/100")
    need(5 * min(w[n // 2 + n // 4 :]) >= 4 * unit, "W|_{[1/4,5/6]} >= 4/5")

    # Exact continuum check #1: affine slope upper bound W'(s) <= b0 + b1*s on EVERY grid cell hitting [A_lo, A_hi]
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = int((A_lo - L) * n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    for k in range(i_lo, i_hi):
        # Since b1 > 0 and s >= L + k/n on cell [k, k+1], checking at left endpoint proves W'(s) <= b0 + b1*s everywhere!
        need((w[k + 1] - w[k]) * n <= (b0_v + b1 * (L + Q(k, n))) * unit, f"affine slope failed at cell {k}")

    # Exact continuum check #2: linear proxy |S(s) - (alpha0 + alpha1*s)| <= res_S_bound on ALL real s in [A_lo, A_hi]
    # Because W(g*s - 1/3) is piecewise linear with breakpoints at g*s - 1/3 = L + k/n, and the extra term
    # kappa*s*(p1 + p2*s)/(2*lam) is quadratic with second derivative kappa*p2/lam, checking every exact breakpoint
    # (plus A_lo, A_hi) plus exact midpoint quadratic sag |kappa*p2/(8*lam)| * (1/(|g|*n))^2 is 100% continuum-exact!
    def eval_W(s: Q) -> Q:
        idx_q, frac = divmod(n * (s - L), 1)
        idx = int(idx_q)
        return (w[idx] + frac * (w[idx + 1] - w[idx])) / unit

    def eval_S(s: Q) -> Q:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam_v)

    y_lo = g * A_hi + lo  # since g < 0
    y_hi = g * A_lo + lo
    k_start = int(-(-(y_lo - L) * n // 1))
    k_end = int((y_hi - L) * n)
    break_pts = [A_lo, A_hi] + [(L + Q(k, n) - lo) / g for k in range(k_start, k_end + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam_v * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in break_pts) + quad_sag
    eps_needed = (res_S_exact + abs(alpha1) * kappa / 2 + ch2_max * kappa / 2 + eps_m * kappa / 2) / (2 * lam_v)
    need(eps_needed <= eps_m, "continuum linear-proxy eps_m bound failed")

    # Exact continuum check #3: S(r) < 1/4 (for upward jump bound at x_*) and 0 < S < 0.4 on [-1/2, r]
    need(eval_S(r) < Q(1, 4), "S(r) < 1/4")
    # Since W <= 1 and on [-1/2, r], g*s - 1/3 in [-0.40, -0.24], check max W on [g*r-1/3, g*(-1/2)-1/3] <= 42/100
    need(max(w[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    # Exact continuum check #4: chi support [A_chi_lo, A_chi_hi] => f_{-kx}/(2*lam) <= c_chi
    x_chi_hi = r + kappa / (B - g)
    x_chi_lo = r - kappa / (B - g)
    A_chi_lo = g * x_chi_hi + lo - kappa
    A_chi_hi = g * x_chi_lo + lo + kappa
    ic_lo = int((A_chi_lo - L) * n)
    ic_hi = int(-(-(A_chi_hi - L) * n // 1))
    # The grid stores integers. Using / directly here would round to binary64.
    need(0 <= ic_lo <= ic_hi <= last, "chi grid range")
    w_chi_max = Q(max(w[ic_lo : ic_hi + 1]), unit)
    # On [A_chi_lo, A_chi_hi], S(s) <= alpha0 + alpha1*A_chi_lo + res_S_exact < 35/100
    S_chi_max = alpha0 + alpha1 * A_chi_lo + res_S_exact
    chi_bound = (w_chi_max + kappa * x_chi_hi * S_chi_max) / (2 * lam_v)
    need(isinstance(chi_bound, Q), "chi calculation left rational arithmetic")
    need(chi_bound <= c_chi, "chi bound failed")

    # Check H' <= 1/16 and mark inequalities G_hat(t_j) >= lam*H(t_j)
    h_knots = w[first : first + q + 1 : step]
    need(16 * pieces * max(v - u for u, v in zip(h_knots, h_knots[1:])) <= T * unit, "H' <= 1/16")
    vals = mark_values(w, primitives(w)[1], lam_v, lam_v, g0, g1)
    need(all(y * unit >= lam_v * v for y, v in zip(vals, h_knots)), "marks G_hat(t_j) >= lam*H(t_j) failed")

    # Exact 24-term Taylor logarithm certificate
    def logarithm(x: Q) -> tuple[Q, Q]:
        z = (x - 1) / (x + 1)
        need(0 < z < 1, "log domain")
        lower = sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(24))
        return lower, lower + 2 * z**49 / (49 * (1 - z * z))

    ln_inv_lo, ln_inv_hi = logarithm(1 / lam_v)
    ln2_lo, ln2_hi = logarithm(Q(2))
    c4c_sq_ub = 8 * ln_inv_hi / ln2_lo
    cnat_sq_ub = 8 * ln_inv_hi
    need(c4c_sq_ub < Q(TARGET_C4C_NUM, TARGET_C4C_DEN) ** 2, "C_4c target bound failed")
    need(cnat_sq_ub < Q(TARGET_CNAT_NUM, TARGET_C4C_DEN) ** 2, "C_nat target bound failed")

    gt_floor_12 = int(vals[-1] * 10**12 // 1)
    c4c_floor_9 = isqrt(int(c4c_sq_ub * 10**18 // 1))
    cnat_floor_9 = isqrt(int(cnat_sq_ub * 10**18 // 1))
    if verbose:
        print("PASS — exact rational certificate")
        print(f"  n = {n}, j0 = {j0}, j1 = {j1}, pieces = {pieces}, step = {step}, kappa = {kappa}")
        print(f"  lambda = {lam_v}, ordinary nodes = {first + 1}, mark knots = {len(vals)}")
        print(f"  floor(10^12 G_hat(T)) = {gt_floor_12}")
        print(f"  continuum S-proxy breakpoints checked = {len(break_pts)}")
        print(f"  ceil(10^10 res_S_exact) = {-(-res_S_exact * 10**10 // 1)}")
        print(f"  ceil(10^10 eps_needed) = {-(-eps_needed * 10**10 // 1)}, eps_m = {eps_m}")
        print(f"  chi node indices = [{ic_lo}, {ic_hi}], c_chi - chi_bound = {c_chi - chi_bound}")
        print(f"  C_4c < {Q(TARGET_C4C_NUM, TARGET_C4C_DEN)}  (floor(10^9 C_4c_ub) = {c4c_floor_9})")
        print(f"  C_nat < {Q(TARGET_CNAT_NUM, TARGET_C4C_DEN)}  (floor(10^9 C_nat_ub) = {cnat_floor_9})")
    return {
        "gt_floor_12": gt_floor_12,
        "c4c_floor_9": c4c_floor_9,
        "cnat_floor_9": cnat_floor_9,
        "breakpoints_checked": len(break_pts),
    }


def run_negative_controls() -> None:
    print("\n=== RUNNING 3 ADVERSARIAL NEGATIVE CONTROLS ===")
    # Control 1: increased lambda (lam + 1e-7) -> must fail marks
    try:
        build_and_verify(lam_v=lam + Q(1, 10**7), aux_v=aux + Q(1, 10**7), verbose=False)
        raise RuntimeError("Control 1 unexpectedly passed!")
    except ArithmeticError as exc:
        if type(exc) is not ArithmeticError or str(exc) != "marks G_hat(t_j) >= lam*H(t_j) failed":
            raise
        print(f"  [CONTROL 1 REJECTED OK] increased lambda (+1e-7): {exc}")

    # Control 2: tamper witness w[10000] += 10^13 -> must fail fixedpoint
    try:
        build_and_verify(tamper_w_idx=10000, verbose=False)
        raise RuntimeError("Control 2 unexpectedly passed!")
    except ArithmeticError as exc:
        if type(exc) is not ArithmeticError or str(exc) != "fixedpoint R_B^* W >= aux*W failed":
            raise
        print(f"  [CONTROL 2 REJECTED OK] witness node tamper: {exc}")

    # Control 3: tighten affine slope envelope b0 down by -1/100 -> must fail affine slope check
    try:
        build_and_verify(b0_v=b0 - Q(1, 100), verbose=False)
        raise RuntimeError("Control 3 unexpectedly passed!")
    except ArithmeticError as exc:
        if type(exc) is not ArithmeticError or str(exc) != "affine slope failed at cell 5579":
            raise
        print(f"  [CONTROL 3 REJECTED OK] invalid affine slope b0 - 0.01: {exc}")

    print("ALL 3/3 NEGATIVE CONTROLS REJECTED AS REQUIRED.")


if __name__ == "__main__":
    build_and_verify()
    if "--controls" in sys.argv:
        run_negative_controls()
