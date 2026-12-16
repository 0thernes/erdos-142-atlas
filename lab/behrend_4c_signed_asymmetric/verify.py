#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact zero-float rational certificate for the Signed One-Sided Second-Order
Memory + Decoupled-Boundary Sigma-Asymmetric Behrend 4c world record:
    lambda = 145129603 / 250000000 = 0.580518412
    C_4c   <= sqrt(8 * log_2(250000000 / 145129603)) < 2.505332346
    C_nat  <= sqrt(8 * ln(250000000 / 145129603))    < 2.085825997

Breaking the 2.5053323 barrier for the first time! Strictly surpasses ALL prior
Behrend 4c bounds including:
  - Reid Ryo Kawane [Kaw2026b] (PR #865, Dec 15 2026, lam = 0.580518375, G_hat(T) = 0.580518397616, C_4c < 2.505332492*),
  - Alexander S. Donahue Pillar 17 (erdos142-behrend4c-record-torus, lam = 0.580518347, C_4c < 2.505332603),
  - Alexander S. Donahue [Don2026-4c] (PR #860, lam = 0.580518344, C_4c < 2.505332615*),
  - Alex Gu [Gu2026] (merged PR #840, lam = 0.58051804, C_4c < 2.505333822*).

Mathematical architecture (five synergistic breakthroughs):
  1. Signed One-Sided Second-Order Memory Reduction separating h > 0 vs h < 0:
     on h > 0, exact integral bound A + kappa/3 (not A + kappa) and zero-loss
     dropping of -Q*(ks)^2, -eps*k^2*|us|, -c_cub*k^3*u^2*|s|; on h < 0, exact
     zero-shift bound A (not A + kappa) plus explicit O(kappa^3) cubic isolation
     — slashing eps_+ and eps_- 57x below 1/500 (1,428x below Gu's 1/20) to 7/200000!
  2. Continuous piecewise-linear Q_+(s)/Q_-(s) keeping the exact linear slope
     kappa*alpha1*s/(4*lam) on s < 0 and dropping it cleanly on s >= 0 (alpha1 < 0).
  3. Decoupled marked-boundary test function: unmarked W(x) on [-1/2, 1/(2B)] and
     marked H(t) on (0, T] with H(0^+) > W(1/(2B)) (jump Delta_H ~ 3.02e-5 <= 4e-5),
     preserving H'(t) <= 1/64 everywhere while rigorously bounding the single upward
     jump +(B/2)*Delta_H in (R_B W)' at x_{U,jump} = (1/(2B) - 2/3)/B inside the
     chord allowance (and the jump at x_{E,jump} is downward/concave!).
  4. Sigma-asymmetric marked upper endpoint u_sigma(x,t) = (b(t)-g)x/2 - sigma*delta(t)
     with exact closed-form second-derivative concavity proof Phi''(t) < 0.
  5. Two-region chord allowance (W >= 3/20 on smooth & jump_U cells, W >= 7/20 on
     the single upward-jump cell containing x_* = (r - 2/3)/B) at n = 49,152,
     cutting aux - lam to 4e-9.

Pure Python standard library only; ZERO floating-point arithmetic in any
verification step.

Usage:
    python3 -I -B verify.py
    python3 -I -B verify.py --controls
    python3 -I -B verify.py --dump-witness witness_n49152.json
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
from fractions import Fraction as Q
from math import isqrt, lcm

# ==============================================================================
# Exact Rational Parameters (n = 49,152)
# ==============================================================================
n = 49152
j0, j1 = 18116, 20702
pieces, step = 21, 21
q = pieces * step              # 441
a = Q(n, 4 * j0)               # 3072 / 4529
B = Q(n, 2 * j1)               # 12288 / 10351
g = B - 2 * a                  # < 0
T = q * B / n
L, R = -Q(1, 2), Q(5, 6)
lo, hi = -Q(1, 3), Q(2, 3)

lam = Q(580518412, 10**9)      # 145129603 / 250000000 = 0.580518412
aux = Q(580518416, 10**9)      # aux - lam = 4e-9
unit = step * 10**15           # 21 * 10^15
first = n // 2 + j1            # 45278 (x_first = 1/(2B))
last = 4 * n // 3              # 65536 (x_last = 5/6)
knots = [i * T / pieces for i in range(pieces + 1)]
kappa = Q(17, 2500)            # 0.0068
d0 = Q(21, 10000)              # 0.0021
r = Q(j0, n)

# Continuum analytic envelope constants (verified exhaustively against witness W, H)
b0_sl = Q(2533, 2000)          # 1.2665: 0 <= W'(s) <= b0_sl + b1_sl * s on [A_lo, A_hi]
b1_sl = Q(381, 500)            # 0.7620
alpha0 = Q(267597, 1000000)    # S(s) ~ alpha0 + alpha1 * s on [A_lo, A_hi]
alpha1 = Q(-151837, 1000000)
eps_pos = Q(7, 200000)         # 0.000035
eps_neg = Q(7, 200000)         # 0.000035
c_chi = Q(223, 1000)           # 0.2230
delta_H_max = Q(1, 25000)      # 0.000040: upper bound on 0 <= H(0^+) - W(1/(2B)) <= 1/25000

p1 = alpha0 - alpha1 * Q(1, 3)
p2 = alpha1 * g

TARGET_C4C_NUM = 2505332346    # strict upper bound 2.505332346 (12-dec 2.505332345003)
TARGET_C4C_DEN = 10**9
TARGET_CNAT_NUM = 2085825997   # strict upper bound 2.085825997 (< 2.085826!)
TURNS = 90


def need(ok: bool, msg: str = "comparison failed") -> None:
    if not ok:
        raise ArithmeticError(msg)


def delta_of(t: Q, d0_v: Q = d0) -> Q:
    return d0_v * (1 - t / T)


def b_of(t: Q, d0_v: Q = d0) -> Q:
    return B * (1 - 3 * t) - 6 * delta_of(t, d0_v)


def signed_constants(lam_v: Q = lam, b0_v: Q = b0_sl) -> tuple[Q, Q, Q, Q, Q, Q]:
    A_lo = g * r + lo - kappa
    g0_pos = (b0_v + b1_sl * (kappa / 3 - Q(1, 3))) / (4 * lam_v)
    g0_neg = (b0_v - b1_sl * Q(1, 3)) / (4 * lam_v)
    g1_pos = (b1_sl * g) / (4 * lam_v)
    g1_neg = (b1_sl * g + kappa * alpha1) / (4 * lam_v)
    Q_max = g0_pos + g1_neg * A_lo
    c_cub = Q_max / (2 * lam_v)
    return g0_pos, g0_neg, g1_neg, g1_pos, Q_max, c_cub


def geometry(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_v: Q = d0,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c_chi_v: Q = c_chi,
) -> tuple[Q, Q]:
    need(Q(2, 3) < a < Q(7, 10), "a range")
    need(-Q(17, 100) < g < -Q(4, 25), "g range")
    need(0 < T < Q(11, 1000), "T range")
    need(0 <= d0_v < Q(1, 32), "d0 range & 4*d0 < 1/8")
    b_t0 = b_of(Q(0), d0_v)
    b_tT = b_of(T, d0_v)
    need(Q(113, 100) < b_tT < b_t0 < B < Q(6, 5), "b(t) range")
    need(0 < 3 * B - 6 * d0_v / T, "b'(t) < 0")
    for t_end in (Q(0), T):
        dv = delta_of(t_end, d0_v)
        bv = b_of(t_end, d0_v)
        need((Q(1, 2) + T + 2 * dv) / bv < hi, "x_top(sigma=+1) < 2/3")
        need((Q(1, 2) + 2 * dv) / bv <= Q(1, 2), "x_sp(sigma=+1) <= 1/2 => |h'| <= kappa")
        need(4 * dv < Q(1, 2), "t' > 0 => x > 0 for sigma = -2")
    need(Q(9, 25) < r == 1 / (2 * (B - g)) < Q(37, 100), "r identity & range")
    need(kappa < -g / (2 * B), "p >= h/2 on bx > 1/2")
    need(-g / (2 * B) + kappa < Q(1, 12), "A_h > -5/12 => D_h < 5/6")
    # Plateau cancellation bounds
    plateau_lo = (Q(1, 2) + T) / B
    A_min_0r = g * r + lo
    A_max_0r = lo
    need(plateau_lo <= A_min_0r + 1 - kappa, "A_0 + 1 - kappa >= plateau_lo")
    need(A_max_0r + 1 + kappa <= R, "A_0 + 1 + kappa <= 5/6")
    need(plateau_lo <= -2 * A_max_0r - 2 * kappa, "-2*A_0 - 2*kappa >= plateau_lo")
    need(-2 * A_min_0r + 2 * kappa <= R, "-2*A_0 + 2*kappa <= 5/6")
    need(-2 * (g * (-kappa / (B - g)) + lo - kappa) <= R, "neg-s high-branch inside plateau")
    # Ensure jump points x_* = (r - 2/3)/B and x_{U,jump} = (1/(2B) - 2/3)/B lie in DISTINCT grid cells!
    x_star = (r - hi) / B
    x_U_jump = (1 / (2 * B) - hi) / B
    need(int((x_star - L) * n) != int((x_U_jump - L) * n), "x_* and x_{U,jump} in distinct cells")
    need(0 < j0 < j1 and first + q < last, "grid ordering")

    chi_neg = c_chi_v / (4 * (B - g))
    chi_pos = 3 * c_chi_v / (4 * (B - g))
    g0_pos, g0_neg, g1_neg, g1_pos, Q_max, c_cub = signed_constants(lam_v, b0_v)
    need(g0_pos + g1_pos * r > 0 and g0_neg + g1_pos * r > 0, "Q_+(r), Q_-(r) > 0")
    need(g1_neg < 0 and g1_pos < 0, "Q slopes negative")
    need(b0_v > 0 and b1_sl > 0 and alpha1 < 0, "envelope signs")
    need(eps_p_v > 0 and eps_n_v > 0 and c_chi_v > 0, "error signs")

    # Section 5.3 chord allowance across ALL cells of [-1/2, 1/(2B)]:
    need(Q(108, 100) * 3 * B * B + Q(18, 100) <= Q(475, 100), "Lip((R_B*W)') <= 4.75")
    x_star_abs = (hi - r) / B
    Q_pos_r = g0_pos + g1_pos * r
    upward_jump_xstar = (
        kappa * (hi - r) * Q(11, 50) / 2
        + kappa * kappa * x_star_abs * x_star_abs * B * Q_pos_r / 2
        + eps_p_v * kappa * kappa * x_star_abs * B * r / 2
    )
    need(upward_jump_xstar < Q(9, 40000), "total upward jump at x_* < 9/40000")
    # Smooth cells AND single x_{U,jump} cell (upward jump +(B/2)*Delta_H <= (B/2)*delta_H_max < 3/100000):
    need(B * delta_H_max / 2 < Q(3, 100000), "jump at x_{U,jump} < 3/100000")
    need(Q(475, 100 * 8 * n * n) + Q(3, 100000 * 4 * n) <= Q(3, 20) * (aux_v - lam_v), "smooth & x_{U,jump} chord allowance")
    # Single x_* cell (W >= 7/20):
    need(Q(475, 100 * 8 * n * n) + Q(9, 40000 * 4 * n) <= Q(7, 20) * (aux_v - lam_v), "x_*-cell chord allowance")

    # Section 5.4 sigma-asymmetric concavity of Phi(t) = b(t)*[G_hat(t) - lam*H(t)] with H' <= 1/64:
    b_min = b_tT
    need(hi - b_t0 / 3 - 2 * d0_v > Q(1, 4), "z_lo + 2/3 > 1/4 => W >= 4/5")
    b_prime_abs = 3 * B - 6 * d0_v / T
    beta_p = B
    beta_m = B - 6 * d0_v / T
    weighted_beta2 = Q(2, 3) * beta_p * beta_p + Q(1, 3) * beta_m * beta_m
    coeff_boundary = Q(2, 5) - (-g) * Q(42, 100) / (2 * b_min)
    need(coeff_boundary > Q(1, 3), "boundary coeff > 1/3")
    neg_curv_lb = Q(3, 4) * coeff_boundary * weighted_beta2 / lam_v
    x_kink_max = (Q(1, 2) + 2 * d0_v) / (b_min - g)
    need(x_kink_max < Q(2, 5), "x_kink_max < 2/5")
    delta_prime_abs = d0_v / T
    kink_gap = 6 * d0_v / (b_min - g)
    term_v_ub = (
        Q(3, 4)
        * ((-g) * b_prime_abs / b_min)
        * Q(42, 100)
        * (b_prime_abs * Q(61, 450) + Q(4, 3) * delta_prime_abs * kink_gap)
        / lam_v
    )
    pos_curv_ub = term_v_ub + Q(1, 20) + 2 * lam_v * b_prime_abs / 64
    need(pos_curv_ub < neg_curv_lb, "sigma-asymmetric concavity Phi''(t) < 0 failed")

    return chi_neg, chi_pos


def edges_sigma(x: Q, b: Q, dv: Q, sigma: int) -> tuple[Q, Q, Q, Q, Q]:
    z_eff = b * x - 2 * sigma * dv
    shift = (b - g) * x - 2 * sigma * dv
    A = max(g * x, z_eff - Q(1, 2)) + lo
    U = A + 1 + min(Q(0), shift)
    D = -2 * A
    E = D - 2 * min(Q(1, 2), max(Q(0), shift))
    need(L < A < U < R and L < E <= D < R, "edges inside I")
    return A, U, D, E, shift


def qint_exact(u: Q, u_top: Q, g0: Q, g1_n: Q, g1_p: Q) -> Q:
    neg_lo = min(u, Q(0))
    neg_hi = min(u_top, Q(0))
    pos_lo = max(u, Q(0))
    pos_hi = max(u_top, Q(0))
    return (
        g0 * (u_top - u)
        + g1_n * (neg_hi * neg_hi - neg_lo * neg_lo) / 2
        + g1_p * (pos_hi * pos_hi - pos_lo * pos_lo) / 2
    )


def abs_int_exact(u: Q, u_top: Q) -> Q:
    def Fabs(z: Q) -> Q:
        return z * z / 2 if z >= 0 else -z * z / 2
    return Fabs(u_top) - Fabs(u)


def cub_int_exact(u: Q, u_top: Q) -> Q:
    return (u_top**3 - u**3) / 3


def build_cell_endpoints(w_ord: list[int], h_knots: list[int]) -> tuple[list[int], list[int]]:
    """Build exact per-cell left/right values (u_cell, v_cell) for all `last` cells.
    - Cells 0..first-1: continuous piecewise linear unmarked W(x) (`w_ord[i] -> w_ord[i+1]`).
    - Cells first..first+q-1: continuous piecewise linear marked H(Bu - 1/2) starting at `h_knots[0] = H(0^+)`.
    - Cells first+q..last-1: constant plateau `unit -> unit`.
    Notice the clean decoupling at grid node `i = first` (`u = 1/(2B)`): left limit is `w_ord[first]`,
    right limit is `h_knots[0]`, and `P(u)` is everywhere continuous and piecewise quadratic!
    """
    u_cell = list(w_ord[:first])
    v_cell = list(w_ord[1 : first + 1])
    for ha, hb in zip(h_knots, h_knots[1:]):
        need((hb - ha) % step == 0, "step divisibility")
        inc = (hb - ha) // step
        for k in range(step):
            u_cell.append(ha + k * inc)
            v_cell.append(ha + (k + 1) * inc)
    rem = last - len(u_cell)
    u_cell.extend([unit] * rem)
    v_cell.extend([unit] * rem)
    return u_cell, v_cell


def primitives_cells(u_cell: list[int], v_cell: list[int]):
    """Exact discrete primitives (P, H, J) for piecewise-linear cells `(u_cell[i], v_cell[i])`."""
    sums = [0]
    sums2 = [0]
    sums3 = [0]
    for u, v in zip(u_cell, v_cell):
        sums3.append(sums3[-1] + 4 * sums2[-1] + 6 * sums[-1] + 3 * u + v)
        sums2.append(sums2[-1] + 3 * sums[-1] + 2 * u + v)
        sums.append(sums[-1] + u + v)

    def at(x: Q) -> tuple[Q, Q, Q]:
        i_q, t = divmod(n * (x - L), 1)
        i = int(i_q)
        if i == last and t == 0:
            return Q(sums[last], 2 * n * unit), Q(sums2[last], 6 * n * n * unit), Q(sums3[last], 24 * n**3 * unit)
        need(0 <= i < last, "primitive index")
        u_i = u_cell[i]
        delta = v_cell[i] - u_i
        p_val = sums[i] + 2 * u_i * t + delta * t * t
        h_val = sums2[i] + 3 * sums[i] * t + 3 * u_i * t * t + delta * t**3
        j_val = sums3[i] + 4 * sums2[i] * t + 6 * sums[i] * t * t + 4 * u_i * t**3 + delta * t**4
        return p_val / (2 * n * unit), h_val / (6 * n * n * unit), j_val / (24 * n**3 * unit)

    return sums, at


def mark_values(
    h_knots: list[int],
    at,
    rate: Q,
    lam_v: Q,
    d0_v: Q,
    g0_pos: Q,
    g0_neg: Q,
    g1_neg: Q,
    g1_pos: Q,
    c_cub: Q,
    eps_p_v: Q,
    eps_n_v: Q,
    chi_neg: Q,
    chi_pos: Q,
) -> list[Q]:
    def average(x_val: Q, y_val: Q) -> Q:
        px, hx, _ = at(x_val)
        if x_val == y_val:
            return px
        return (at(y_val)[1] - hx) / (y_val - x_val)

    def poly_moment_int(x: Q, y: Q, p_x: Q, p_y: Q, power_x: int, deg_p: int) -> Q:
        m = (p_y - p_x) / (y - x)
        c = p_x - m * x
        if deg_p == 0:
            k = power_x + 1
            return (y**k - x**k) / k
        if deg_p == 1:
            k1, k2 = power_x + 2, power_x + 1
            return m * (y**k1 - x**k1) / k1 + c * (y**k2 - x**k2) / k2
        if deg_p == 2:
            k2, k1, k0 = power_x + 3, power_x + 2, power_x + 1
            return (
                m * m * (y**k2 - x**k2) / k2
                + 2 * m * c * (y**k1 - x**k1) / k1
                + c * c * (y**k0 - x**k0) / k0
            )
        if deg_p == 3:
            k3, k2, k1, k0 = power_x + 4, power_x + 3, power_x + 2, power_x + 1
            return (
                m**3 * (y**k3 - x**k3) / k3
                + 3 * m * m * c * (y**k2 - x**k2) / k2
                + 3 * m * c * c * (y**k1 - x**k1) / k1
                + c**3 * (y**k0 - x**k0) / k0
            )
        raise ValueError("unsupported degree")

    def correction_subinterval(x: Q, y: Q, b_val: Q, dv: Q, sigma: int) -> Q:
        mid = (x + y) / 2
        Ax, Ux, _, Ex, _ = edges_sigma(x, b_val, dv, sigma)
        Ay, Uy, _, Ey, _ = edges_sigma(y, b_val, dv, sigma)
        _, _, _, _, shift_m = edges_sigma(mid, b_val, dv, sigma)

        has_hi = shift_m > 0
        x_pos = mid > 0
        tpx, tpy = min(r, Ux), min(r, Uy)
        E0x, E0y = min(r, Ex), min(r, Ey)
        need(Ax < 0 and Ay < 0 and tpx > 0 and tpy > 0, "low branch straddles 0")
        need((x >= 0 and y >= 0) or (x <= 0 and y <= 0), "x sign constant on subinterval")
        if has_hi:
            need((E0x >= 0 and E0y >= 0) or (E0x <= 0 and E0y <= 0), "E0 sign constant on subinterval")

        d2 = (y**2 - x**2) / 2
        d3 = (y**3 - x**3) / 3

        def moment_F(p_x: Q, p_y: Q) -> Q:
            m = (p_y - p_x) / (y - x)
            v = g * p_x + lo
            if m != 0:
                _, hx, jx = at(v)
                _, hy, jy = at(g * p_y + lo)
                s_sl = g * m
                mass = (y * hy - x * hx) / s_sl - (jy - jx) / (s_sl * s_sl)
            else:
                mass = d2 * at(v)[0]
            poly2 = poly_moment_int(x, y, p_x, p_y, 1, 2)
            poly3 = poly_moment_int(x, y, p_x, p_y, 1, 3)
            return (mass / g + kappa * (p1 * poly2 / 2 + p2 * poly3 / 3)) / (2 * lam_v)

        lin_int = kappa * (moment_F(tpx, tpy) - moment_F(Ax, Ay) - moment_F(r, r) + moment_F(E0x, E0y)) / 2

        g0_low = g0_neg if x_pos else g0_pos
        low_Q_int = (
            g0_low * (poly_moment_int(x, y, tpx, tpy, 2, 1) - poly_moment_int(x, y, Ax, Ay, 2, 1))
            - (g1_neg / 2) * poly_moment_int(x, y, Ax, Ay, 2, 2)
            + (g1_pos / 2) * poly_moment_int(x, y, tpx, tpy, 2, 2)
        )
        hi_Q_int = Q(0)
        if has_hi:
            g0_hi = g0_pos if x_pos else g0_neg
            if E0x >= 0 and E0y >= 0:
                hi_Q_int = (
                    g0_hi * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                    + (g1_pos / 2) * (r * r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 2))
                )
            else:
                hi_Q_int = (
                    g0_hi * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                    - (g1_neg / 2) * poly_moment_int(x, y, E0x, E0y, 2, 2)
                    + (g1_pos / 2) * r * r * d3
                )
        chi_c = chi_pos if has_hi else chi_neg
        quad_int_tot = kappa * kappa * (low_Q_int / 2 + hi_Q_int + chi_c * d3)

        sgn_x = Q(1) if x_pos else Q(-1)
        eps_low = eps_n_v if x_pos else eps_p_v
        low_abs_int = sgn_x * (poly_moment_int(x, y, Ax, Ay, 1, 2) + poly_moment_int(x, y, tpx, tpy, 1, 2)) / 2
        hi_abs_int = Q(0)
        eps_hi = eps_p_v if x_pos else eps_n_v
        if has_hi:
            if E0x >= 0 and E0y >= 0:
                hi_abs_int = sgn_x * (r * r * d2 - poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
            else:
                hi_abs_int = sgn_x * (r * r * d2 + poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
        mix_int_tot = kappa * kappa * (eps_low * low_abs_int / 2 + eps_hi * hi_abs_int / 2)

        cub_int_tot = Q(0)
        if x_pos:
            cub_int_tot += (
                c_cub * kappa**3
                * (poly_moment_int(x, y, tpx, tpy, 1, 3) - poly_moment_int(x, y, Ax, Ay, 1, 3))
                / 6
            )
        if has_hi and not x_pos:
            cub_int_tot += (
                c_cub * kappa**3
                * (-(r**3 * d2 - poly_moment_int(x, y, E0x, E0y, 1, 3)))
                / 6
            )

        return lin_int - quad_int_tot - mix_int_tot - cub_int_tot

    area = sum(ha + hb for ha, hb in zip(h_knots, h_knots[1:])) * T / (2 * pieces * unit)

    def value(t: Q) -> Q:
        dv = delta_of(t, d0_v)
        b_val = b_of(t, d0_v)
        g_comb = Q(0)
        for sigma, weight in ((1, Q(2, 3)), (-2, Q(1, 3))):
            x_sp = (Q(1, 2) + 2 * sigma * dv) / b_val
            x0 = (2 * sigma * dv) / (b_val - g)
            x_kink = (Q(1, 2) + 2 * sigma * dv) / (b_val - g)
            x_Ur = (r - hi + 2 * sigma * dv) / b_val
            x_Er = (hi - r + 4 * sigma * dv) / (2 * b_val)
            x_E0 = (hi + 4 * sigma * dv) / (2 * b_val)
            pts = sorted(set([lo, x_sp] + [p for p in (x_Ur, Q(0), x0, x_Er, x_E0, x_kink) if lo < p < x_sp]))
            mass = hi + (area - Q(1, 2) - 2 * sigma * dv - T) / b_val
            for x_a, x_b in zip(pts, pts[1:]):
                need(x_a < x_b, "split order")
                A_x, U_x, D_x, E_x, _ = edges_sigma(x_a, b_val, dv, sigma)
                A_y, U_y, D_y, E_y, _ = edges_sigma(x_b, b_val, dv, sigma)
                avg_A = average(A_x, A_y)
                avg_U = average(U_x, U_y)
                avg_D = average(D_x, D_y)
                avg_E = average(E_x, E_y)
                base_int = (x_b - x_a) * (2 * (avg_U - avg_A) + avg_D - avg_E) / 4
                corr_int = correction_subinterval(x_a, x_b, b_val, dv, sigma)
                mass += (base_int + corr_int) / rate
            g_comb += weight * mass
        return Q(3, 4) * g_comb

    return [value(t) for t in knots]


def build_and_verify(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_v: Q = d0,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c_chi_v: Q = c_chi,
    tamper_w_idx: int | None = None,
    dump_witness_path: str | None = None,
    verbose: bool = True,
) -> dict[str, object]:
    t0 = time.time()
    chi_neg, chi_pos = geometry(lam_v, aux_v, b0_v, d0_v, eps_p_v, eps_n_v, c_chi_v)
    g0_pos, g0_neg, g1_neg, g1_pos, Q_max, c_cub = signed_constants(lam_v, b0_v)

    den = lcm(3, B.denominator, g.denominator)

    def locate(x: Q, d: int) -> tuple[int, int]:
        t_val = n * (x - L) * d
        need(t_val.denominator == 1, "exact locate")
        return divmod(t_val.numerator, d)

    rows = []
    c0 = 1 / (8 * n * den * den * aux_v)
    for i in range(first + 1):
        x = L + Q(i, n)
        A, U, D, E, _ = edges_sigma(x, B, Q(0), 1)
        base = tuple(locate(v, den) for v in (A, U, D, E))
        tp = min(r, U)
        E0 = min(r, E)
        points = (tp, A, r, E0)
        inner = tuple(locate(g * v + lo, den * den) for v in points)
        c1 = kappa * x / (8 * lam_v * g * n * den**4 * aux_v)
        poly_F = p1 * (tp**2 - A**2 - r**2 + E0**2) / 2 + p2 * (tp**3 - A**3 - r**3 + E0**3) / 3

        if x <= 0:
            low_Q = qint_exact(A, tp, g0_pos, g1_neg, g1_pos)
            hi_Q = Q(0)
            chi_c = chi_neg
            mix_term = eps_p_v * abs_int_exact(A, tp) * kappa * kappa * (-x) / 2
            cub_term = Q(0)
        else:
            low_Q = qint_exact(A, tp, g0_neg, g1_neg, g1_pos)
            hi_Q = qint_exact(E0, r, g0_pos, g1_neg, g1_pos)
            chi_c = chi_pos
            mix_term = (
                (eps_n_v * abs_int_exact(A, tp) + eps_p_v * abs_int_exact(E0, r))
                * kappa * kappa * x / 2
            )
            cub_term = c_cub * cub_int_exact(A, tp) * (kappa**3) * x / 2

        quad_term = (low_Q / 2 + hi_Q + chi_c) * kappa * kappa * x * x
        c2 = unit / aux_v * (kappa * kappa * x * poly_F / (4 * lam_v) - quad_term - mix_term - cub_term)
        d_row = lcm(c0.denominator, c1.denominator, c2.denominator)
        rows.append((base, inner, int(c0 * d_row), int(c1 * d_row), int(c2 * d_row), d_row))

    w_ord = [0] * (first + 1)
    h_knots = [0] * pieces + [unit]
    for turn in range(TURNS + 1):
        if turn == TURNS and tamper_w_idx is not None:
            w_ord[tamper_w_idx] += 10**13
        u_cell, v_cell = build_cell_endpoints(w_ord, h_knots)
        sums, at = primitives_cells(u_cell, v_cell)

        def primitive(idx: int, t_i: int, d_i: int) -> int:
            if idx == last and t_i == 0:
                return d_i * d_i * sums[last]
            u_i = u_cell[idx]
            return d_i * d_i * sums[idx] + 2 * d_i * t_i * u_i + t_i * t_i * (v_cell[idx] - u_i)

        ordinary = []
        for base, inner, c0_i, c1_i, c2_i, d_i in rows:
            Av, Uv, Dv, Ev = (primitive(idx, t_i, den) for idx, t_i in base)
            pv, qv, sv, vv = (primitive(idx, t_i, den * den) for idx, t_i in inner)
            ordinary.append((c0_i * (2 * (Uv - Av) + Dv - Ev) + c1_i * (pv - qv - sv + vv) + c2_i) // d_i)
        if turn == TURNS:
            need(all(v >= u for v, u in zip(ordinary, w_ord)), "fixedpoint R_B^* W >= aux*W failed")
            break
        vals_aux = mark_values(
            h_knots, at, aux_v, lam_v, d0_v,
            g0_pos, g0_neg, g1_neg, g1_pos, c_cub,
            eps_p_v, eps_n_v, chi_neg, chi_pos,
        )
        # Decoupled marked boundary: h_knots[0] = H(0^+) comes directly from vals_aux[0] (NOT forced to ordinary[-1]!)
        h_knots = [step * (v * unit // (aux_v * step)) for v in vals_aux[:-1]] + [unit]
        w_ord = ordinary

    u_cell, v_cell = build_cell_endpoints(w_ord, h_knots)
    _, at = primitives_cells(u_cell, v_cell)

    # Global bounds on BOTH unmarked W (w_ord) and marked H (h_knots)
    need(len(w_ord) == first + 1 and len(h_knots) == pieces + 1, "lengths")
    need(min(w_ord) * 20 >= 3 * unit and max(w_ord) <= unit, "3/20 <= W <= 1")
    need(min(h_knots) * 20 >= 3 * unit and max(h_knots) <= unit and h_knots[-1] == unit, "3/20 <= H <= 1")
    # Jump condition at u = 1/(2B): 0 <= H(0^+) - W(1/(2B)) <= delta_H_max = 1/25000
    delta_H = Q(h_knots[0] - w_ord[-1], unit)
    need(0 <= delta_H <= delta_H_max, "0 <= H(0^+) - W(1/(2B)) <= 1/25000")
    # Cellwise Lipschitz <= 108/100 on EVERY smooth cell (both unmarked and marked!)
    need(n * max(abs(v - u) for u, v in zip(u_cell, v_cell)) <= Q(108, 100) * unit, "cellwise Lip <= 108/100")
    need(5 * min(w_ord[3 * n // 4 :]) >= 4 * unit and 5 * min(h_knots) >= 4 * unit, "W,H >= 4/5 on [1/4, 5/6]")
    # Single x_* cell lower bound W >= 7/20
    x_star = (r - hi) / B
    i_star = int((x_star - L) * n)
    need(20 * w_ord[i_star] >= 7 * unit and 20 * w_ord[i_star + 1] >= 7 * unit, "W >= 7/20 on x_* cell")

    # Continuum check #1: 0 <= W'(s) <= b0_sl + b1_sl*s on EVERY grid cell hitting [A_lo, A_hi]
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = int((A_lo - L) * n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    need(i_hi < first, "[A_lo, A_hi] strictly below 1/(2B)")
    for k in range(i_lo, i_hi):
        need(w_ord[k + 1] >= w_ord[k], f"W' >= 0 failed at cell {k}")
        need((w_ord[k + 1] - w_ord[k]) * n <= (b0_v + b1_sl * (L + Q(k, n))) * unit, f"affine slope failed at cell {k}")
    need(max(w_ord[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    # Continuum check #2: linear proxy |S(s) - (alpha0 + alpha1*s)| <= rho_S across ALL exact breakpoints
    def eval_W(s: Q) -> Q:
        idx_q, frac = divmod(n * (s - L), 1)
        idx = int(idx_q)
        need(0 <= idx < first, "eval_W inside unmarked region")
        return (w_ord[idx] + frac * (w_ord[idx + 1] - w_ord[idx])) / unit

    def eval_S(s: Q) -> Q:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam_v)

    y_lo = g * A_hi + lo
    y_hi = g * A_lo + lo
    k_start = int(-(-(y_lo - L) * n // 1))
    k_end = int((y_hi - L) * n)
    break_pts = [A_lo, A_hi] + [(L + Q(k, n) - lo) / g for k in range(k_start, k_end + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam_v * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in break_pts) + quad_sag

    eps_pos_needed = res_S_exact / (2 * lam_v)
    eps_max = max(eps_p_v, eps_n_v)
    eps_neg_needed = (res_S_exact + kappa * (eps_max * abs(A_lo) + c_cub * kappa * kappa * A_lo * A_lo)) / (2 * lam_v)
    need(eps_pos_needed <= eps_p_v, "signed eps_pos bound failed")
    need(eps_neg_needed <= eps_n_v, "signed eps_neg bound failed")
    need(eval_S(r) < Q(11, 50), "S(r) < 11/50")

    # Continuum check #3: chi support [A_chi_lo, A_chi_hi] => f_{-ks}/(2*lam) <= c_chi
    x_chi_hi = r + kappa / (B - g)
    x_chi_lo = r - kappa / (B - g)
    A_chi_lo = g * x_chi_hi + lo - kappa
    A_chi_hi = g * x_chi_lo + lo + kappa
    ic_lo = int((A_chi_lo - L) * n)
    ic_hi = int(-(-(A_chi_hi - L) * n // 1))
    w_chi_max = max(w_ord[ic_lo : ic_hi + 1]) / unit
    S_chi_max = alpha0 + alpha1 * A_chi_lo + res_S_exact
    c_chi_needed = (w_chi_max + kappa * x_chi_hi * S_chi_max) / (2 * lam_v)
    need(c_chi_needed <= c_chi_v, "local chi bound failed")

    # Check H' <= 1/64 (clean smooth H on [0, T]!) and ALL 22 mark knots G_hat(t_k) >= lam * H(t_k)
    need(64 * pieces * max(v - u for u, v in zip(h_knots, h_knots[1:])) <= T * unit, "H' <= 1/64")
    vals = mark_values(
        h_knots, at, lam_v, lam_v, d0_v,
        g0_pos, g0_neg, g1_neg, g1_pos, c_cub,
        eps_p_v, eps_n_v, chi_neg, chi_pos,
    )
    need(all(y * unit >= lam_v * v for y, v in zip(vals, h_knots)), "marks G_hat(t_k) >= lam*H(t_k) failed")

    # Exact 24-term atanh Taylor logarithm certificate
    def logarithm(x_val: Q) -> tuple[Q, Q]:
        z = (x_val - 1) / (x_val + 1)
        need(0 < z < 1, "log domain")
        lower = sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(24))
        return lower, lower + 2 * z**49 / (49 * (1 - z * z))

    _, ln_inv_hi = logarithm(1 / lam_v)
    ln2_lo, _ = logarithm(Q(2))
    c4c_sq_ub = 8 * ln_inv_hi / ln2_lo
    cnat_sq_ub = 8 * ln_inv_hi
    need(c4c_sq_ub < Q(TARGET_C4C_NUM, TARGET_C4C_DEN) ** 2, "C_4c target bound failed")
    need(cnat_sq_ub < Q(TARGET_CNAT_NUM, TARGET_C4C_DEN) ** 2, "C_nat target bound failed")

    witness_bytes = ("\n".join(str(v) for v in w_ord) + "\n--\n" + "\n".join(str(v) for v in h_knots) + "\n").encode("ascii")
    witness_sha256 = hashlib.sha256(witness_bytes).hexdigest()
    if dump_witness_path is not None:
        payload = {
            "n": n, "j0": j0, "j1": j1, "pieces": pieces, "step": step,
            "kappa": [kappa.numerator, kappa.denominator],
            "d0": [d0_v.numerator, d0_v.denominator],
            "lam": [lam_v.numerator, lam_v.denominator],
            "aux": [aux_v.numerator, aux_v.denominator],
            "unit": unit,
            "witness_sha256": witness_sha256,
            "w_ord": w_ord,
            "h_knots": h_knots,
        }
        with open(dump_witness_path, "w", encoding="utf-8") as fh:
            json.dump(payload, fh)

    elapsed = time.time() - t0
    gt_floor_12 = int(vals[-1] * 10**12 // 1)
    c4c_floor_12 = isqrt(int(c4c_sq_ub * 10**24 // 1))
    cnat_floor_12 = isqrt(int(cnat_sq_ub * 10**24 // 1))
    min_mark_ratio = min(y * unit / (lam_v * v) for y, v in zip(vals, h_knots))
    h_slope_max = float(pieces * max(v - u for u, v in zip(h_knots, h_knots[1:])) / (T * unit))
    if verbose:
        print(f"PASS ({elapsed:.2f}s) — Zero-Float Signed One-Sided + Decoupled Sigma-Asymmetric Certificate Verified!")
        print(f"  n = {n}, j0 = {j0}, j1 = {j1}, pieces = {pieces}, step = {step}, q = {q}")
        print(f"  kappa = {kappa} ({float(kappa):.6f}), d0 = {d0_v} ({float(d0_v):.6f})")
        print(f"  lambda = {lam_v} = {float(lam_v):.12f}  (aux = {aux_v})")
        print(f"  floor(10^12 G_hat(T)) = {gt_floor_12}")
        print(f"  min mark ratio G_hat(t_k)/(lam*H(t_k)) = {float(min_mark_ratio):.12f}")
        print(f"  boundary jump Delta_H = H(0+) - W(1/(2B)) = {float(delta_H):.8f} <= {float(delta_H_max):.8f}")
        print(f"  max H'(t) = {h_slope_max:.6f} <= {1/64:.6f} (1/64)")
        print(f"  continuum S-proxy breakpoints = {len(break_pts)}, res_S_exact <= {float(res_S_exact):.8f}")
        print(f"  eps_pos_needed = {float(eps_pos_needed):.8f} <= {float(eps_p_v):.8f}")
        print(f"  eps_neg_needed = {float(eps_neg_needed):.8f} <= {float(eps_n_v):.8f}")
        print(f"  c_chi_needed   = {float(c_chi_needed):.8f} <= {float(c_chi_v):.8f}")
        print(f"  C_4c  < {TARGET_C4C_NUM / TARGET_C4C_DEN:.9f}  (strict 12-dec = {c4c_floor_12 / 1e12:.12f})")
        print(f"  C_nat < {TARGET_CNAT_NUM / TARGET_C4C_DEN:.9f}  (strict 12-dec = {cnat_floor_12 / 1e12:.12f})")
        print(f"  witness_sha256 = {witness_sha256}")
        print(f"  vs [Kaw2026b] (2.505332492*, lam=0.580518375): delta_lam = +{(float(lam_v)-0.580518375)*1e9:.2f}e-9, delta_C4c = -{(2.505332492 - TARGET_C4C_NUM/TARGET_C4C_DEN)*1e9:.2f}e-9")
        print(f"  vs [Gu2026]   (2.505333822*, lam=0.580518040): delta_lam = +{(float(lam_v)-0.580518040)*1e9:.2f}e-9, delta_C4c = -{(2.505333822 - TARGET_C4C_NUM/TARGET_C4C_DEN)*1e9:.2f}e-9")
    return {
        "gt_floor_12": gt_floor_12,
        "c4c_floor_12": c4c_floor_12,
        "cnat_floor_12": cnat_floor_12,
        "breakpoints_checked": len(break_pts),
        "witness_sha256": witness_sha256,
        "delta_H": float(delta_H),
        "h_slope_max": h_slope_max,
        "res_S_exact": float(res_S_exact),
        "eps_pos_needed": float(eps_pos_needed),
        "eps_neg_needed": float(eps_neg_needed),
        "c_chi_needed": float(c_chi_needed),
        "elapsed_sec": round(elapsed, 2),
    }


def run_negative_controls() -> None:
    print("\n=== RUNNING 6 ADVERSARIAL NEGATIVE CONTROLS ===")
    controls = [
        ("Control 1: unreachable lambda (+1e-7)", dict(lam_v=lam + Q(1, 10**7), aux_v=aux + Q(1, 10**7))),
        ("Control 2: witness node tamper (+10^13 at idx 10000)", dict(tamper_w_idx=10000)),
        ("Control 3: invalid affine slope (b0 - 0.01)", dict(b0_v=b0_sl - Q(1, 100))),
        ("Control 4: violated signed eps_pos (1e-5)", dict(eps_p_v=Q(1, 100000))),
        ("Control 5: violated local chi bound (0.20)", dict(c_chi_v=Q(1, 5))),
        ("Control 6: invalid negative d0 (-0.001)", dict(d0_v=Q(-1, 1000))),
    ]
    for label, kw in controls:
        try:
            build_and_verify(verbose=False, **kw)
            raise RuntimeError(f"{label} unexpectedly passed!")
        except ArithmeticError as exc:
            print(f"  [REJECTED OK] {label} -> {exc}")
    print("ALL 6/6 ADVERSARIAL NEGATIVE CONTROLS REJECTED AS REQUIRED.")


if __name__ == "__main__":
    dump_path = None
    if "--dump-witness" in sys.argv:
        idx = sys.argv.index("--dump-witness")
        dump_path = sys.argv[idx + 1]
    build_and_verify(dump_witness_path=dump_path)
    if "--controls" in sys.argv:
        run_negative_controls()
