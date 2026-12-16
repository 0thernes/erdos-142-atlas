#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Zero-shared-code, zero-float, zero-`math` blind independent rational verifier
for the Signed One-Sided Second-Order Memory + Decoupled-Boundary Sigma-Asymmetric
Behrend 4c world record (C_4c < 2.505332346, C_nat < 2.085825997, lambda = 145129603 / 250000000).

Does NOT import `verify.py`. Reads the serialized exact integer witness
`witness_n49152.json` (`w_ord` on [-1/2, 1/(2B)] and decoupled `h_knots` on (0, T]),
verifies its SHA-256 digest from raw ASCII integers, and independently replays
every inequality from scratch using completely independent integration formulas
(direct per-cell trapezoid primitives and exact degree-5 Boole quadrature on
polynomial integrands, which is algebraically EXACT for degree <= 5!).

Usage:
    python3 -I -B verify_independent.py witness_n49152.json
    python3 -I -B verify_independent.py witness_n49152.json --controls
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
from fractions import Fraction as F


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"BLIND VERIFICATION FAILED: {msg}")


def boole_exact_poly(fn, x0: F, x1: F) -> F:
    """Exact rational Boole's rule on [x0, x1]: algebraically EXACT for degree <= 5 polynomials!"""
    h = (x1 - x0) / 4
    y0 = fn(x0)
    y1 = fn(x0 + h)
    y2 = fn(x0 + 2 * h)
    y3 = fn(x0 + 3 * h)
    y4 = fn(x1)
    return (x1 - x0) * (7 * y0 + 32 * y1 + 12 * y2 + 32 * y3 + 7 * y4) / 90


def blind_verify(
    witness_path: str,
    lam_override: F | None = None,
    aux_override: F | None = None,
    tamper_idx: int | None = None,
    eps_pos_override: F | None = None,
    eps_neg_override: F | None = None,
    c_chi_override: F | None = None,
    verbose: bool = True,
) -> dict[str, object]:
    t_start = time.time()
    with open(witness_path, "r", encoding="utf-8") as fh:
        data = json.load(fh)

    w_ord: list[int] = list(data["w_ord"])
    h_knots: list[int] = list(data["h_knots"])
    raw_bytes = ("\n".join(str(v) for v in w_ord) + "\n--\n" + "\n".join(str(v) for v in h_knots) + "\n").encode("ascii")
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    check(raw_sha == data["witness_sha256"], "witness_sha256 mismatch")

    if tamper_idx is not None:
        w_ord[tamper_idx] += 10**12

    n = int(data["n"])
    j0 = int(data["j0"])
    j1 = int(data["j1"])
    pieces = int(data["pieces"])
    step = int(data["step"])
    q = pieces * step
    unit = int(data["unit"])

    kappa = F(data["kappa"][0], data["kappa"][1])
    d0 = F(data["d0"][0], data["d0"][1])
    lam = lam_override if lam_override is not None else F(data["lam"][0], data["lam"][1])
    aux = aux_override if aux_override is not None else F(data["aux"][0], data["aux"][1])

    L, R = F(-1, 2), F(5, 6)
    lo, hi = F(-1, 3), F(2, 3)
    a = F(n, 4 * j0)
    B = F(n, 2 * j1)
    g = B - 2 * a
    T = F(q, n) * B
    r = F(j0, n)
    first = n // 2 + j1
    last = (4 * n) // 3

    b0_sl = F(2533, 2000)
    b1_sl = F(381, 500)
    alpha0 = F(267597, 1000000)
    alpha1 = F(-151837, 1000000)
    eps_pos = eps_pos_override if eps_pos_override is not None else F(7, 200000)
    eps_neg = eps_neg_override if eps_neg_override is not None else F(7, 200000)
    c_chi = c_chi_override if c_chi_override is not None else F(223, 1000)
    delta_H_max = F(1, 25000)

    p1 = alpha0 - alpha1 / 3
    p2 = alpha1 * g
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa

    g0_pos = (b0_sl + b1_sl * (kappa / 3 - F(1, 3))) / (4 * lam)
    g0_neg = (b0_sl - b1_sl / 3) / (4 * lam)
    g1_pos = (b1_sl * g) / (4 * lam)
    g1_neg = (b1_sl * g + kappa * alpha1) / (4 * lam)
    Q_max = g0_pos + g1_neg * A_lo
    c_cub = Q_max / (2 * lam)
    chi_neg = c_chi / (4 * (B - g))
    chi_pos = 3 * c_chi / (4 * (B - g))

    # 1. Structure, global bounds, decoupled boundary jump, and cellwise Lipschitz
    check(len(w_ord) == first + 1 and len(h_knots) == pieces + 1, "lengths")
    check(min(w_ord) * 20 >= 3 * unit and max(w_ord) <= unit, "3/20 <= W <= 1")
    check(min(h_knots) * 20 >= 3 * unit and max(h_knots) <= unit and h_knots[-1] == unit, "3/20 <= H <= 1")
    delta_H = F(h_knots[0] - w_ord[-1], unit)
    check(0 <= delta_H <= delta_H_max, "0 <= H(0+) - W(1/(2B)) <= 1/25000")

    u_cell = list(w_ord[:first])
    v_cell = list(w_ord[1 : first + 1])
    for ha, hb in zip(h_knots, h_knots[1:]):
        check((hb - ha) % step == 0, "mark step divisibility")
        inc = (hb - ha) // step
        for k_s in range(step):
            u_cell.append(ha + k_s * inc)
            v_cell.append(ha + (k_s + 1) * inc)
    rem = last - len(u_cell)
    u_cell.extend([unit] * rem)
    v_cell.extend([unit] * rem)

    check(n * max(abs(v - u) for u, v in zip(u_cell, v_cell)) <= F(108, 100) * unit, "cellwise Lip <= 1.08")
    check(5 * min(w_ord[3 * n // 4 :]) >= 4 * unit and 5 * min(h_knots) >= 4 * unit, "W,H >= 4/5 on [1/4, 5/6]")
    x_star = (r - hi) / B
    i_star = int((x_star - L) * n)
    check(20 * w_ord[i_star] >= 7 * unit and 20 * w_ord[i_star + 1] >= 7 * unit, "W >= 7/20 on x_* cell")

    # Build independent per-cell cumulative primitives
    P_tab = [0] * (last + 1)
    H_tab = [0] * (last + 1)
    J_tab = [0] * (last + 1)
    for k in range(last):
        uk, vk = u_cell[k], v_cell[k]
        P_tab[k + 1] = P_tab[k] + uk + vk
        H_tab[k + 1] = H_tab[k] + 3 * P_tab[k] + 2 * uk + vk
        J_tab[k + 1] = J_tab[k] + 4 * H_tab[k] + 6 * P_tab[k] + 3 * uk + vk

    def eval_W_ord(x: F) -> F:
        u = (x - L) * n
        i = int(u // 1)
        f = u - i
        check(0 <= i < first, "W_ord domain")
        return F(w_ord[i], unit) + f * F(w_ord[i + 1] - w_ord[i], unit)

    def eval_P(x: F) -> F:
        u = (x - L) * n
        i = int(u // 1)
        f = u - i
        if i == last and f == 0:
            return F(P_tab[last], 2 * n * unit)
        check(0 <= i < last, "P domain")
        return (P_tab[i] + 2 * u_cell[i] * f + (v_cell[i] - u_cell[i]) * f * f) / (2 * n * unit)

    def eval_PHJ(x: F) -> tuple[F, F, F]:
        u = (x - L) * n
        i = int(u // 1)
        f = u - i
        if i == last and f == 0:
            return (
                F(P_tab[last], 2 * n * unit),
                F(H_tab[last], 6 * n * n * unit),
                F(J_tab[last], 24 * n**3 * unit),
            )
        check(0 <= i < last, "PHJ domain")
        dw = v_cell[i] - u_cell[i]
        pv = (P_tab[i] + 2 * u_cell[i] * f + dw * f * f) / (2 * n * unit)
        hv = (H_tab[i] + 3 * P_tab[i] * f + 3 * u_cell[i] * f * f + dw * f**3) / (6 * n * n * unit)
        jv = (J_tab[i] + 4 * H_tab[i] * f + 6 * P_tab[i] * f * f + 4 * u_cell[i] * f**3 + dw * f**4) / (24 * n**3 * unit)
        return pv, hv, jv

    def eval_F_antideriv(s: F) -> F:
        return eval_P(g * s + lo) / g + kappa * (p1 * s * s / 2 + p2 * s**3 / 3)

    def eval_qint(u0: F, u1: F, g0_v: F) -> F:
        if u1 <= 0:
            return g0_v * (u1 - u0) + g1_neg * (u1 * u1 - u0 * u0) / 2
        if u0 >= 0:
            return g0_v * (u1 - u0) + g1_pos * (u1 * u1 - u0 * u0) / 2
        return g0_v * (u1 - u0) - g1_neg * u0 * u0 / 2 + g1_pos * u1 * u1 / 2

    def eval_absint(u0: F, u1: F) -> F:
        if u1 <= 0:
            return (u0 * u0 - u1 * u1) / 2
        if u0 >= 0:
            return (u1 * u1 - u0 * u0) / 2
        return (u0 * u0 + u1 * u1) / 2

    def eval_Rstar_at(x: F, b_val: F, dv: F, sigma: int) -> F:
        z_eff = b_val * x - 2 * sigma * dv
        shift = (b_val - g) * x - 2 * sigma * dv
        A = max(g * x, z_eff - F(1, 2)) + lo
        U = A + 1 + min(F(0), shift)
        D = -2 * A
        E = D - 2 * min(F(1, 2), max(F(0), shift))
        tp = min(r, U)
        E0 = min(r, E)
        base = (eval_P(U) - eval_P(A)) / 2 + (eval_P(D) - eval_P(E)) / 4
        J_val = eval_F_antideriv(tp) - eval_F_antideriv(A) - eval_F_antideriv(r) + eval_F_antideriv(E0)
        lin = (kappa * x / (4 * lam)) * J_val
        low_Q = eval_qint(A, tp, g0_pos if x <= 0 else g0_neg)
        hi_Q = eval_qint(E0, r, g0_pos if x >= 0 else g0_neg) if shift > 0 else F(0)
        chi_c = chi_pos if shift > 0 else chi_neg
        quad = kappa * kappa * x * x * (low_Q / 2 + hi_Q + chi_c)
        abs_x = x if x >= 0 else -x
        low_abs = eval_absint(A, tp)
        hi_abs = eval_absint(E0, r) if shift > 0 else F(0)
        eps_l = eps_pos if x <= 0 else eps_neg
        eps_h = eps_pos if x >= 0 else eps_neg
        mix = kappa * kappa * abs_x * (eps_l * low_abs / 2 + eps_h * hi_abs / 2)
        cub = F(0)
        if x > 0:
            cub += c_cub * (kappa**3) * x * (tp**3 - A**3) / 6
        if shift > 0 and x < 0:
            cub += c_cub * (kappa**3) * (-x) * (r**3 - E0**3) / 6
        return base + lin - quad - mix - cub

    # 2. Verify ALL 45,279 ordinary grid nodes directly
    min_ord_slack = None
    for i in range(first + 1):
        xi = L + F(i, n)
        lhs = eval_Rstar_at(xi, B, F(0), 1)
        rhs = aux * F(w_ord[i], unit)
        check(lhs >= rhs, f"ordinary fixedpoint failed at node i={i}")
        slack = lhs - rhs
        if min_ord_slack is None or slack < min_ord_slack:
            min_ord_slack = slack

    # 3. Verify continuum affine slope, linear S-proxy, eps_+, eps_-, c_chi, H' <= 1/64
    i_lo = int((A_lo - L) * n // 1)
    i_hi = int(-(-(A_hi - L) * n // 1))
    for k in range(i_lo, i_hi):
        check(w_ord[k + 1] >= w_ord[k], f"W' >= 0 failed at cell {k}")
        check((w_ord[k + 1] - w_ord[k]) * n <= (b0_sl + b1_sl * (L + F(k, n))) * unit, f"W' <= b0+b1*s failed at {k}")
    check(max(w_ord[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    def eval_S(s: F) -> F:
        return (eval_W_ord(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam)

    y_lo, y_hi = g * A_hi + lo, g * A_lo + lo
    ks = int(-(-(y_lo - L) * n // 1))
    ke = int((y_hi - L) * n // 1)
    bpts = [A_lo, A_hi] + [(L + F(k, n) - lo) / g for k in range(ks, ke + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam * (g * n) ** 2)
    rho_S = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in bpts) + quad_sag
    check(rho_S / (2 * lam) <= eps_pos, "blind eps_pos failed")
    check((rho_S + kappa * (max(eps_pos, eps_neg) * abs(A_lo) + c_cub * kappa * kappa * A_lo * A_lo)) / (2 * lam) <= eps_neg, "blind eps_neg failed")
    check(eval_S(r) < F(11, 50), "blind S(r) < 11/50 failed")

    x_chi_hi = r + kappa / (B - g)
    x_chi_lo = r - kappa / (B - g)
    ic_lo = int((g * x_chi_hi + lo - kappa - L) * n // 1)
    ic_hi = int(-(-(g * x_chi_lo + lo + kappa - L) * n // 1))
    w_chi_max = F(max(w_ord[ic_lo : ic_hi + 1]), unit)
    S_chi_max = alpha0 + alpha1 * (g * x_chi_hi + lo - kappa) + rho_S
    check((w_chi_max + kappa * x_chi_hi * S_chi_max) / (2 * lam) <= c_chi, "blind c_chi failed")
    check(64 * pieces * max(h_knots[k + 1] - h_knots[k] for k in range(pieces)) <= T * unit, "blind H' <= 1/64 failed")

    # 4. Verify ALL 22 mark knots independently via Boole degree-5 exact quadrature + primitives
    area = sum(h_knots[k] + h_knots[k + 1] for k in range(pieces)) * T / (2 * pieces * unit)

    def int_P_affine(x0: F, x1: F, v0: F, v1: F) -> F:
        if v0 == v1:
            return (x1 - x0) * eval_P(v0)
        return (x1 - x0) * (eval_PHJ(v1)[1] - eval_PHJ(v0)[1]) / (v1 - v0)

    def int_x_P_affine(x0: F, x1: F, v0: F, v1: F) -> F:
        if v0 == v1:
            return ((x1 * x1 - x0 * x0) / 2) * eval_P(v0)
        slope = (v1 - v0) / (x1 - x0)
        _, h0, j0_v = eval_PHJ(v0)
        _, h1, j1_v = eval_PHJ(v1)
        return (x1 * h1 - x0 * h0) / slope - (j1_v - j0_v) / (slope * slope)

    gt_vals = []
    for k_t in range(pieces + 1):
        t_val = F(k_t, pieces) * T
        dv = d0 * (1 - t_val / T)
        b_val = B * (1 - 3 * t_val) - 6 * dv
        g_comb = F(0)
        for sigma, weight in ((1, F(2, 3)), (-2, F(1, 3))):
            x_sp = (F(1, 2) + 2 * sigma * dv) / b_val
            x0 = (2 * sigma * dv) / (b_val - g)
            x_kink = (F(1, 2) + 2 * sigma * dv) / (b_val - g)
            x_Ur = (r - hi + 2 * sigma * dv) / b_val
            x_Er = (hi - r + 4 * sigma * dv) / (2 * b_val)
            x_E0 = (hi + 4 * sigma * dv) / (2 * b_val)
            pts = sorted(set([lo, x_sp] + [p for p in (x_Ur, F(0), x0, x_Er, x_E0, x_kink) if lo < p < x_sp]))
            mass = hi + (area - F(1, 2) - 2 * sigma * dv - T) / b_val
            for xa, xb in zip(pts, pts[1:]):
                def ep(xv: F):
                    ze = b_val * xv - 2 * sigma * dv
                    sh = (b_val - g) * xv - 2 * sigma * dv
                    Av = max(g * xv, ze - F(1, 2)) + lo
                    Uv = Av + 1 + min(F(0), sh)
                    Dv = -2 * Av
                    Ev = Dv - 2 * min(F(1, 2), max(F(0), sh))
                    return Av, Uv, Dv, Ev, sh
                Aa, Ua, Da, Ea, _ = ep(xa)
                Ab, Ub, Db, Eb, _ = ep(xb)
                _, _, _, _, sh_mid = ep((xa + xb) / 2)
                tpa, tpb = min(r, Ua), min(r, Ub)
                E0a, E0b = min(r, Ea), min(r, Eb)
                base_i = (
                    (int_P_affine(xa, xb, Ua, Ub) - int_P_affine(xa, xb, Aa, Ab)) / 2
                    + (int_P_affine(xa, xb, Da, Db) - int_P_affine(xa, xb, Ea, Eb)) / 4
                )
                lin_P = (
                    int_x_P_affine(xa, xb, g * tpa + lo, g * tpb + lo)
                    - int_x_P_affine(xa, xb, g * Aa + lo, g * Ab + lo)
                    - int_x_P_affine(xa, xb, g * r + lo, g * r + lo)
                    + int_x_P_affine(xa, xb, g * E0a + lo, g * E0b + lo)
                ) * kappa / (4 * lam * g)

                def poly_rest(xv: F) -> F:
                    Av, Uv, _, Ev, _ = ep(xv)
                    tpv = min(r, Uv)
                    E0v = min(r, Ev)
                    polyF = p1 * (tpv**2 - Av**2 - r**2 + E0v**2) / 2 + p2 * (tpv**3 - Av**3 - r**3 + E0v**3) / 3
                    lin_poly = (kappa * kappa * xv / (4 * lam)) * polyF
                    x_pos = (xa + xb) > 0
                    low_Q = eval_qint(Av, tpv, g0_neg if x_pos else g0_pos)
                    hi_Q = eval_qint(E0v, r, g0_pos if x_pos else g0_neg) if sh_mid > 0 else F(0)
                    chi_c = chi_pos if sh_mid > 0 else chi_neg
                    quad = kappa * kappa * xv * xv * (low_Q / 2 + hi_Q + chi_c)
                    abs_x = xv if x_pos else -xv
                    low_a = eval_absint(Av, tpv)
                    hi_a = eval_absint(E0v, r) if sh_mid > 0 else F(0)
                    eps_l = eps_neg if x_pos else eps_pos
                    eps_h = eps_pos if x_pos else eps_neg
                    mix = kappa * kappa * abs_x * (eps_l * low_a / 2 + eps_h * hi_a / 2)
                    cub = F(0)
                    if x_pos:
                        cub += c_cub * (kappa**3) * xv * (tpv**3 - Av**3) / 6
                    if sh_mid > 0 and not x_pos:
                        cub += c_cub * (kappa**3) * (-xv) * (r**3 - E0v**3) / 6
                    return lin_poly - quad - mix - cub

                poly_i = boole_exact_poly(poly_rest, xa, xb)
                mass += (base_i + lin_P + poly_i) / lam
            g_comb += weight * mass
        g_hat_k = F(3, 4) * g_comb
        gt_vals.append(g_hat_k)
        check(g_hat_k * unit >= lam * h_knots[k_t], f"blind mark knot {k_t} failed")

    # 5. Exact 24-term atanh log check (ZERO math imports!)
    def atanh_bounds(x_val: F) -> tuple[F, F]:
        z = (x_val - 1) / (x_val + 1)
        check(0 < z < 1, "log domain")
        s_lo = F(0)
        z_pow = z
        z2 = z * z
        for i_t in range(24):
            s_lo += 2 * z_pow / (2 * i_t + 1)
            z_pow *= z2
        return s_lo, s_lo + 2 * z_pow / (49 * (1 - z2))

    _, ln_inv_hi = atanh_bounds(1 / lam)
    ln2_lo, _ = atanh_bounds(F(2))
    check(8 * ln_inv_hi / ln2_lo < F(2505332346, 10**9) ** 2, "blind C_4c target failed")
    check(8 * ln_inv_hi < F(2085825997, 10**9) ** 2, "blind C_nat target failed")

    dt = time.time() - t_start
    gt_floor_12 = int(gt_vals[-1] * 10**12 // 1)
    if verbose:
        print(f"BLIND INDEPENDENT PASS ({dt:.2f}s) — Zero-Shared-Code, Zero-`math`, Zero-Float Verification!")
        print(f"  witness_sha256         = {raw_sha}")
        print(f"  boundary Delta_H       = {float(delta_H):.8f} <= {float(delta_H_max):.8f}")
        print(f"  ordinary nodes checked = {first + 1:,} (min slack = {float(min_ord_slack):.3e})")
        print(f"  S-proxy breakpoints    = {len(bpts):,} (rho_S = {float(rho_S):.8f})")
        print(f"  mark knots checked     = {pieces + 1} (floor(10^12 G_hat(T)) = {gt_floor_12})")
        print(f"  C_4c < 2.505332346 and C_nat < 2.085825997 CONFIRMED EXACTLY.")
    return {
        "witness_sha256": raw_sha,
        "gt_floor_12": gt_floor_12,
        "breakpoints": len(bpts),
        "elapsed_sec": round(dt, 2),
    }


def run_blind_controls(witness_path: str) -> None:
    print("\n=== RUNNING 6 BLIND INDEPENDENT NEGATIVE CONTROLS ===")
    tests = [
        ("Control 1: tamper witness node w_ord[20000] += 10^12", dict(tamper_idx=20000)),
        ("Control 2: unreachable lambda (+1e-7)", dict(lam_override=F(580518512, 10**9), aux_override=F(580518516, 10**9))),
        ("Control 3: violated eps_pos (1e-5)", dict(eps_pos_override=F(1, 100000))),
        ("Control 4: violated eps_neg (1e-5)", dict(eps_neg_override=F(1, 100000))),
        ("Control 5: violated c_chi (0.20)", dict(c_chi_override=F(1, 5))),
        ("Control 6: unreachable aux (+1e-7)", dict(aux_override=F(580518516, 10**9))),
    ]
    for name, kw in tests:
        try:
            blind_verify(witness_path, verbose=False, **kw)
            raise RuntimeError(f"{name} unexpectedly passed!")
        except AssertionError as exc:
            print(f"  [BLIND REJECTED OK] {name} -> {exc}")
    print("ALL 6/6 BLIND INDEPENDENT NEGATIVE CONTROLS REJECTED AS REQUIRED.")


if __name__ == "__main__":
    w_path = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith("--") else "witness_n49152.json"
    blind_verify(w_path)
    if "--controls" in sys.argv:
        run_blind_controls(w_path)
