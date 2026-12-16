#!/usr/bin/env python3
"""Exact zero-float Fraction certificate & Lean witness exporter for RowMemoryBehrend (n = 24,576)."""
from __future__ import annotations

import hashlib
import json
import sys
import time
from fractions import Fraction as Q
from math import isqrt, lcm, log, sqrt
from pathlib import Path


def ceil_frac(val: Q, den: int) -> Q:
    num = (val.numerator * den + val.denominator - 1) // val.denominator
    return Q(num, den)


def verify_exact_row_memory(
    n: int = 24576,
    j0: int = 9058,
    j1: int = 10351,
    pieces: int = 20,
    step: int = 11,
    kappa: Q = Q(67, 10000),
    lam: Q = Q(580518345, 10**9),
    aux: Q = Q(580518350, 10**9),
    b0: Q = Q(130, 100),
    b1: Q = Q(85, 100),
    alpha0: Q = Q(26764, 100000),
    alpha1: Q = Q(-15179, 100000),
    eps_m: Q = Q(19, 10000),
    c_chi: Q = Q(225, 1000),
    turns: int = 85,
    save_witness: Path | None = None,
) -> dict[str, object]:
    t0 = time.time()
    q = pieces * step
    a = Q(n, 4 * j0)
    B = Q(n, 2 * j1)
    g = B - 2 * a
    T = q * B / n
    L, R = -Q(1, 2), Q(5, 6)
    lo, hi = -Q(1, 3), Q(2, 3)
    unit = step * 10**15
    first = n // 2 + j1
    last = 4 * n // 3
    assert 4 * n % 3 == 0, "n must be divisible by 3"
    knots = [i * T / pieces for i in range(pieces + 1)]
    r = Q(j0, n)

    g0 = (b0 + b1 * (kappa - Q(1, 3))) / (4 * lam)
    g1 = (b1 * g) / (4 * lam)
    ch2_max = g0 + g1 * L
    p1 = alpha0 - alpha1 * Q(1, 3)
    p2 = alpha1 * g

    chi_neg = ceil_frac(c_chi / (4 * (B - g)), 100000)
    chi_pos = ceil_frac(3 * c_chi / (4 * (B - g)), 100000)
    mixed_coeff = ceil_frac(eps_m * (Q(13, 144) + r * r / 2), 1000000)

    def need(ok: bool, msg: str) -> None:
        if not ok:
            raise ArithmeticError(msg)

    # Geometry checks
    need(Q(2, 3) < a < Q(7, 10), "a range")
    need(-Q(17, 100) < g < -Q(4, 25), "g range")
    need(0 < T < Q(11, 1000), "T range")
    need(Q(229, 200) < B * (1 - 3 * T) < B < Q(6, 5), "b(t) range")
    need((Q(1, 2) + T) / (B * (1 - 3 * T)) < hi, "high branch inside J")
    need(Q(9, 25) < r == 1 / (2 * (B - g)) < Q(37, 100), "r identity & range")
    need(kappa < -g / (2 * B), "p >= h/2 on bx > 1/2")
    need(-g * (1 / (2 * B)) + kappa < Q(1, 12), "A_h > -5/12")
    need(0 < j0 < j1 and first + q < last, "grid ordering")

    # Sharpened curvature check: with W'(s) in [-3/1000, 108/100] and exact x_*, x_** splits:
    curv_ub = Q(250, 100)
    need(
        Q(108, 100) * Q(3, 2) * B * B + Q(3, 1000) * Q(3, 2) * B * B + Q(20, 100) <= curv_ub,
        "curv_ub",
    )
    need(
        curv_ub / (8 * n * n) <= Q(3, 20) * (aux - lam),
        f"pure quadratic chord allowance: {float(curv_ub/(8*n*n)):.3e} > {float(Q(3,20)*(aux-lam)):.3e}",
    )

    def edges(x: Q, b: Q) -> tuple[Q, Q, Q, Q]:
        z = b * x
        A = max(g * x, z - Q(1, 2)) + lo
        U = A + 1 + min(Q(0), (b - g) * x)
        D = -2 * A
        E = D - 2 * min(Q(1, 2), max(Q(0), (b - g) * x))
        need(L < A < U < R and L < E <= D < R, "edges inside I")
        return A, U, D, E

    def quad_int(u: Q) -> Q:
        return g0 * (r - u) + g1 * (r * r - u * u) / 2

    def coeffs(x: Q, b: Q, side_pos: bool):
        A, U, D, E = edges(x, b)
        E0 = min(r, E)
        points = (min(r, U), A, r, E0)
        chi_c = chi_pos if side_pos else chi_neg
        charge = quad_int(A) / 2 + quad_int(E0) + chi_c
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

    def mark_values(w: list[int], at, rate: Q) -> list[Q]:
        def average(x: Q, y: Q) -> Q:
            px, hx, _ = at(x)
            if x == y:
                return px
            return (at(y)[1] - hx) / (y - x)

        def correction(x: Q, y: Q, b: Q) -> Q:
            side_pos = x >= 0
            ps, _, Ax, E0x = coeffs(x, b, side_pos)
            qs, _, Ay, E0y = coeffs(y, b, side_pos)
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
                return (mass / g + kappa * (p1 * poly2 / 2 + p2 * poly3 / 3)) / (2 * lam)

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

    den = lcm(3, B.denominator, g.denominator)

    def locate(x: Q, d: int) -> tuple[int, int]:
        t = n * (x - L) * d
        need(t.denominator == 1, "exact locate")
        return divmod(t.numerator, d)

    rows = []
    c0 = 1 / (8 * n * den * den * aux)
    for i in range(first + 1):
        x = L + Q(i, n)
        base = tuple(locate(v, den) for v in edges(x, B))
        points, charge, _, _ = coeffs(x, B, x > 0)
        inner = tuple(locate(g * v + lo, den * den) for v in points)
        c1 = kappa * x / (8 * lam * g * n * den**4 * aux)
        t_p, u_p, v_p, y_p = points
        poly_F = p1 * (t_p**2 - u_p**2 - v_p**2 + y_p**2) / 2 + p2 * (t_p**3 - u_p**3 - v_p**3 + y_p**3) / 3
        c2 = unit * kappa * kappa / aux * (x * poly_F / (4 * lam) - charge * x * x - mixed_coeff * abs(x))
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
    for turn in range(turns + 1):
        sums, at = primitives(w)

        def primitive(i: int, t: int, d: int) -> int:
            return d * d * sums[i] + 2 * d * t * w[i] + t * t * (w[i + 1] - w[i])

        ordinary = []
        for base, inner, c0_i, c1_i, c2_i, d_i in rows:
            A_v, U_v, D_v, E_v = (primitive(i, t, den) for i, t in base)
            p_v, q1, s_v, v_v = (primitive(i, t, den * den) for i, t in inner)
            ordinary.append((c0_i * (2 * (U_v - A_v) + D_v - E_v) + c1_i * (p_v - q1 - s_v + v_v) + c2_i) // d_i)
        if turn == turns:
            bad = sum(1 for v, u in zip(ordinary, w) if v < u)
            need(bad == 0, f"fixedpoint R_B^* W >= aux*W failed at {bad} nodes")
            break
        ordinary[-1] -= ordinary[-1] % step
        vals_aux = mark_values(w, at, aux)
        h_next = [ordinary[-1]] + [step * (v * unit // (aux * step)) for v in vals_aux[1:-1]] + [unit]
        w = extend(ordinary, h_next)

    # Check exact non-grid breakpoints x_* = (r - 2/3)/B and x_** = (2/3 - r)/(2B)!
    sums, at = primitives(w)

    def eval_W(s: Q) -> Q:
        idx_q, frac = divmod(n * (s - L), 1)
        idx = int(idx_q)
        return (w[idx] + frac * (w[idx + 1] - w[idx])) / unit

    def eval_Rstar(x: Q) -> Q:
        A_v, U_v, D_v, E_v = edges(x, B)
        pts, ch, _, _ = coeffs(x, B, x > 0)
        PA, PU, PD, PE = at(A_v)[0], at(U_v)[0], at(D_v)[0], at(E_v)[0]
        base_v = (2 * (PU - PA) + PD - PE) / 4
        t_p, u_p, v_p, y_p = pts
        p_sum = at(g * t_p + lo)[0] - at(g * u_p + lo)[0] - at(g * v_p + lo)[0] + at(g * y_p + lo)[0]
        poly_F = p1 * (t_p**2 - u_p**2 - v_p**2 + y_p**2) / 2 + p2 * (t_p**3 - u_p**3 - v_p**3 + y_p**3) / 3
        J_v = (p_sum / g + kappa * poly_F) / (2 * lam)
        return base_v + kappa * x * J_v / 2 - kappa * kappa * (ch * x * x + mixed_coeff * abs(x))

    x_star = (r - hi) / B
    x_dstar = (hi - r) / (2 * B)
    for name, xp in [("x_*", x_star), ("x_**", x_dstar)]:
        rs = eval_Rstar(xp)
        wx = eval_W(xp)
        margin = curv_ub / (8 * n * n)
        need(rs >= lam * wx + margin, f"breakpoint {name} failed: {float(rs - lam * wx):.12e} < {float(margin):.12e}")

    # Check W bounds & slope bounds [-3/1000, 108/100]
    need(min(w) * 20 >= 3 * unit and max(w) <= unit, "3/20 <= W <= 1")
    min_sl = min(v - u for u, v in zip(w, w[1:])) * n
    max_sl = max(v - u for u, v in zip(w, w[1:])) * n
    need(min_sl >= -Q(3, 1000) * unit, f"min_slope {float(min_sl/unit)} < -0.003")
    need(max_sl <= Q(108, 100) * unit, f"max_slope {float(max_sl/unit)} > 1.08")
    need(5 * min(w[n // 2 + n // 4 :]) >= 4 * unit, "W|_{[1/4,5/6]} >= 4/5")

    # Exact continuum check #1: affine slope upper bound W'(s) <= b0 + b1*s on [A_lo, A_hi]
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = int((A_lo - L) * n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    for k in range(i_lo, i_hi):
        need((w[k + 1] - w[k]) * n <= (b0 + b1 * (L + Q(k, n))) * unit, f"affine slope failed at cell {k}")

    # Exact continuum check #2: linear S-proxy across all breakpoints
    def eval_S(s: Q) -> Q:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam)

    y_lo = g * A_hi + lo
    y_hi = g * A_lo + lo
    k_start = int(-(-(y_lo - L) * n // 1))
    k_end = int((y_hi - L) * n)
    break_pts = [A_lo, A_hi] + [(L + Q(k, n) - lo) / g for k in range(k_start, k_end + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in break_pts) + quad_sag
    eps_needed = (res_S_exact + abs(alpha1) * kappa / 2 + ch2_max * kappa / 2 + eps_m * kappa / 2) / (2 * lam)
    need(eps_needed <= eps_m, f"eps_needed {float(eps_needed):.6f} > {float(eps_m):.6f}")

    # Exact continuum check #3 & #4
    need(max(w[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")
    x_chi_hi = r + kappa / (B - g)
    x_chi_lo = r - kappa / (B - g)
    Ac_lo = g * x_chi_hi + lo - kappa
    Ac_hi = g * x_chi_lo + lo + kappa
    ic_lo = int((Ac_lo - L) * n)
    ic_hi = int(-(-(Ac_hi - L) * n // 1))
    w_chi_max = max(w[ic_lo : ic_hi + 1]) / unit
    S_chi_max = alpha0 + alpha1 * Ac_lo + res_S_exact
    need((w_chi_max + kappa * x_chi_hi * S_chi_max) / (2 * lam) <= c_chi, "chi bound failed")

    # Mark inequalities
    h_knots = w[first : first + q + 1 : step]
    need(16 * pieces * max(v - u for u, v in zip(h_knots, h_knots[1:])) <= T * unit, "H' <= 1/16")
    vals = mark_values(w, at, lam)
    ratios = [y * unit / v for y, v in zip(vals, h_knots)]
    min_ratio = min(ratios)
    need(min_ratio >= lam, f"marks failed: min_ratio={float(min_ratio):.12f} < lam={float(lam):.12f}")

    # Concavity of mark function
    r_max = 1 / (2 * (B * (1 - 3 * T) - g))
    need(r_max < Q(2, 5), "r_b < 2/5")
    need(hi - B / 3 > Q(1, 4), "2/3 - b/3 > 1/4")
    need(-Q(4, 5) / 18 + Q(17, 100) * Q(2, 5) ** 3 < -Q(1, 32), "Psi'' < -1/32")
    need(Q(3, 4) * 9 * B * B * (Q(1, 32) - Q(1, 200)) / lam > 6 * lam * B / 16, "concavity < 0")

    def logarithm(x: Q) -> tuple[Q, Q]:
        z = (x - 1) / (x + 1)
        lower = sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(24))
        return lower, lower + 2 * z**49 / (49 * (1 - z * z))

    ln_inv_lo, ln_inv_hi = logarithm(1 / lam)
    ln2_lo, ln2_hi = logarithm(Q(2))
    c4c_sq_ub = 8 * ln_inv_hi / ln2_lo
    cnat_sq_ub = 8 * ln_inv_hi
    c4c_ub = sqrt(float(c4c_sq_ub))
    cnat_ub = sqrt(float(cnat_sq_ub))

    print(f"EXACT ZERO-FLOAT PASS ({time.time()-t0:.2f}s)!")
    print(f"  n={n}, last={last} (=2^{last.bit_length()-1}), first={first}, den={den}")
    print(f"  lam={lam} ({float(lam):.10f}), aux={aux} ({float(aux):.10f})")
    print(f"  G_T={float(vals[-1]):.12f}, min_ratio={float(min_ratio):.12f}")
    print(f"  C_4c <= {c4c_ub:.10f}, C_nat <= {cnat_ub:.10f}")
    print(f"  min_sl={float(min_sl/unit):.6f}, max_sl={float(max_sl/unit):.6f}")
    print(f"  eps_needed={float(eps_needed):.6f} <= {float(eps_m):.6f}, res_S={float(res_S_exact):.8f}")
    print(f"  chi_neg={chi_neg}, chi_pos={chi_pos}, mixed_coeff={mixed_coeff}")
    print(f"  breakpoints_checked={len(break_pts)}, w_min={min(w)/unit:.6f}, w_max={max(w)/unit:.6f}")

    if save_witness is not None:
        # Compact witness: rescale down to ~10^9 integers? Check rounding!
        payload = {
            "n": n, "j0": j0, "j1": j1, "pieces": pieces, "step": step,
            "kappa": [kappa.numerator, kappa.denominator],
            "lam": [lam.numerator, lam.denominator],
            "aux": [aux.numerator, aux.denominator],
            "b0": [b0.numerator, b0.denominator],
            "b1": [b1.numerator, b1.denominator],
            "alpha0": [alpha0.numerator, alpha0.denominator],
            "alpha1": [alpha1.numerator, alpha1.denominator],
            "eps_m": [eps_m.numerator, eps_m.denominator],
            "c_chi": [c_chi.numerator, c_chi.denominator],
            "chi_neg": [chi_neg.numerator, chi_neg.denominator],
            "chi_pos": [chi_pos.numerator, chi_pos.denominator],
            "mixed_coeff": [mixed_coeff.numerator, mixed_coeff.denominator],
            "unit": unit,
            "w": w,
        }
        save_witness.parent.mkdir(parents=True, exist_ok=True)
        txt = json.dumps(payload, separators=(",", ":"))
        save_witness.write_text(txt + "\n", encoding="utf-8", newline="\n")
        h = hashlib.sha256(save_witness.read_bytes()).hexdigest()
        print(f"  Saved witness ({len(txt):,} B), sha256={h}")

    return {
        "lam": str(lam),
        "lam_float": float(lam),
        "c4c_ub": c4c_ub,
        "cnat_ub": cnat_ub,
        "min_ratio": float(min_ratio),
        "c4c_sq_lt_2505332611_sq": c4c_sq_ub < Q(2505332611, 10**9) ** 2,
        "cnat_sq_lt_2085826218_sq": cnat_sq_ub < Q(2085826218, 10**9) ** 2,
        "n": n,
        "first": first,
        "last": last,
        "pieces": pieces,
        "step": step,
        "breakpoints_checked": len(break_pts),
    }


def audit_embedded_witness(witness_path: Path, perturb_idx: int | None = None, perturb_delta: int = 0, lam_override: Q | None = None) -> dict[str, object]:
    """Independently re-audit a frozen JSON witness file using zero-float Fraction arithmetic."""
    raw = json.loads(witness_path.read_text(encoding="utf-8"))
    n = int(raw["n"])
    j0 = int(raw["j0"])
    j1 = int(raw["j1"])
    pieces = int(raw["pieces"])
    step = int(raw["step"])
    q = pieces * step
    kappa = Q(*raw["kappa"])
    lam = lam_override if lam_override is not None else Q(*raw["lam"])
    aux = Q(*raw["aux"])
    b0 = Q(*raw["b0"])
    b1 = Q(*raw["b1"])
    alpha0 = Q(*raw["alpha0"])
    alpha1 = Q(*raw["alpha1"])
    eps_m = Q(*raw["eps_m"])
    c_chi = Q(*raw["c_chi"])
    chi_neg = Q(*raw["chi_neg"])
    chi_pos = Q(*raw["chi_pos"])
    mixed_coeff = Q(*raw["mixed_coeff"])
    unit = int(raw["unit"])
    w = list(raw["w"])
    if perturb_idx is not None:
        w[perturb_idx] += perturb_delta

    def need(ok: bool, msg: str) -> None:
        if not ok:
            raise ArithmeticError(msg)

    a = Q(n, 4 * j0)
    B = Q(n, 2 * j1)
    g = B - 2 * a
    T = q * B / n
    L, R = -Q(1, 2), Q(5, 6)
    lo, hi = -Q(1, 3), Q(2, 3)
    first = n // 2 + j1
    last = 4 * n // 3
    r = Q(j0, n)
    knots = [i * T / pieces for i in range(pieces + 1)]
    g0 = (b0 + b1 * (kappa - Q(1, 3))) / (4 * lam)
    g1 = (b1 * g) / (4 * lam)
    p1 = alpha0 - alpha1 * Q(1, 3)
    p2 = alpha1 * g
    curv_ub = Q(250, 100)

    sums, sums2, sums3 = [0], [0], [0]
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

    def edges(x: Q, b: Q) -> tuple[Q, Q, Q, Q]:
        A = max(g * x, b * x - Q(1, 2)) + lo
        U = A + 1 + min(Q(0), (b - g) * x)
        D = -2 * A
        E = D - 2 * min(Q(1, 2), max(Q(0), (b - g) * x))
        return A, U, D, E

    def quad_int(u: Q) -> Q:
        return g0 * (r - u) + g1 * (r * r - u * u) / 2

    def eval_W(s: Q) -> Q:
        idx_q, frac = divmod(n * (s - L), 1)
        idx = int(idx_q)
        return (w[idx] + frac * (w[idx + 1] - w[idx])) / unit

    def eval_Rstar(x: Q) -> Q:
        A_v, U_v, D_v, E_v = edges(x, B)
        E0 = min(r, E_v)
        t_p, u_p, v_p, y_p = (min(r, U_v), A_v, r, E0)
        ch = quad_int(A_v) / 2 + quad_int(E0) + (chi_pos if x > 0 else chi_neg)
        PA, PU, PD, PE = at(A_v)[0], at(U_v)[0], at(D_v)[0], at(E_v)[0]
        base_v = (2 * (PU - PA) + PD - PE) / 4
        p_sum = at(g * t_p + lo)[0] - at(g * u_p + lo)[0] - at(g * v_p + lo)[0] + at(g * y_p + lo)[0]
        poly_F = p1 * (t_p**2 - u_p**2 - v_p**2 + y_p**2) / 2 + p2 * (t_p**3 - u_p**3 - v_p**3 + y_p**3) / 3
        J_v = (p_sum / g + kappa * poly_F) / (2 * lam)
        return base_v + kappa * x * J_v / 2 - kappa * kappa * (ch * x * x + mixed_coeff * abs(x))

    # Check table bounds, slopes, plateau, and all ordinary nodes!
    need(min(w) * 20 >= 3 * unit and max(w) <= unit, "3/20 <= W <= 1")
    need(min(v - u for u, v in zip(w, w[1:])) * n >= -Q(3, 1000) * unit, "min slope")
    need(max(v - u for u, v in zip(w, w[1:])) * n <= Q(108, 100) * unit, "max slope")
    need(all(v == unit for v in w[first + q :]), "plateau W=1")
    min_ord_margin = None
    for i in range(first + 1):
        x = L + Q(i, n)
        rs = eval_Rstar(x)
        wx = Q(w[i], unit)
        m = rs - aux * wx
        if min_ord_margin is None or m < min_ord_margin:
            min_ord_margin = m
        need(rs >= aux * wx, f"ordinary node {i} failed: R*={float(rs):.12f} < aux*W={float(aux*wx):.12f}")

    # Check both non-grid breakpoints x_*, x_**
    for name, xp in [("x_*", (r - hi) / B), ("x_**", (hi - r) / (2 * B))]:
        rs = eval_Rstar(xp)
        wx = eval_W(xp)
        need(rs >= lam * wx + curv_ub / (8 * n * n), f"breakpoint {name} failed")

    # Check all 21 mark knots
    def average(x: Q, y: Q) -> Q:
        px, hx, _ = at(x)
        return px if x == y else (at(y)[1] - hx) / (y - x)

    def correction(x: Q, y: Q, b: Q) -> Q:
        side_pos = x >= 0
        Ax, Ux, _, Ex = edges(x, b)
        Ay, Uy, _, Ey = edges(y, b)
        E0x, E0y = min(r, Ex), min(r, Ey)
        ps = (min(r, Ux), Ax, r, E0x)
        qs = (min(r, Uy), Ay, r, E0y)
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
            return (mass / g + kappa * (p1 * poly2 / 2 + p2 * poly3 / 3)) / (2 * lam)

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
    h_knots = w[first : first + q + 1 : step]
    need(16 * pieces * max(v - u for u, v in zip(h_knots, h_knots[1:])) <= T * unit, "H' <= 1/16")
    min_mark_ratio = None
    for idx_k, t in enumerate(knots):
        b = B * (1 - 3 * t)
        cut = (hi - r) / b
        xs = (lo, -cut, Q(0), cut / 2, 1 / (2 * (b - g)), 1 / (2 * b))
        mass = hi + (area - Q(1, 2) - T) / b
        for x, y in zip(xs, xs[1:]):
            A_, U_, D_, E_ = map(average, edges(x, b), edges(y, b))
            mass += ((y - x) * (2 * (U_ - A_) + D_ - E_) / 4 + correction(x, y, b)) / lam
        gval = 3 * mass / 4
        ratio = gval * unit / h_knots[idx_k]
        if min_mark_ratio is None or ratio < min_mark_ratio:
            min_mark_ratio = ratio
        need(gval * unit >= lam * h_knots[idx_k], f"mark knot {idx_k} failed")

    return {
        "witness_sha256": hashlib.sha256(witness_path.read_bytes()).hexdigest(),
        "ordinary_nodes_checked": first + 1,
        "breakpoints_checked": 2,
        "mark_knots_checked": len(knots),
        "min_ord_margin_over_aux": float(min_ord_margin),
        "min_mark_ratio": float(min_mark_ratio),
        "lam": str(lam),
        "aux": str(aux),
        "status": "PASS",
    }


def run_negative_controls(witness_path: Path) -> list[dict[str, object]]:
    """Run 3 adversarial negative controls and confirm 3/3 are cleanly rejected."""
    results: list[dict[str, object]] = []
    # Control 1: Claim impossible eigenvalue lambda = 0.580600000 on embedded witness
    try:
        audit_embedded_witness(witness_path, lam_override=Q(580600000, 10**9))
        raise RuntimeError("Control 1 unexpectedly passed!")
    except ArithmeticError as exc:
        results.append({"control": "impossible_eigenvalue_0.5806", "rejected": True, "reason": str(exc)})

    # Control 2: Perturb a single witness knot w[first] upward by +1%
    try:
        raw = json.loads(witness_path.read_text(encoding="utf-8"))
        first_idx = int(raw["n"]) // 2 + int(raw["j1"])
        audit_embedded_witness(witness_path, perturb_idx=first_idx, perturb_delta=int(raw["unit"]) // 100)
        raise RuntimeError("Control 2 unexpectedly passed!")
    except ArithmeticError as exc:
        results.append({"control": "single_node_perturbation_+1pct", "rejected": True, "reason": str(exc)})

    # Control 3: Violate geometric memory margin kappa = 1/10
    try:
        verify_exact_row_memory(kappa=Q(1, 10), turns=1)
        raise RuntimeError("Control 3 unexpectedly passed!")
    except ArithmeticError as exc:
        results.append({"control": "invalid_kappa_1_over_10", "rejected": True, "reason": str(exc)})

    return results


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    witness_e11 = root / "witness_24576_e11.json"
    if "--controls" in sys.argv:
        t0 = time.time()
        audit = audit_embedded_witness(witness_e11)
        controls = run_negative_controls(witness_e11)
        receipt = {
            "script": "verify_row_memory_exact.py",
            "mode": "independent_zero_float_audit_plus_negative_controls",
            "elapsed_sec": round(time.time() - t0, 2),
            "embedded_witness_audit": audit,
            "negative_controls": controls,
            "controls_passed": f"{sum(1 for c in controls if c['rejected'])}/{len(controls)}",
        }
        out = root / "oracle_receipt.json"
        out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(json.dumps(receipt, indent=2))
    else:
        verify_exact_row_memory(save_witness=root / "witness_24576.json")
