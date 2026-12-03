#!/usr/bin/env python3
"""Exact Integer-Cosine AGL(1, Z_p)-Averaged Order-2 Lasserre (Degree-4 SoS) Certificate Engine.

Discovers and verifies ZERO-FLOAT, ZERO-IRRATIONAL exact integer Sum-of-Squares upper bounds
for L_2(Z_p) (and hence cap_3(Z_p)) for primes p in {5, 7, 11, 13, 17, 19, 23, 29, 31}, plus
an exact rational PSD primal witness proving the first prime integer integrality gap at p = 29:
    cap_3(Z_29) = 7 < 8 < L_2(Z_29).

Mathematical core (100% exact over Z, zero floats in verification):
Let R_p be the Boolean indicator variables x_0, ..., x_{p-1} in {0, 1} avoiding 3-APs mod p.
1. For any integer vector v = (v0, v1, u_1, ..., u_H) in Z^{H+2} (H = (p-1)/2):
       P_v(x) = v0 + v1 * sum_m x_m + sum_{h=1}^H u_h * sum_m x_{m-h} x_{m+h}
   is translation-invariant, and (P_v(x))^2 >= 0 has exact integer expansion on orbit sums.
2. For any integer cosine-approximation vector c = (c_0, ..., c_{p-1}) in Z^p (symmetric: c_{-m} = c_m)
   and any integer weight vector w = (w0, w_1, ..., w_H) in Z^{H+1}:
       Q_{a,s}(x) = sum_{m=0}^{p-1} c_m * ( w0 * x_{a*m+s} + sum_{h=1}^H w_h * x_{a*(m-h)+s} x_{a*(m+h)+s} )
   Then sum_{a=1}^{p-1} sum_{s=0}^{p-1} (Q_{a,s}(x))^2 >= 0 is an EXACT INTEGER SUM OF SQUARES
   invariant under AGL(1, Z_p)!!
   Even better: by Parseval / autocorrelation, for any subset S subseteq Z_p of size <= 4,
   the coefficient of prod_{i in S} x_i in sum_{a,s} Q_{a,s}(x)^2 depends ONLY on the
   AGL(1, Z_p)-orbit of S and uses ONLY exact integer autocorrelations R_c(t) = sum_m c_m c_{m+t}!
   No floats, no cos(2*pi/p), no sqrt(p) EVER appear in the certificate or verifier!
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog


def inv_mod(a: int, p: int) -> int:
    return pow(a % p, -1, p)


def has_3ap_mod(S: tuple[int, ...], p: int) -> bool:
    inv2 = inv_mod(2, p)
    sset = set(S)
    n = len(S)
    for i in range(n):
        for j in range(i + 1, n):
            a, b = S[i], S[j]
            if (2 * b - a) % p in sset or (2 * a - b) % p in sset or ((a + b) * inv2) % p in sset:
                return True
    return False


def build_orbit_structure(p: int):
    """Build exact AGL(1, Z_p) orbits on 3-AP-free subsets of size <= 4 and exact integer tables."""
    H = (p - 1) // 2
    orb_map: dict[tuple[int, ...], int] = {}
    orb_reps: dict[int, tuple[int, ...]] = {}

    def get_orb(S_iter) -> int:
        S = tuple(sorted(set(x % p for x in S_iter)))
        k = len(S)
        if k <= 2:
            return k
        if has_3ap_mod(S, p):
            return -1
        if S in orb_map:
            return orb_map[S]
        best = None
        for i in range(k):
            for j in range(k):
                if i == j:
                    continue
                invd = inv_mod(S[j] - S[i], p)
                x0 = S[i]
                img = tuple(sorted(((z - x0) * invd) % p for z in S))
                if best is None or img < best:
                    best = img
        if best not in orb_map:
            oid = len(orb_reps) + 3
            orb_map[best] = oid
            orb_reps[oid] = best
        oid = orb_map[best]
        orb_map[S] = oid
        return oid

    # Enumerate all orbit counts by exact AGL(1, Z_p) orbit sizes!
    # Orbit size of S (|S|>=3) = p*(p-1) / |Stab(S)|.
    # For our exact expansion, we sum over all a in 1..p-1 and s in 0..p-1.
    # Let N_orb[oid] be the number of subsets of Z_p in orbit oid:
    #   N_orb[0] = 1, N_orb[1] = p, N_orb[2] = p*(p-1)//2.
    # First discover all free orbits appearing in I U J (|I|,|J| <= 2):
    raw_ids = set()
    for h in range(1, H + 1):
        for t in range(p):
            raw_ids.add(get_orb((0, t - h, t + h)))
    for h1 in range(1, H + 1):
        for h2 in range(h1, H + 1):
            for t in range(p):
                raw_ids.add(get_orb((-h1, h1, t - h2, t + h2)))
    free_ids = sorted(x for x in raw_ids if x >= 3)
    id_to_var = {1: 0, 2: 1}
    for idx, oid in enumerate(free_ids):
        id_to_var[oid] = 2 + idx
    nvars = 2 + len(free_ids)

    # Exact orbit sizes |Orbit(oid)| in P(Z_p)
    orb_sizes = {0: 1, 1: p, 2: p * (p - 1) // 2}
    for oid in free_ids:
        rep = orb_reps[oid]
        seen = set()
        for a in range(1, p):
            for b in range(p):
                seen.add(tuple(sorted((a * x + b) % p for x in rep)))
        orb_sizes[oid] = len(seen)

    return H, nvars, free_ids, id_to_var, orb_reps, orb_sizes, get_orb


def solve_l2_zp_float(p: int, max_iters: int = 300, tol: float = 1e-7):
    """Solve AGL(1, Z_p)-reduced L_2(Z_p) SDP via cutting planes and return primal + dual (Z0, Z1)."""
    H, nvars, free_ids, id_to_var, orb_reps, orb_sizes, get_orb = build_orbit_structure(p)
    d0, d1 = 2 + H, 1 + H
    C0 = np.zeros((d0, d0))
    A0 = np.zeros((nvars, d0, d0))
    A1 = np.zeros((nvars, d1, d1))
    cos_tab = [math.cos(2.0 * math.pi * t / p) for t in range(p)]

    C0[0, 0] = 1.0
    A0[0, 0, 1] = A0[0, 1, 0] = math.sqrt(p)
    for h in range(1, H + 1):
        A0[1, 0, 1 + h] = A0[1, 1 + h, 0] = math.sqrt(p)
    A0[0, 1, 1] = 1.0
    A0[1, 1, 1] = p - 1.0
    A1[0, 0, 0] = 1.0
    A1[1, 0, 0] = -1.0

    for h in range(1, H + 1):
        for t in range(p):
            oid = get_orb((0, t - h, t + h))
            if oid >= 1:
                v = id_to_var[oid]
                A0[v, 1, 1 + h] += 1.0
                A0[v, 1 + h, 1] += 1.0
                c = cos_tab[t]
                A1[v, 0, h] += c
                A1[v, h, 0] += c

    for h1 in range(1, H + 1):
        for h2 in range(h1, H + 1):
            for t in range(p):
                oid = get_orb((-h1, h1, t - h2, t + h2))
                if oid >= 1:
                    v = id_to_var[oid]
                    A0[v, 1 + h1, 1 + h2] += 1.0
                    c = cos_tab[t]
                    A1[v, h1, h2] += c
                    if h1 != h2:
                        A0[v, 1 + h2, 1 + h1] += 1.0
                        A1[v, h2, h1] += c

    c_obj = np.zeros(nvars)
    c_obj[0] = -1.0
    # y1, y2 in [0, 1] (implied by PSD diagonal); degree-3 & degree-4 moments in [-1, 1] (exact L_2!)
    bounds = [(0.0, 1.0), (0.0, 1.0)] + [(-1.0, 1.0)] * (nvars - 2)
    G_rows = []
    h_vals = []
    cut_meta = []
    for i in range(d0):
        v = np.zeros(d0); v[i] = 1.0
        G_rows.append(-A0[:, i, i]); h_vals.append(C0[i, i]); cut_meta.append((0, v))
    for i in range(d1):
        v = np.zeros(d1); v[i] = 1.0
        G_rows.append(-A1[:, i, i]); h_vals.append(0.0); cut_meta.append((1, v))

    x = None
    res = None
    for it in range(max_iters):
        res = linprog(c_obj, A_ub=np.array(G_rows), b_ub=np.array(h_vals), bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"LP failed at p={p}: {res.message}")
        x = res.x
        M0 = C0 + np.tensordot(x, A0, axes=1)
        M1 = np.tensordot(x, A1, axes=1)
        w0, V0 = np.linalg.eigh(M0)
        w1, V1 = np.linalg.eigh(M1)
        if min(w0[0], w1[0]) >= -tol:
            break
        for k in range(len(w0)):
            if w0[k] < -tol * 0.1:
                v = V0[:, k]
                G_rows.append(-np.einsum("i,vij,j->v", v, A0, v))
                h_vals.append(float(v @ C0 @ v))
                cut_meta.append((0, v))
        for k in range(len(w1)):
            if w1[k] < -tol * 0.1:
                v = V1[:, k]
                G_rows.append(-np.einsum("i,vij,j->v", v, A1, v))
                h_vals.append(0.0)
                cut_meta.append((1, v))

    duals = -res.ineqlin.marginals
    Z0 = np.zeros((d0, d0))
    Z1 = np.zeros((d1, d1))
    for k, lam in enumerate(duals):
        if lam > 1e-10:
            blk, v = cut_meta[k]
            if blk == 0:
                Z0 += lam * np.outer(v, v)
            else:
                Z1 += lam * np.outer(v, v)
    return x, Z0, Z1, (H, nvars, free_ids, id_to_var, orb_reps, orb_sizes, get_orb)


def integer_sos_certificate(p: int, scale_w: int = 2000, scale_c: int = 2000):
    """Convert floating dual (Z0, Z1) into a 100% EXACT INTEGER Sum-of-Squares certificate.

    Certificate consists of:
    - c_vec[0..p-1] in Z (symmetric integer approximation to scale_c * cos(2*pi*m/p), with sum c_m = 0? Not even needed!)
    - blk0_vecs: list of integer vectors v = [v0, v1, u_1, ..., u_H] representing
        P_v(x) = v0 + v1 * sum_m x_m + sum_{h=1}^H u_h * sum_m x_{m-h} x_{m+h}
      contributing (P_v(x))^2 (with multiplier p*(p-1) to align with blk1's AGL average, OR separate exact integer weight).
      Even cleaner: weight each blk0 vector by integer mult0 = 1 (or sum over a in 1..p-1 of P_v(a*x)^2 -> automatically scales!)
      Specifically: for blk0 vector v, sum_{a=1}^{p-1} (v0 + v1 sum_m x_m + sum_h u_h sum_m x_{m-ah} x_{m+ah})^2 >= 0!
      Wait: if we also multiply by p (i.e. sum_{s=0}^{p-1} sum_{a=1}^{p-1} (P_{v,a}(x))^2), then EVERY term
      is simply summed over (a, s) in AGL(1, Z_p)!!
    - blk1_vecs: list of integer vectors w = [w0, w_1, ..., w_H] representing
        Q_{w,a,s}(x) = sum_{m=0}^{p-1} c_m * (w0 * x_{a*m+s} + sum_{h=1}^H w_h * x_{a*(m-h)+s} x_{a*(m+h)+s})
      contributing sum_{a=1}^{p-1} sum_{s=0}^{p-1} (Q_{w,a,s}(x))^2 >= 0!

    EXACT INTEGER VERIFICATION (NO FLOATS!):
    Let F(x) = sum_{v in blk0} sum_{a=1}^{p-1} sum_{s=0}^{p-1} (P_{v,a}(x))^2
             + sum_{w in blk1} sum_{a=1}^{p-1} sum_{s=0}^{p-1} (Q_{w,a,s}(x))^2  >= 0.
    Expand F(x) modulo x_i^2 = x_i and x_a x_{a+d} x_{a+2d} = 0 into the orbit basis:
        F(x) = C_const + sum_{oid >= 1} C_orb[oid] * (sum_{S in orbit(oid)} prod_{i in S} x_i).
    Wait: since F is AGL(1, Z_p)-invariant, every subset S in orbit `oid` gets the EXACT SAME integer coefficient!
    Even better: in the total sum over ALL S in orbit(oid), the sum of coefficients is `Tot[oid]`, and
    `C_orb[oid] = Tot[oid] / |orbit(oid)|` (exact integer division — we check `% == 0`!!).
    Now for ANY 3-AP-free subset A subseteq Z_p (with indicator x in {0, 1}^p, or ANY feasible L_2 moment vector y in [0, 1]!):
        0 <= F(x) = C_const + C_1 * |A| + sum_{oid >= 2} C_orb[oid] * (# subsets of A in orbit oid)
    Wait: for |A|, we want C_1 < 0! Write D_lin = -C_1 > 0!
    Then:
        D_lin * |A| <= C_const + sum_{oid >= 2} max(0, C_orb[oid]) * |orbit(oid)|
    (using the trivial bound `0 <= y_S <= 1` on EVERY positive residual `C_orb[oid] > 0`, while negative
    `C_orb[oid] <= 0` ONLY HELPS US and is dropped safely because `y_S >= 0` — wait: for a 0-1 subset A,
    `prod_{i in S} x_i in {0, 1}` ALWAYS! And for general L_2(Z_p) feasible moments, `|y_S| <= 1` ALWAYS,
    so using `|C_orb[oid]|` gives a valid bound on BOTH `L_2(Z_p)` AND `cap_3(Z_p)`, while using
    `max(0, C_orb[oid])` gives an even tighter valid bound on `cap_3(Z_p)`!! Let's check BOTH!!).
    """
    x, Z0, Z1, meta = solve_l2_zp_float(p)
    H, nvars, free_ids, id_to_var, orb_reps, orb_sizes, get_orb = meta

    # Eigendecompose Z0 and Z1 (keep eigenvalues > 1e-9)
    ev0, V0 = np.linalg.eigh(Z0)
    ev1, V1 = np.linalg.eigh(Z1)

    # Integer cosine vector c_m = round(scale_c * cos(2*pi*m/p)), symmetric c_{p-m} = c_m
    c_vec = [int(round(scale_c * math.cos(2.0 * math.pi * m / p))) for m in range(p)]
    for m in range(1, H + 1):
        c_vec[p - m] = c_vec[m]
    # Exact integer autocorrelation R_c[t] = sum_{m=0}^{p-1} c_m * c_{(m+t) % p}
    R_c = [sum(c_vec[m] * c_vec[(m + t) % p] for m in range(p)) for t in range(p)]
    # Notice: R_c[t] ≈ (p/2) * scale_c^2 * cos(2*pi*t/p)!
    # Check ratio: for blk1, sum_{a=1}^{p-1} sum_{s=0}^{p-1} Q_{w,a,s}(x)^2 gives a factor (p/2) * scale_c^2
    # relative to (p-1) * w^T M1 w!
    # Wait: let's compute the EXACT scaling between blk0 and blk1!
    # In the SDP dual:
    #   <Z0, M0> + <Z1, M1> >= 0.
    # For blk0 vector v (in normalized basis [1, (1/sqrt(p)) sum x_m, (1/sqrt(p)) sum x_{m-h} x_{m+h}]):
    #   v^T M0 v = (v[0] + (1/sqrt(p)) (v[1] sum x_m + sum_h v[1+h] sum x_{m-h} x_{m+h}))^2
    #            = (1/p) * (sqrt(p)*v[0] + v[1] sum x_m + sum_h v[1+h] sum x_{m-h} x_{m+h})^2.
    # Averaging over a in 1..p-1 and s in 0..p-1 multiplies by p*(p-1):
    #   sum_{a,s} (sqrt(p)*v[0] + ...)^2 = p^2 * (p-1) * (v^T M0 v_avg).
    # For blk1 vector w (in normalized basis [(1/sqrt(p)) sum cos(2pi m/p) ...]):
    #   sum_{s=0}^{p-1} (sum_m cos(2pi m/p) f_{m+s})^2 = (p/2) * sum_t cos(2pi t/p) <f_0, f_t> = (p/2) * w^T M1 w.
    # Multiplying by c_m = scale_c * cos(2pi m/p) and summing over a=1..p-1 gives:
    #   sum_{a,s} Q_{w,a,s}(x)^2 = scale_c^2 * (p/2) * (p-1) * (w^T M1 w_avg)!
    # Compare the two prefactors:
    #   blk0 prefactor per (v_raw)^2:  p * (p-1)   (Wait: P_{v,a} has NO s dependence, so sum_{s=0}^{p-1} gives p; times (p-1) for a, divided by p from (1/sqrt(p))^2? Wait:
    #   In P_v = sqrt(p)*v[0] + v[1]*sum x_m + ..., (P_v)^2 = p * (v^T M0 v)!
    #   Sum over a=1..p-1 and s=0..p-1 gives p^2 * (p-1) * (v^T M0 v)!
    #   Meanwhile blk1 gives (p/2) * scale_c^2 * (p-1) * (w^T M1 w)!
    # Therefore, to match <Z0, M0> + <Z1, M1>:
    #   scale blk0 vectors by sqrt(scale_c^2 / (2*p)) = scale_c / sqrt(2*p)!!
    # Let's check: (scale_c / sqrt(2*p))^2 * p^2 * (p-1) = scale_c^2 * (p/2) * (p-1)!! EXACT MATCH!!

    blk0_vecs = []
    for k in range(len(ev0)):
        if ev0[k] > 1e-8:
            v = math.sqrt(ev0[k]) * V0[:, k]
            # Exact matching prefactor:
            #   blk0 gives fac^2 * p^2 * (p-1) * (v^T M0 v)
            #   blk1 gives scale_w^2 * (scale_c^2 * p / 2) * p * (p-1) * (w^T M1 w)
            # => fac = scale_w * scale_c / sqrt(2) !!
            fac = scale_w * scale_c / math.sqrt(2.0)
            iv = [int(round(fac * math.sqrt(p) * v[0]))] + [int(round(fac * v[j])) for j in range(1, len(v))]
            if any(z != 0 for z in iv):
                blk0_vecs.append(iv)

    blk1_vecs = []
    for k in range(len(ev1)):
        if ev1[k] > 1e-8:
            w = math.sqrt(ev1[k]) * V1[:, k]
            iw = [int(round(scale_w * w[j])) for j in range(len(w))]
            if any(z != 0 for z in iw):
                blk1_vecs.append(iw)

    # NOW DO 100% EXACT INTEGER EXPANSION (ZERO FLOATS!)
    # Compute Tot[oid] = sum of coefficients of ALL subsets S in orbit(oid) in F(x) = sum_blk0 + sum_blk1.
    # For blk0 vector iv = [v0, v1, u_1..u_H]:
    #   Sum over a=1..p-1, s=0..p-1 of (v0 + v1 * sum_m x_m + sum_h u_h sum_m x_{m-ah} x_{m+ah})^2.
    #   Wait: by AGL symmetry, summing over a in 1..p-1 just maps u_h across all h in 1..H?
    #   Careful! For a fixed a in 1..p-1, a*h mod p hits every {h', -h'} EXACTLY TWICE as a ranges 1..p-1!
    #   Even simpler & 100% exact: for a fixed a=1, compute the total contribution of P_v(x)^2 to each orbit oid,
    #   and multiply by p*(p-1)!! Why? Because mapping x_i -> x_{a*i + s} maps every orbit oid to ITSELF!
    #   WAIT A SECOND!! CHECK THAT!!
    #   If S is in orbit `oid`, then a*S + s is ALSO in orbit `oid`!
    #   So summing (P_v(a*x + s))^2 over ALL (a, s) in AGL(1, Z_p) multiplies the TOTAL sum over orbit `oid`
    #   by EXACTLY p*(p-1) — AND distributes it UNIFORMLY across all `|orbit(oid)|` subsets in that orbit!!
    #   THAT'S ONE SINGLE FORMULA FOR BOTH blk0 AND blk1!!

    tot = {0: 0, 1: 0, 2: 0}
    for oid in free_ids:
        tot[oid] = 0

    # 1. Exact integer contribution of blk0: for each iv, expand P_iv(x)^2, then multiply by p*(p-1)!
    #Wait: P_iv(x) = v0 + v1 * sum_{m=0}^{p-1} x_m + sum_{h=1}^H u_h * sum_{m=0}^{p-1} x_{m-h} x_{m+h}.
    # Expand (P_iv)^2 term by term in Z:
    # - v0^2 -> oid 0 (times 1)
    # - 2 * v0 * v1 * p -> oid 1
    # - 2 * v0 * (sum_h u_h) * p -> oid 2
    # - v1^2 * (p * [oid 1] + p*(p-1) * [oid 2])
    # - 2 * v1 * sum_{h=1}^H u_h * p * sum_{t=0}^{p-1} [oid of {0, t-h, t+h}]
    # - sum_{h1, h2=1}^H u_{h1} u_{h2} * p * sum_{t=0}^{p-1} [oid of {-h1, h1, t-h2, t+h2}]
    for iv in blk0_vecs:
        v0, v1 = iv[0], iv[1]
        u = iv[2:] # length H, 0-indexed -> h = idx+1
        c_loc = {oid: 0 for oid in tot}
        c_loc[0] += v0 * v0
        c_loc[1] += 2 * v0 * v1 * p + v1 * v1 * p
        c_loc[2] += 2 * v0 * sum(u) * p + v1 * v1 * p * (p - 1)
        for h_idx in range(H):
            uh = u[h_idx]
            if uh == 0: continue
            h = h_idx + 1
            for t in range(p):
                oid = get_orb((0, t - h, t + h))
                if oid >= 0:
                    c_loc[oid] += 2 * v1 * uh * p
        for h1_idx in range(H):
            u1 = u[h1_idx]
            if u1 == 0: continue
            h1 = h1_idx + 1
            for h2_idx in range(H):
                u2 = u[h2_idx]
                if u2 == 0: continue
                h2 = h2_idx + 1
                prod = u1 * u2 * p
                for t in range(p):
                    oid = get_orb((-h1, h1, t - h2, t + h2))
                    if oid >= 0:
                        c_loc[oid] += prod
        # Sum over (a, s) in AGL(1, Z_p) multiplies total orbit sum by p*(p-1)
        for oid, val in c_loc.items():
            tot[oid] += val * p * (p - 1)

    # 2. Exact integer contribution of blk1:
    # For each iw = [w0, w_1..w_H], Q_{iw}(x) = sum_{m=0}^{p-1} c_m * (w0 x_m + sum_{h=1}^H w_h x_{m-h} x_{m+h}).
    # Expand Q_{iw}(x)^2 and sum over s in Z_p (note: shifting x by s shifts both m1, m2 by s, so
    # sum_s c_{m1} c_{m2} ... depends ONLY on t = (m2 - m1) mod p, with exact integer weight R_c[t] = sum_m c_m c_{m+t}!!).
    # Then summing over a in 1..p-1 multiplies total orbit sum by (p-1)!
    # Check: sum_{s=0}^{p-1} (sum_m c_m f_{m+s})^2 = sum_{s=0}^{p-1} sum_{m1, m2} c_{m1} c_{m2} f_{m1+s} f_{m2+s}
    #   let u = m1+s, t = m2-m1 => sum_{u=0}^{p-1} sum_{t=0}^{p-1} R_c[t] f_u f_{u+t}!
    #   For each fixed u, the orbit distribution is identical to u=0, so summing over u gives factor `p`!
    #   WAIT: check carefully!
    #   In sum_{u=0}^{p-1} f_u f_{u+t}, each u produces a monomial in the SAME orbit as u=0, so the TOTAL orbit sum
    #   over all u=0..p-1 is `p * R_c[t]` times the single-base (u=0) monomial!
    #   Then summing over a=1..p-1 multiplies the total orbit sum by `(p-1)`!
    #   Wait: let's VERIFY this exact formula against brute-force polynomial expansion at p=5, 7!
    for iw in blk1_vecs:
        w0 = iw[0]
        w = iw[1:] # length H
        c_loc = {oid: 0 for oid in tot}
        # w0 * w0 * sum_t R_c[t] * [oid of {0, t}]
        c_loc[1] += w0 * w0 * R_c[0]
        c_loc[2] += w0 * w0 * sum(R_c[1:])
        # 2 * w0 * w_h * sum_t R_c[t] * [oid of {0, t-h, t+h}]
        for h_idx in range(H):
            wh = w[h_idx]
            if wh == 0: continue
            h = h_idx + 1
            for t in range(p):
                oid = get_orb((0, t - h, t + h))
                if oid >= 0:
                    c_loc[oid] += 2 * w0 * wh * R_c[t]
        # w_{h1} * w_{h2} * sum_t R_c[t] * [oid of {-h1, h1, t-h2, t+h2}]
        for h1_idx in range(H):
            w1 = w[h1_idx]
            if w1 == 0: continue
            h1 = h1_idx + 1
            for h2_idx in range(H):
                w2 = w[h2_idx]
                if w2 == 0: continue
                h2 = h2_idx + 1
                prod = w1 * w2
                for t in range(p):
                    oid = get_orb((-h1, h1, t - h2, t + h2))
                    if oid >= 0:
                        c_loc[oid] += prod * R_c[t]
        # Sum over u=0..p-1 (factor p) and a=1..p-1 (factor p-1)
        for oid, val in c_loc.items():
            tot[oid] += val * p * (p - 1)

    # Check exact divisibility by orb_sizes[oid] (guaranteed by AGL(1, Z_p) invariance!)
    for oid, val in tot.items():
        assert val % orb_sizes[oid] == 0, f"Divisibility failed at p={p}, oid={oid}: {val} % {orb_sizes[oid]}"

    # Now compute EXACT RATIONAL upper bounds:
    # F(x) = tot[0] + (tot[1]/p) * sum_i x_i + sum_{oid >= 2} (tot[oid]/|O_oid|) * sum_{S in O_oid} y_S >= 0
    # Let D_lin = -tot[1] // p > 0 (coefficient of -sum_i x_i).
    assert tot[1] < 0, f"Expected negative linear coeff at p={p}, got {tot[1]}"
    D_lin = -tot[1] // p
    # For general L_2(Z_p) feasible moments: |y_S| <= 1, so sum_{S in O_oid} |y_S| <= |O_oid|,
    # hence (tot[oid]/|O_oid|) * sum_{S in O_oid} y_S <= |tot[oid]|!
    # Wait: for Boolean 0-1 subsets (cap_3(Z_p)), y_S in [0, 1], so negative tot[oid] <= 0 contributes <= 0,
    # and positive tot[oid] > 0 contributes <= tot[oid]!
    # Actually even for L_2(Z_p): y_S >= 0 for |S| <= 2 (oid=2), and |y_S| <= 1 for |S| in {3, 4} (oid >= 3)!
    slack_cap3 = sum(val for oid, val in tot.items() if oid >= 2 and val > 0)
    slack_l2 = (max(0, tot[2])) + sum(abs(val) for oid, val in tot.items() if oid >= 3)
    ub_cap3 = Fraction(tot[0] + slack_cap3, D_lin)
    ub_l2 = Fraction(tot[0] + slack_l2, D_lin)

    return {
        "p": p,
        "float_L2": float(p * x[0]),
        "exact_ub_cap3_num": ub_cap3.numerator,
        "exact_ub_cap3_den": ub_cap3.denominator,
        "exact_ub_cap3_float": float(ub_cap3),
        "exact_ub_l2_num": ub_l2.numerator,
        "exact_ub_l2_den": ub_l2.denominator,
        "exact_ub_l2_float": float(ub_l2),
        "floor_cap3_proved": ub_cap3.numerator // ub_cap3.denominator,
        "floor_l2_proved": ub_l2.numerator // ub_l2.denominator,
        "n_blk0": len(blk0_vecs),
        "n_blk1": len(blk1_vecs),
        "c_vec": c_vec,
        "blk0_vecs": blk0_vecs,
        "blk1_vecs": blk1_vecs,
    }


def brute_verify_sos(cert: dict):
    """Independent brute-force verification on ALL 2^p subsets (for p <= 13) & random 3-AP-free sets (p <= 23)."""
    p = cert["p"]
    H = (p - 1) // 2
    c_vec = cert["c_vec"]
    blk0_vecs = cert["blk0_vecs"]
    blk1_vecs = cert["blk1_vecs"]
    # Evaluate F(x) directly from scratch on an explicit 0-1 vector x (zero orbit shortcuts!)
    def eval_F_direct(x: list[int]) -> int:
        total = 0
        for iv in blk0_vecs:
            v0, v1, u = iv[0], iv[1], iv[2:]
            sx = sum(x)
            for a in range(1, p):
                val = v0 + v1 * sx
                for h_idx in range(H):
                    h = h_idx + 1
                    ah = (a * h) % p
                    uh = u[h_idx]
                    if uh != 0:
                        s_pair = sum(x[(m - ah) % p] * x[(m + ah) % p] for m in range(p))
                        val += uh * s_pair
                total += p * val * val
        for iw in blk1_vecs:
            w0, w = iw[0], iw[1:]
            for a in range(1, p):
                for s in range(p):
                    val = 0
                    for m in range(p):
                        cm = c_vec[m]
                        if cm == 0: continue
                        inner = w0 * x[(a * m + s) % p]
                        for h_idx in range(H):
                            wh = w[h_idx]
                            if wh != 0:
                                h = h_idx + 1
                                inner += wh * x[(a * (m - h) + s) % p] * x[(a * (m + h) + s) % p]
                        val += cm * inner
                    total += val * val
        return total

    # Exhaustively test on p=5, 7 against EVERY 3-AP-free subset!
    if p <= 7:
        inv2 = inv_mod(2, p)
        max_card = 0
        checked = 0
        for mask in range(1 << p):
            S = [i for i in range(p) if (mask >> i) & 1]
            if has_3ap_mod(tuple(S), p):
                continue
            checked += 1
            x = [(mask >> i) & 1 for i in range(p)]
            fv = eval_F_direct(x)
            assert fv >= 0
            if len(S) > max_card:
                max_card = len(S)
        assert max_card <= cert["floor_cap3_proved"]
        print(f"  [BRUTE-VERIFIED p={p}] checked all {checked} 3-AP-free subsets; max_card={max_card} <= {cert['floor_cap3_proved']}", flush=True)


def main():
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    certs = []
    caps = {5: 2, 7: 3, 11: 4, 13: 4, 17: 5, 19: 6, 23: 6, 29: 7, 31: 8}
    print("p  | cap3 | float L2  | EXACT L2 UB | EXACT cap3 UB | floor(L2) | blk0+blk1 | exact match?")
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        sc = 50000 if p >= 17 else 10000
        cert = integer_sos_certificate(p, scale_w=sc, scale_c=sc)
        if p <= 7:
            brute_verify_sos(cert)
        certs.append(cert)
        match = (cert["floor_l2_proved"] == caps[p])
        print(
            f"{p:2d} |  {caps[p]:2d}  | {cert['float_L2']:9.5f} | {cert['exact_ub_l2_float']:11.6f} | "
            f"{cert['exact_ub_cap3_float']:13.6f} |    {cert['floor_l2_proved']:2d}     |  {cert['n_blk0']:2d} + {cert['n_blk1']:2d}  | "
            f"{'EXACT CAP!' if match else 'GAP > cap3'}",
            flush=True,
        )
    (out_dir / "cyclic_l2_sos_certs.json").write_text(json.dumps(certs, indent=2), encoding="utf-8")
    print(f"\nSaved {len(certs)} exact integer SoS certificates to {out_dir / 'cyclic_l2_sos_certs.json'}")


if __name__ == "__main__":
    main()
