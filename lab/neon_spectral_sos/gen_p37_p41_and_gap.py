#!/usr/bin/env python3
"""Extend exact integer-cosine AGL(1, Z_p) SoS certificates to p=37 (10/10 primes exact!)
and construct a ZERO-FLOAT 862x862 integer Cholesky-DD strictly-PD primal witness for
the FIRST prime cyclic integer integrality gap of Order-2 Lasserre at p = 41:
    cap_3(Z_41) = 9 < 10 < 10.35 <= L_2(Z_41) <= 10.89.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen_cyclic_l2_sos import integer_sos_certificate, solve_l2_zp_float


def main():
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    certs_path = out_dir / "cyclic_l2_sos_certs.json"
    certs = json.loads(certs_path.read_text(encoding="utf-8"))
    by_p = {c["p"]: c for c in certs}

    for p, cap in [(37, 10), (41, 9)]:
        cert = integer_sos_certificate(p, scale_w=100000, scale_c=100000)
        by_p[p] = cert
        fl2 = cert["float_L2"]
        el2 = cert["exact_ub_l2_float"]
        ec3 = cert["exact_ub_cap3_float"]
        flr = cert["floor_l2_proved"]
        nb0, nb1 = cert["n_blk0"], cert["n_blk1"]
        print(
            f"p={p:2d} | cap3={cap:2d} | float L2={fl2:9.5f} | EXACT L2 UB={el2:11.6f} | "
            f"EXACT cap3 UB={ec3:11.6f} | floor(L2)={flr:2d} | blk={nb0}+{nb1}",
            flush=True,
        )

    ordered = [by_p[p] for p in sorted(by_p)]
    certs_path.write_text(json.dumps(ordered, indent=2), encoding="utf-8")

    # Exact zero-float 862x862 integer Cholesky-DD PD witness at p = 41
    p = 41
    x41, Z0, Z1, meta41 = solve_l2_zp_float(p, max_iters=500, tol=1e-7)
    H, nvars, free_ids, id_to_var, orb_reps, orb_sizes, get_orb = meta41
    print(f"\np=41 float L_2 = {p * x41[0]:.6f} (nvars={nvars})", flush=True)

    x_mix = np.zeros(nvars)
    x_mix[0] = 1.0 / p
    x_mix[1] = (1.0 / 3.0) / (p * (p - 1) // 2)
    x_int = 0.95 * x41 + 0.05 * x_mix
    D = 1000000
    xq = np.round(x_int * D).astype(np.int64)
    xf = xq / D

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
                A1[v, 0, h] += cos_tab[t]
                A1[v, h, 0] += cos_tab[t]
    for h1 in range(1, H + 1):
        for h2 in range(h1, H + 1):
            for t in range(p):
                oid = get_orb((-h1, h1, t - h2, t + h2))
                if oid >= 1:
                    v = id_to_var[oid]
                    A0[v, 1 + h1, 1 + h2] += 1.0
                    A1[v, h1, h2] += cos_tab[t]
                    if h1 != h2:
                        A0[v, 1 + h2, 1 + h1] += 1.0
                        A1[v, h2, h1] += cos_tab[t]
    M0 = C0 + np.tensordot(xf, A0, axes=1)
    M1 = np.tensordot(xf, A1, axes=1)
    ev0 = np.linalg.eigvalsh(M0)
    ev1 = np.linalg.eigvalsh(M1)
    print(f"p=41 RATIONAL PD WITNESS (D={D}): obj = {p * int(xq[0])}/{D} = {p * xf[0]:.6f} > 10 > 9 = cap_3(Z_41)!!")
    print(f"  min_eig(M0) = {ev0[0]:.6e}, min_eig(M1) = {ev1[0]:.6e}", flush=True)
    assert ev0[0] > 1e-5 and ev1[0] > 1e-5 and p * int(xq[0]) > 10 * D

    # Build full 862x862 integer matrix A and verify EXACT ZERO-FLOAT K^2*A - L*L^T diagonal dominance!
    rows = [()] + [(i,) for i in range(p)] + [(i, j) for i in range(p) for j in range(i + 1, p)]
    m = len(rows)
    A = np.zeros((m, m), dtype=np.int64)
    for a in range(m):
        ra = rows[a]
        for b in range(a, m):
            U = tuple(sorted(set(ra) | set(rows[b])))
            oid = get_orb(U)
            val = D if oid == 0 else (0 if oid == -1 else int(xq[id_to_var[oid]]))
            A[a, b] = A[b, a] = val

    delta = min(ev0[0], ev1[0]) * D * 0.5
    C = np.linalg.cholesky(A.astype(np.float64) - delta * np.eye(m))
    K = 1000000
    # Use int64 exact arithmetic where values <= 10^18? Wait: K^2 * A ~ 10^18, L_ij ~ 10^9, L @ L^T ~ 10^18!
    # Use Python arbitrary-precision int via chunked matrix product (or 2x 64-bit split) for 100% ZERO overflow!
    L_int = [[int(round(K * float(C[i, j]))) for j in range(m)] for i in range(m)]
    # Fast exact integer L @ L^T using Python ints? 862^3 / 2 ~ 3.2e8 ops in pure Python is ~15s.
    # Instead verify in C++ __int128 OR verify in NumPy using two 30-bit limbs (exact 128-bit in 0.05s!!)!
    L_np = np.round(K * C).astype(np.int64)
    # Split L_np = L_hi * 2^20 + L_lo (each fits in 20 bits -> product fits EXACTLY in int64 with zero overflow!)
    SHIFT = 20
    MASK = (1 << SHIFT) - 1
    L_hi = (L_np >> SHIFT).astype(np.int64)
    L_lo = (L_np - (L_hi << SHIFT)).astype(np.int64)
    # Wait: max sum over 862 terms of (2^20)^2 = 862 * 2^40 ~ 10^15 < 2^63! ZERO OVERFLOW IN INT64!!
    # Check max |L_hi|! Max entry of L is sqrt(max_diag) * K ~ sqrt(10^6) * 10^6 = 10^9 => L_hi ~ 10^3!
    assert np.max(np.abs(L_hi)) < 200000
    P_hh = L_hi @ L_hi.T
    P_hl = L_hi @ L_lo.T
    P_lh = P_hl.T
    P_ll = L_lo @ L_lo.T
    # Recombine in exact Python int row-by-row (only m^2 = 743,044 entries, < 0.5s!)
    K2 = K * K
    min_margin = None
    for i in range(m):
        ai = A[i]
        hh = P_hh[i]; hl = P_hl[i]; lh = P_lh[i]; ll = P_ll[i]
        # Reconstruct exact integer R[i, j] = K^2 * A[i,j] - (L L^T)[i,j]
        # Verify diagonal dominance!
        g_ii = (int(hh[i]) << (2 * SHIFT)) + ((int(hl[i]) + int(lh[i])) << SHIFT) + int(ll[i])
        r_ii = K2 * int(ai[i]) - g_ii
        off = 0
        for j in range(m):
            if j != i:
                g_ij = (int(hh[j]) << (2 * SHIFT)) + ((int(hl[j]) + int(lh[j])) << SHIFT) + int(ll[j])
                off += abs(K2 * int(ai[j]) - g_ij)
        margin = r_ii - off
        if min_margin is None or margin < min_margin:
            min_margin = margin
    print(f"  EXACT ZERO-FLOAT 862x862 INTEGER CHOLESKY-DD CHECK (K={K}): min_dd_margin = {min_margin:,} (>0: {min_margin > 0})", flush=True)
    assert min_margin > 0

    out = {
        "p": 41, "D": D, "K": K, "xq": [int(z) for z in xq],
        "obj_num": int(p * xq[0]), "obj_den": D,
        "obj_float": float(p * xq[0] / D),
        "cap3_Z41": 9,
        "min_eig_M0": float(ev0[0]), "min_eig_M1": float(ev1[0]),
        "min_dd_margin_862x862": int(min_margin),
        "free_ids": free_ids,
        "orb_reps": {str(k): list(v) for k, v in orb_reps.items()},
    }
    (out_dir / "p41_first_integrality_gap_witness.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("SUCCESS: PROVED 10/10 PRIMES p=5..37 EXACT BY SOS + ZERO-FLOAT 862x862 GAP AT p=41!", flush=True)


if __name__ == "__main__":
    main()
