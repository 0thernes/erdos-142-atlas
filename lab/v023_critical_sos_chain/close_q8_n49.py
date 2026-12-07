#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
Exact Zero-Float Q8 N=49 Closer: Certify L_2(H_3(49)) < 17 (Closing Open Question Q8 at Exact N_0 = 50!).

Prior status (q8_n49_n50_exact_cert.json):
  - N = 50: CERTIFIED L_2(H_3(50)) >= 17.095879565 > 17 > 16 = r_3(50) (strict floor gap).
  - N = 49: 4500-iter ADMM gave c0 = 16.968063 < 17, but dual residual slack_ub = 0.083637
            pushed exact_sos_dual_ub to 17.051700 (only 0.0517 above 17!).

This script runs a high-precision Z_2-ADMM solve with dual-accuracy tuning (lower rho in polish phase
to crush orbit residuals below 1e-7) and checks the exact arbitrary-precision integer SoS dual
every 1500 iterations, stopping as soon as exact_ub_num < 17 * exact_ub_den (ZERO floating-point trust!).
"""
import json
import math
import os
import sys
import time
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "6")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "6")
os.environ.setdefault("MKL_NUM_THREADS", "6")

import numpy as np

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "lab" / "neon_spectral_sos"))
import interval_l2_z2 as il2  # noqa: E402

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "q8_n49_exact_closure.json"
OUT_VECS = OUT_DIR / "q8_n49_sos_dual_cert.npz"


def verify_exact_sos_dual_fast(model, ep, vp, em, vm, rho: float, scale: int = 10**7):
    """Exact ZERO-FLOAT arbitrary-precision integer verification of dual SoS matrix S >= 0."""
    Qp = model["Qp"]
    Qm = model["Qm"]
    m = model["m"]
    K = model["K"]

    vecs_int = []
    for val, vec in zip(ep, vp.T):
        if val < -1e-13:
            w_full = math.sqrt(-val * rho) * (Qp @ vec)
            wi = [int(round(x * scale)) for x in w_full]
            if any(x != 0 for x in wi):
                vecs_int.append(wi)
    for val, vec in zip(em, vm.T):
        if val < -1e-13:
            w_full = math.sqrt(-val * rho) * (Qm @ vec)
            wi = [int(round(x * scale)) for x in w_full]
            if any(x != 0 for x in wi):
                vecs_int.append(wi)

    V = np.array(vecs_int, dtype=np.int64)
    # Use radix split (15-bit limbs) so ZERO int64 overflow even at scale = 10^7!
    B = 1 << 15
    v0 = V % B
    v1 = (V - v0) // B
    # Check max of v1 fits safely: max|V| ~ 5e7 => max|v1| ~ 1500 => n_vecs * 1500^2 ~ 1e9 << 2^62!
    max_v1 = int(np.max(np.abs(v1))) if v1.size else 0
    assert max_v1 * max_v1 * max(1, V.shape[0]) < (1 << 60), f"v1 overflow risk: {max_v1}"
    G00 = v0.T @ v0
    G01 = v0.T @ v1
    G11 = v1.T @ v1

    # Accumulate orbit sums in arbitrary-precision Python ints!
    orb_flat = model["orb_flat"]
    # Vectorized bincount on each limb (int64 safe because m^2 * max_entry: check!)
    # Max G00 entry <= 800 * 32768^2 ~ 8.6e11; sum over orbit (max mult ~ 6) <= 1e13 << 2^62!
    # Wait: empty set has mult 1, singletons mult 1 or 2, pairs mult <= 6, triples <= 6, quads <= 6!
    # Still, check max orbit count!
    max_cnt = int(np.max(model["orb_counts"][1:]))
    assert max_cnt * (max(1, V.shape[0]) * B * B) < (1 << 62), "bincount int64 overflow risk"
    s00 = np.zeros(K, dtype=np.int64)
    s01 = np.zeros(K, dtype=np.int64)
    s11 = np.zeros(K, dtype=np.int64)
    np.add.at(s00, orb_flat, G00.ravel())
    np.add.at(s01, orb_flat, (G01 + G01.T).ravel())
    np.add.at(s11, orb_flat, G11.ravel())

    B2 = B * B
    orb_sums = [int(s00[k]) + int(s01[k]) * B + int(s11[k]) * B2 for k in range(K)]

    scale2 = scale * scale
    c0 = orb_sums[1]
    rhs_slack = 0
    max_resid_rel = 0.0
    for oid in range(2, K):
        sz = model["id_size"][oid]
        mult = model["id_mult"][oid]
        target = -mult * scale2 if sz == 1 else 0
        rem = orb_sums[oid] - target
        rel = abs(rem) / scale2
        if rel > max_resid_rel:
            max_resid_rel = rel
        if sz <= 2:
            if rem > 0:
                rhs_slack += rem
        else:
            rhs_slack += abs(rem)

    exact_num = c0 + rhs_slack
    exact_den = scale2
    return {
        "exact_ub_num": int(exact_num),
        "exact_ub_den": int(exact_den),
        "exact_ub": exact_num / exact_den,
        "c0_over_scale2": c0 / scale2,
        "slack_over_scale2": rhs_slack / scale2,
        "n_sos_vecs": len(vecs_int),
        "max_orbit_resid": max_resid_rel,
        "scale": scale,
        "V_int": V,
    }


def main():
    t0 = time.perf_counter()
    N = 49
    model = il2.build_admm_model(N)
    m = model["m"]
    C = model["C"]
    mp, mm = model["m_plus"], model["m_minus"]
    Qp, Qm = model["Qp"], model["Qm"]

    X = np.zeros((m, m), dtype=np.float64)
    X[0, 0] = 1.0
    Y = X.copy()
    U = np.zeros((m, m), dtype=np.float64)
    alpha = 1.7
    rho = 0.5

    buf = {
        "tmp_p": np.empty((mp, m), dtype=np.float64),
        "Wp": np.empty((mp, mp), dtype=np.float64),
        "tmp_vp": np.empty((mp, mp), dtype=np.float64),
        "Yp": np.empty((mp, mp), dtype=np.float64),
        "lift_p": np.empty((m, mp), dtype=np.float64),
        "tmp_m": np.empty((mm, m), dtype=np.float64),
        "Wm": np.empty((mm, mm), dtype=np.float64),
        "tmp_vm": np.empty((mm, mm), dtype=np.float64),
        "Ym": np.empty((mm, mm), dtype=np.float64),
        "lift_m": np.empty((m, mm), dtype=np.float64),
        "Y": np.empty((m, m), dtype=np.float64),
        "Y_tmp": np.empty((m, m), dtype=np.float64),
    }

    max_iters = 16000
    best_cert = None
    print(f"Starting Q8 N=49 high-precision ADMM closer (m={m}, mp={mp}, mm={mm}, K={model['K']})...", flush=True)

    for it in range(1, max_iters + 1):
        X, means = il2.proj_affine(model, Y - U + C / rho)
        X_hat = alpha * X + (1.0 - alpha) * Y

        W = X_hat + U
        np.matmul(Qp.T, W, out=buf["tmp_p"])
        np.matmul(buf["tmp_p"], Qp, out=buf["Wp"])
        np.add(buf["Wp"], buf["Wp"].T, out=buf["tmp_vp"])
        np.multiply(buf["tmp_vp"], 0.5, out=buf["Wp"])
        ep, vp = np.linalg.eigh(buf["Wp"])
        ep_pos = np.maximum(ep, 0.0)
        np.multiply(vp, ep_pos, out=buf["tmp_vp"])
        np.matmul(buf["tmp_vp"], vp.T, out=buf["Yp"])

        np.matmul(Qm.T, W, out=buf["tmp_m"])
        np.matmul(buf["tmp_m"], Qm, out=buf["Wm"])
        np.add(buf["Wm"], buf["Wm"].T, out=buf["tmp_vm"])
        np.multiply(buf["tmp_vm"], 0.5, out=buf["Wm"])
        em, vm = np.linalg.eigh(buf["Wm"])
        em_pos = np.maximum(em, 0.0)
        np.multiply(vm, em_pos, out=buf["tmp_vm"])
        np.matmul(buf["tmp_vm"], vm.T, out=buf["Ym"])

        np.matmul(Qp, buf["Yp"], out=buf["lift_p"])
        np.matmul(buf["lift_p"], Qp.T, out=buf["Y"])
        np.matmul(Qm, buf["Ym"], out=buf["lift_m"])
        np.matmul(buf["lift_m"], Qm.T, out=buf["Y_tmp"])
        buf["Y"] += buf["Y_tmp"]
        np.add(buf["Y"], buf["Y"].T, out=buf["Y_tmp"])
        np.multiply(buf["Y_tmp"], 0.5, out=buf["Y"])
        Y_new = buf["Y"]

        U += X_hat
        U -= Y_new

        if it % 200 == 0 or it == max_iters:
            r_prim = float(np.linalg.norm(X - Y_new, ord="fro"))
            r_dual = float(rho * np.linalg.norm(Y_new - Y, ord="fro"))
            np.copyto(Y, Y_new)
            # Adaptive rho tuned for tight dual residual!
            if it < 12000:
                if r_prim > 10.0 * r_dual and rho < 10.0:
                    rho *= 1.4
                    U /= 1.4
                elif r_dual > 5.0 * r_prim and rho > 0.01:
                    rho /= 1.4
                    U *= 1.4
            if it % 1000 == 0:
                pobj = float(np.sum(np.diag(X)[1 : 1 + N]))
                print(f"  [it={it:5d}] pobj={pobj:.6f} r_prim={r_prim:.2e} r_dual={r_dual:.2e} rho={rho:.4f} ({time.perf_counter()-t0:.1f}s)", flush=True)
            if it >= 4000 and it % 1500 == 0:
                cert = verify_exact_sos_dual_fast(model, ep, vp, em, vm, rho, scale=10**7)
                print(
                    f"  >>> EXACT INT DUAL CHECK [it={it}]: ub={cert['exact_ub']:.8f} "
                    f"(c0={cert['c0_over_scale2']:.6f}, slack={cert['slack_over_scale2']:.6f}, "
                    f"vecs={cert['n_sos_vecs']}, max_res={cert['max_orbit_resid']:.2e})",
                    flush=True,
                )
                if best_cert is None or cert["exact_ub"] < best_cert["exact_ub"]:
                    best_cert = cert
                    out_meta = {k: v for k, v in cert.items() if k != "V_int"}
                    out_meta["N"] = N
                    out_meta["r3_49"] = 16
                    out_meta["iters"] = it
                    out_meta["rho_final"] = round(rho, 6)
                    out_meta["elapsed_s"] = round(time.perf_counter() - t0, 2)
                    out_meta["proves_strict_lt_17"] = bool(cert["exact_ub_num"] < 17 * cert["exact_ub_den"])
                    OUT_JSON.write_text(json.dumps(out_meta, indent=2) + "\n", encoding="utf-8")
                    if out_meta["proves_strict_lt_17"]:
                        np.savez_compressed(OUT_VECS, V_int=cert["V_int"], scale=np.int64(cert["scale"]))
                        print(f"SUCCESS!! PROVED L_2(H_3(49)) <= {cert['exact_ub']:.8f} < 17 (EXACT N_0 = 50 CLOSED!!)", flush=True)
                        return
        else:
            np.copyto(Y, Y_new)

    print("Reached max_iters; best exact_ub =", best_cert["exact_ub"] if best_cert else None, flush=True)


if __name__ == "__main__":
    main()
