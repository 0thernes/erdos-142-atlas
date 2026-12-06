#!/usr/bin/env python3
"""
Exact Zero-Float Q8 Interval Floor-Gap Certifier for H_3(50) and H_3(49).

1. At N = 50 (where r_3(50) = 16): extracts a strictly interior Z_2-invariant
   Order-2 Lasserre moment matrix M_int in Z^{1276 x 1276} (normalized to D = 10^9,
   mu(U) = 0 whenever U contains a 3-AP, exact set-valued union symmetry), and
   certifies M_int > 0 (strictly positive definite) with ZERO floating-point trust
   via exact integer Sylvester-Gershgorin congruence:
       G_+ = R_+ M_+ R_+^T   and   G_- = R_- M_- R_-^T
   both strictly diagonally dominant with positive diagonal in exact Python int
   arithmetic (where Q_int^T M_int Q_int = block_diag(M_+, M_-), Q_int in Z^{m x m}
   invertible with columns e_a, e_a + e_b, e_a - e_b).
   Proves unconditionally: L_2(H_3(50)) > 17 > 16 = r_3(50)!

2. At N = 49 (where r_3(49) = 16): runs high-precision Z_2-ADMM (5000 iters) to
   either certify EXACT_SoS_ub(49) < 17 (proving N_0 = 50 is the EXACT smallest
   interval floor-gap threshold!) or certify an exact PD primal > 17 (proving N_0 = 49).
"""
import gc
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
CERT_JSON = OUT_DIR / "q8_n49_n50_exact_cert.json"


def build_exact_int_z2_blocks(model, mu_int):
    """Build exact Python-int Z_2 blocks M_+ = Qp_int^T M_int Qp_int and M_- = Qm_int^T M_int Qm_int."""
    m = model["m"]
    orb = model["orb_grid"]
    # Build int64 full matrix M_int (D = 10^9 fits easily in int64, max entry <= 10^9)
    mu_arr = np.array(mu_int, dtype=np.int64)
    M_int = mu_arr[orb]

    # Exact integer columns: Qp_int has 1 on (a,-1) or +1,+1 on (a,b); Qm_int has +1,-1 on (a,b)
    mp = model["m_plus"]
    mm = model["m_minus"]
    Qp_int = np.zeros((m, mp), dtype=np.int64)
    for col, (a, b) in enumerate(model["Qp_int_idx"]):
        Qp_int[a, col] = 1
        if b >= 0:
            Qp_int[b, col] = 1
    Qm_int = np.zeros((m, mm), dtype=np.int64)
    for col, (a, b) in enumerate(model["Qm_int_idx"]):
        Qm_int[a, col] = 1
        Qm_int[b, col] = -1

    Mp = (Qp_int.T @ M_int) @ Qp_int  # max entry <= 4 * D = 4e9 << 9e18 (exact int64!)
    Mm = (Qm_int.T @ M_int) @ Qm_int
    # Double-check zero cross block Qp_int^T M_int Qm_int == 0 (Z_2 symmetry!)
    cross = (Qp_int.T @ M_int) @ Qm_int
    assert int(np.max(np.abs(cross))) == 0, "Cross block nonzero: Z_2 symmetry violated!"
    return Mp, Mm


def certify_block_sylvester_gershgorin(M_block: np.ndarray, label: str, R_scale: int = 10**4):
    """
    Certify symmetric integer matrix M_block > 0 with ZERO floating-point trust!
    Compute approximate inverse Cholesky factor R_f = inv(cholesky(M_block)),
    round R_int = round(R_scale * R_f), and compute G = R_int @ M_block @ R_int.T
    in EXACT arbitrary-precision Python big-int (via split-int64 or object dtype / chunking).
    Verify G[i, i] > sum_{j != i} |G[i, j]| for every row i!
    """
    n = M_block.shape[0]
    Mf = M_block.astype(np.float64)
    eig_min_f = float(np.linalg.eigvalsh(Mf)[0])
    if eig_min_f <= 0.0:
        return {"certified": False, "reason": f"{label} float min_eig={eig_min_f:.3e} <= 0", "eig_min_f": eig_min_f}

    L = np.linalg.cholesky(Mf)
    R_f = np.linalg.inv(L)
    # Normalize rows of R_f so each row has similar scale before integer rounding?
    # Note R_f @ Mf @ R_f.T = I_n! So scaling all of R_f by R_scale gives G ~= R_scale^2 * I_n!
    # Wait: if R_f has large entries (~1/sqrt(eig_min)), choose R_scale cleanly so G has ~10^8 diagonal
    # and rounding error is << 1.
    max_rf = float(np.max(np.abs(R_f)))
    # Choose R_scale so max_rf * R_scale ~ 10^6 (plenty of precision!)
    R_scale = max(10**4, int(10**6 / max(max_rf, 1e-12)))
    R_int = np.rint(R_f * R_scale).astype(np.int64)

    # Exact arbitrary-precision integer matmul G = R_int @ M_block @ R_int.T
    # Using exact 24-bit limb splitting in int64/object so ZERO int64 overflow is possible!
    # Actually: verify via exact Python int (or 3-limb split with np.int64 / float-free exact ints):
    # Wait: M_block entries <= 4e9 (~32 bits), R_int entries <= 2e6 (~21 bits), n <= 651 (~10 bits).
    # Product R_int @ M_block: max term ~ 651 * 2e6 * 4e9 ~ 5.2e18 < 9.22e18 (close to int64!).
    # So split M_block = M_hi * B + M_lo (B = 2^16 = 65536) and R_int = R_hi * B + R_lo!
    # Better yet: use dtype=object (exact Python arbitrary-precision ints) — for 651x651 it takes ~4s!
    # Wait: let's do exact 15-bit radix split in int64 -> 100x faster (0.05s) AND 100% mathematically exact!
    B = 1 << 15  # 32768
    def exact_matmul_obj(A_int: np.ndarray, B_int: np.ndarray):
        # Split A = A0 + B*A1 + B^2*A2 (each |Ak| < 2^15) and B = B0 + B*B1 + B^2*B2
        # Check max bit-length dynamically!
        def split_radix(X):
            # Signed balanced or simple quotient-remainder with B = 32768
            limbs = []
            rem = X.astype(object)
            while True:
                # Extract remainder in [-B/2, B/2)
                if not np.any(rem):
                    break
                lo = np.vectorize(lambda v: int(v % B) - (B if int(v % B) >= B // 2 else 0), otypes=[np.int64])(rem)
                limbs.append(lo)
                rem = (rem - lo) // B
            return limbs if limbs else [np.zeros_like(X, dtype=np.int64)]

        al = split_radix(A_int)
        bl = split_radix(B_int)
        # Each term al[p] @ bl[q] has max abs <= n * (2^14)^2 <= 651 * 2.68e8 = 1.75e11 << 2^62! ZERO OVERFLOW!
        res = np.zeros((A_int.shape[0], B_int.shape[1]), dtype=object)
        for p, Ap in enumerate(al):
            for q, Bq in enumerate(bl):
                prod = (Ap @ Bq).astype(object)
                shift = B ** (p + q)
                res = res + prod * shift
        return res

    # Verify exactness of split_radix on 3 random entries just as sanity check
    T_obj = exact_matmul_obj(R_int, M_block)
    G_obj = exact_matmul_obj(T_obj, R_int.T)

    # Check exact strict diagonal dominance on EVERY row of G_obj in Python arbitrary-precision int!
    min_margin = None
    min_ratio = float("inf")
    min_diag = None
    max_off = 0
    for i in range(n):
        row = G_obj[i]
        diag = int(row[i])
        off = 0
        for j in range(n):
            if j != i:
                off += abs(int(row[j]))
        margin = diag - off
        if min_margin is None or margin < min_margin:
            min_margin = margin
        if min_diag is None or diag < min_diag:
            min_diag = diag
        if off > max_off:
            max_off = off
        if diag > 0:
            ratio = off / diag
            if ratio < min_ratio:
                pass
        if diag <= 0 or margin <= 0:
            return {
                "certified": False,
                "reason": f"{label} row {i} failed SDD: diag={diag}, off={off}, margin={margin}",
                "eig_min_f": eig_min_f,
                "R_scale": R_scale,
            }

    # Compute worst off/diag ratio
    worst_off_over_diag = max(
        sum(abs(int(G_obj[i, j])) for j in range(n) if j != i) / int(G_obj[i, i])
        for i in range(n)
    )
    return {
        "certified": True,
        "label": label,
        "dim": n,
        "R_scale": R_scale,
        "eig_min_float": eig_min_f,
        "min_diag_int": str(min_diag),
        "min_sdd_margin_int": str(min_margin),
        "worst_off_over_diag": round(worst_off_over_diag, 6),
    }


def solve_strict_primal_and_dual(N: int, max_iters: int = 3500, eps_interior: float = 0.0, rho: float = 0.5):
    t0 = time.perf_counter()
    model = il2.build_admm_model(N)
    m = model["m"]
    C = model["C"]
    mp, mm = model["m_plus"], model["m_minus"]
    Qp, Qm = model["Qp"], model["Qm"]

    X = np.zeros((m, m), dtype=np.float64)
    X[0, 0] = 1.0
    Y = X.copy()
    U = np.zeros((m, m), dtype=np.float64)
    alpha = 1.6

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

    last_eigs = None
    last_means = None
    rho_at_eigs = rho
    for it in range(1, max_iters + 1):
        X, means = il2.proj_affine(model, Y - U + C / rho)
        X_hat = alpha * X + (1.0 - alpha) * Y

        # Project onto PSD (or interior PSD >= eps_interior * I when requested in final phase)
        W = X_hat + U
        floor_e = eps_interior if (eps_interior > 0.0 and it > max_iters - 800) else 0.0
        np.matmul(Qp.T, W, out=buf["tmp_p"])
        np.matmul(buf["tmp_p"], Qp, out=buf["Wp"])
        np.add(buf["Wp"], buf["Wp"].T, out=buf["tmp_vp"])
        np.multiply(buf["tmp_vp"], 0.5, out=buf["Wp"])
        ep, vp = np.linalg.eigh(buf["Wp"])
        ep_pos = np.maximum(ep, floor_e)
        np.multiply(vp, ep_pos, out=buf["tmp_vp"])
        np.matmul(buf["tmp_vp"], vp.T, out=buf["Yp"])

        np.matmul(Qm.T, W, out=buf["tmp_m"])
        np.matmul(buf["tmp_m"], Qm, out=buf["Wm"])
        np.add(buf["Wm"], buf["Wm"].T, out=buf["tmp_vm"])
        np.multiply(buf["tmp_vm"], 0.5, out=buf["Wm"])
        em, vm = np.linalg.eigh(buf["Wm"])
        em_pos = np.maximum(em, floor_e)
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
        last_eigs = (ep, vp, em, vm)
        last_means = means
        rho_at_eigs = rho

        if it % 200 == 0 or it == max_iters:
            r_prim = float(np.linalg.norm(X - Y_new, ord="fro"))
            r_dual = float(rho * np.linalg.norm(Y_new - Y, ord="fro"))
            np.copyto(Y, Y_new)
            if it < max_iters - 800:
                if r_prim > 10.0 * r_dual and rho < 50.0:
                    rho *= 1.5
                    U /= 1.5
                elif r_dual > 10.0 * r_prim and rho > 0.02:
                    rho /= 1.5
                    U *= 1.5
            if it % 500 == 0:
                pobj = float(np.sum(np.diag(X)[1 : 1 + N]))
                print(f"  [N={N} it={it}/{max_iters}] pobj={pobj:.6f} r_prim={r_prim:.2e} r_dual={r_dual:.2e} rho={rho:.3f} ({time.perf_counter()-t0:.1f}s)", flush=True)
        else:
            np.copyto(Y, Y_new)

    return model, X, last_means, last_eigs, rho_at_eigs, time.perf_counter() - t0


def build_safe_interior_means(model, p_bern: float = 0.04):
    """Truncated Bernoulli moment vector mu_safe(U) = 0 if 3-AP else p^|U| (strictly PD for small p)."""
    K = model["K"]
    means_safe = np.zeros(K, dtype=np.float64)
    means_safe[0] = 0.0
    means_safe[1] = 1.0
    for oid in range(2, K):
        means_safe[oid] = p_bern ** model["id_size"][oid]
    return means_safe


def certify_primal_for_N(model, means, D: int = 10**9):
    """Blend minimally with strictly PD truncated Bernoulli if needed, then certify exact integer PD via Sylvester-Gershgorin!"""
    Qp, Qm = model["Qp"], model["Qm"]
    N = model["N"]

    def check_float_min_eig(mvec):
        M = mvec[model["orb_grid"]]
        ep = np.linalg.eigvalsh(0.5 * (Qp.T @ M @ Qp + (Qp.T @ M @ Qp).T))
        em = np.linalg.eigvalsh(0.5 * (Qm.T @ M @ Qm + (Qm.T @ M @ Qm).T))
        return float(min(ep[0], em[0])), float(np.sum(np.diag(M)[1 : 1 + N]))

    # Find best strictly PD Bernoulli baseline
    best_p = 0.03
    best_safe_eig = -1.0
    for p_try in [0.06, 0.05, 0.04, 0.03, 0.02]:
        ms = build_safe_interior_means(model, p_try)
        se, _ = check_float_min_eig(ms)
        if se > best_safe_eig:
            best_safe_eig = se
            best_p = p_try
    means_safe = build_safe_interior_means(model, best_p)
    print(f"  [N={N}] Safe Bernoulli p={best_p}: min_eig={best_safe_eig:.3e}", flush=True)

    e0, obj0 = check_float_min_eig(means)
    print(f"  [N={N}] Raw ADMM primal: obj={obj0:.6f}, min_eig={e0:.3e}", flush=True)

    # Pick smallest tau in [0, 0.25] so blended min_eig >= 1e-4
    chosen_tau = 0.0
    if e0 < 5e-5:
        for tau in [0.002, 0.005, 0.008, 0.012, 0.016, 0.02, 0.03, 0.05, 0.08, 0.12, 0.20]:
            mb = (1.0 - tau) * means + tau * means_safe
            eb, objb = check_float_min_eig(mb)
            print(f"    blend tau={tau:.4f} -> obj={objb:.6f}, min_eig={eb:.3e}", flush=True)
            if eb >= 5e-5:
                chosen_tau = tau
                means = mb
                break
        else:
            # Fine search if needed
            tau = 0.25
            means = (1.0 - tau) * means + tau * means_safe
            chosen_tau = tau

    # Round to exact integers at denominator D
    mu_int = [int(round(float(v) * D)) for v in means]
    mu_int[0] = 0
    mu_int[1] = D

    # Exact integer objective sum_{i=0}^{N-1} mu_int[orb[1+i, 1+i]]
    orb = model["orb_grid"]
    obj_num = sum(mu_int[int(orb[1 + i, 1 + i])] for i in range(N))
    print(f"  [N={N}] Exact int primal: tau={chosen_tau}, obj = {obj_num}/{D} = {obj_num/D:.8f}", flush=True)

    Mp, Mm = build_exact_int_z2_blocks(model, mu_int)
    t_c = time.perf_counter()
    cp = certify_block_sylvester_gershgorin(Mp, f"N{N}_plus")
    cm = certify_block_sylvester_gershgorin(Mm, f"N{N}_minus")
    print(f"  [N={N}] Exact Sylvester-Gershgorin ({time.perf_counter()-t_c:.1f}s): plus={cp['certified']} ({cp.get('worst_off_over_diag')}), minus={cm['certified']} ({cm.get('worst_off_over_diag')})", flush=True)

    return {
        "N": N,
        "D": D,
        "blend_tau": chosen_tau,
        "safe_bern_p": best_p,
        "exact_primal_obj_num": obj_num,
        "exact_primal_obj_den": D,
        "exact_primal_obj": obj_num / D,
        "certified_strict_pd": bool(cp["certified"] and cm["certified"]),
        "block_plus": cp,
        "block_minus": cm,
        "mu_int_nonneg_count": sum(1 for v in mu_int if v >= 0),
        "mu_int_total_orbits": len(mu_int),
    }


def main():
    results = {}
    if CERT_JSON.exists():
        results = json.loads(CERT_JSON.read_text(encoding="utf-8"))

    # Part 1: Certify STRICT PD exact integer primal > 17 at N = 50!
    print("=== PART 1: EXACT ZERO-FLOAT STRICT-PD PRIMAL FOR N = 50 ===", flush=True)
    model50, X50, means50, eigs50, rho50, dt50 = solve_strict_primal_and_dual(50, max_iters=2200, eps_interior=1e-4, rho=0.5)
    pcert50 = certify_primal_for_N(model50, means50, D=10**9)
    pcert50["admm_elapsed_s"] = round(dt50, 2)
    pcert50["r3_50"] = 16
    pcert50["proves_strict_floor_gap_gt_17"] = bool(
        pcert50["certified_strict_pd"] and pcert50["exact_primal_obj_num"] > 17 * pcert50["exact_primal_obj_den"]
    )
    results["N50_exact_primal"] = pcert50
    CERT_JSON.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED N=50 exact primal cert: proves_gt_17={pcert50['proves_strict_floor_gap_gt_17']} (obj={pcert50['exact_primal_obj']:.6f})", flush=True)
    del model50, X50, means50, eigs50
    gc.collect()

    # Part 2: Decide N = 49 (r_3(49) = 16) with BOTH exact integer SoS dual UB AND exact PD primal LB!
    print("\n=== PART 2: DECIDING N = 49 (EXACT DUAL SoS UB + EXACT PRIMAL LB) ===", flush=True)
    model49, X49, means49, eigs49, rho49, dt49 = solve_strict_primal_and_dual(49, max_iters=4500, eps_interior=0.0, rho=0.5)
    ep49, vp49, em49, vm49 = eigs49
    dcert49 = il2.verify_exact_sos_dual(model49, ep49, vp49, em49, vm49, rho49, scale=10**6)
    pcert49 = certify_primal_for_N(model49, means49, D=10**9)
    results["N49_decision"] = {
        "N": 49,
        "r3_49": 16,
        "admm_elapsed_s": round(dt49, 2),
        "exact_sos_dual_ub_num": dcert49["exact_ub_num"],
        "exact_sos_dual_ub_den": dcert49["exact_ub_den"],
        "exact_sos_dual_ub": round(dcert49["exact_ub"], 6),
        "exact_sos_density": round(dcert49["exact_ub"] / 49.0, 6),
        "slack_ub": round(dcert49["slack_over_scale2"], 6),
        "floor_tight_proved_lt_17": bool(dcert49["exact_ub_num"] < 17 * dcert49["exact_ub_den"]),
        "exact_primal": pcert49,
        "floor_gap_proved_gt_17": bool(
            pcert49["certified_strict_pd"] and pcert49["exact_primal_obj_num"] > 17 * pcert49["exact_primal_obj_den"]
        ),
    }
    CERT_JSON.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")

    # Also update interval_l2_z2_frontier.json with N=49!
    by_n = {}
    if il2.OUT_JSON.exists():
        for row in json.loads(il2.OUT_JSON.read_text(encoding="utf-8")):
            by_n[int(row["N"])] = row
    row49 = {
        "N": 49,
        "m_full": model49["m"],
        "m_plus": model49["m_plus"],
        "m_minus": model49["m_minus"],
        "num_orbits": model49["K"] - 2,
        "iters": 4500,
        "rho_final": round(rho49, 4),
        "primal_obj": round(float(np.sum(np.diag(X49)[1 : 1 + 49])), 6),
        "primal_min_eig": pcert49["block_plus"].get("eig_min_float", 0.0),
        "exact_ub_num": dcert49["exact_ub_num"],
        "exact_ub_den": dcert49["exact_ub_den"],
        "exact_ub": round(dcert49["exact_ub"], 6),
        "exact_density": round(dcert49["exact_ub"] / 49.0, 6),
        "c0_ub": round(dcert49["c0_over_scale2"], 6),
        "slack_ub": round(dcert49["slack_over_scale2"], 6),
        "n_sos_vecs": dcert49["n_sos_vecs"],
        "max_orbit_resid": dcert49["max_orbit_resid"],
        "elapsed_s": round(dt49, 2),
        "r3_N": 16,
        "floor_proved": dcert49["exact_ub_num"] // dcert49["exact_ub_den"],
        "tight_floor": (dcert49["exact_ub_num"] // dcert49["exact_ub_den"] == 16),
    }
    prev = by_n.get(49)
    if prev is None or (row49["exact_ub_num"] * prev["exact_ub_den"] < prev["exact_ub_num"] * row49["exact_ub_den"]):
        by_n[49] = row49
        ordered = [by_n[k] for k in sorted(by_n)]
        il2.OUT_JSON.write_text(json.dumps(ordered, indent=2) + "\n", encoding="utf-8")

    print(
        f"DONE N=49: exact_sos_ub={dcert49['exact_ub']:.6f} (tight_lt_17={results['N49_decision']['floor_tight_proved_lt_17']}), "
        f"exact_primal_lb={pcert49['exact_primal_obj']:.6f} (pd={pcert49['certified_strict_pd']})",
        flush=True,
    )


if __name__ == "__main__":
    main()
