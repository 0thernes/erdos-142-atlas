#!/usr/bin/env python3
"""
Exact Zero-Float Strict-PD Integer Primal Certifier for L_2(H_3(50)) > 17 > 16 = r_3(50)
via Z_2-ADMM (4500 iters) + Optimal Interior Bernoulli Blend (p = 0.11) + Exact Integer
Sylvester-Gershgorin Congruence (G_+ = R_+ M_+ R_+^T, G_- = R_- M_- R_-^T strictly DD).

Zero floating-point trust in the final mathematical proof:
  1. mu_int in Z^K satisfies mu_int[0] = 0 (all 3-APs = 0) and mu_int[1] = D = 10^10.
  2. M_int[r, c] = mu_int[orb_grid[r, c]] is exact Z_2-symmetric set-valued moment matrix.
  3. Q_int^T M_int Q_int = block_diag(M_+, M_-) with Q_int in Z^{1276 x 1276} invertible
     (verified cross block Qp_int^T M_int Qm_int == 0 identically).
  4. R_+ M_+ R_+^T and R_- M_- R_-^T are verified STRICTLY DIAGONALLY DOMINANT with
     strictly positive diagonal in EXACT arbitrary-precision Python integers (radix-2^15 split).
  5. Exact integer sum_{i=0}^{49} mu_int[{i}] > 17 * D proves L_2(H_3(50)) > 17 > 16 = r_3(50)!
"""
import json
import os
import sys
import time
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "10")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "10")
os.environ.setdefault("MKL_NUM_THREADS", "10")

import numpy as np

DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(DIR))
import certify_q8_n49_n50 as q8  # noqa: E402

CERT_JSON = DIR / "q8_n49_n50_exact_cert.json"


def main():
    N = 50
    t0 = time.perf_counter()
    print("=== N = 50: HIGH-PRECISION Z_2-ADMM (4500 iters) + p=0.11 BLEND + SYLVESTER-GERSHGORIN ===", flush=True)
    model, X, means, _, _, dt_admm = q8.solve_strict_primal_and_dual(N, max_iters=4500, eps_interior=0.0, rho=0.5)
    Qp, Qm = model["Qp"], model["Qm"]

    def eval_m(mvec):
        M = mvec[model["orb_grid"]]
        ep = np.linalg.eigvalsh(0.5 * (Qp.T @ M @ Qp + (Qp.T @ M @ Qp).T))
        em = np.linalg.eigvalsh(0.5 * (Qm.T @ M @ Qm + (Qm.T @ M @ Qm).T))
        return float(min(ep[0], em[0])), float(np.sum(np.diag(M)[1 : 1 + N]))

    p_safe = 0.11
    means_safe = q8.build_safe_interior_means(model, p_safe)
    se, sobj = eval_m(means_safe)
    e0, obj0 = eval_m(means)
    print(f"  [N=50] Safe Bernoulli p={p_safe}: obj={sobj:.2f}, min_eig={se:.4e}", flush=True)
    print(f"  [N=50] Raw ADMM (4500it): obj={obj0:.6f}, min_eig={e0:.4e}", flush=True)

    # Pick smallest tau making blended min_eig >= 1.5e-5 (plenty for Sylvester-Gershgorin at D=10^10!)
    chosen_tau = 0.0
    blended = means
    if e0 < 1.5e-5:
        for tau in [0.002, 0.004, 0.006, 0.008, 0.010, 0.012, 0.014, 0.016, 0.018, 0.020, 0.025]:
            mb = (1.0 - tau) * means + tau * means_safe
            eb, objb = eval_m(mb)
            print(f"    blend tau={tau:.4f} -> obj={objb:.6f}, min_eig={eb:.4e}", flush=True)
            if eb >= 1.5e-5:
                chosen_tau = tau
                blended = mb
                break

    D = 10**10
    mu_int = [int(round(float(v) * D)) for v in blended]
    mu_int[0] = 0
    mu_int[1] = D
    orb = model["orb_grid"]
    obj_num = sum(mu_int[int(orb[1 + i, 1 + i])] for i in range(N))
    print(f"  [N=50 exact int] tau={chosen_tau}, obj = {obj_num}/{D} = {obj_num/D:.8f}", flush=True)

    Mp, Mm = q8.build_exact_int_z2_blocks(model, mu_int)
    cp = q8.certify_block_sylvester_gershgorin(Mp, "N50_plus")
    cm = q8.certify_block_sylvester_gershgorin(Mm, "N50_minus")
    certified = bool(cp["certified"] and cm["certified"])
    proves_gt_17 = bool(certified and obj_num > 17 * D)
    print(
        f"  [N=50 SYLVESTER-GERSHGORIN] certified={certified}, proves_gt_17={proves_gt_17}, "
        f"obj={obj_num/D:.8f}, plus_ratio={cp.get('worst_off_over_diag')}, minus_ratio={cm.get('worst_off_over_diag')}",
        flush=True,
    )

    results = json.loads(CERT_JSON.read_text(encoding="utf-8")) if CERT_JSON.exists() else {}
    results["N50_exact_primal"] = {
        "N": 50,
        "r3_50": 16,
        "method": "Z2-ADMM (4500 iters) + optimal p=0.11 Bernoulli interior blend + exact arbitrary-precision integer Sylvester-Gershgorin congruence",
        "D": D,
        "safe_bern_p": p_safe,
        "blend_tau": chosen_tau,
        "exact_primal_obj_num": obj_num,
        "exact_primal_obj_den": D,
        "exact_primal_obj": obj_num / D,
        "certified_strict_pd": certified,
        "proves_strict_floor_gap_gt_17": proves_gt_17,
        "block_plus": cp,
        "block_minus": cm,
        "admm_elapsed_s": round(dt_admm, 2),
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    CERT_JSON.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {CERT_JSON}", flush=True)
    assert proves_gt_17, f"Expected strictly PD primal > 17 at N = 50, got {obj_num/D:.6f} (pd={certified})!"


if __name__ == "__main__":
    main()
