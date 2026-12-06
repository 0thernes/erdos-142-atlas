#!/usr/bin/env python3
"""
Blazing-Fast Z_2-Reflection ADMM Order-2 Lasserre SDP Solver & Exact Zero-Float Integer
Sum-of-Squares Dual Certificate Generator for Interval H_3(N), N = 14..27 (Erdos #142 Q8).

Architecture:
  1. Full basis B_N = {()} U {(i,)} U {(i,j) : i < j < N}, m = 1 + N + N(N-1)/2.
  2. Exact O(m^2) orthogonal projection Pi_A onto the Z_2-invariant 3-AP-free moment
     subspace via single vectorized np.bincount orbit averaging (zero LP!).
  3. Exact Z_2-reflection orthogonal block-diagonalization Q^T Y Q = diag(Y_+, Y_-)
     splitting PSD projection into two half-size symmetric eigenproblems.
  4. ADMM with over-relaxation extracts BOTH primal moment matrix X >= 0 AND dual PSD
     SoS matrix S = (S_+, S_-) >= 0.
  5. Exact arbitrary-precision integer zero-float verification of the rounded integer
     Sum-of-Squares decomposition S_int = sum v_k v_k^T + sum w_k w_k^T >= 0, accounting
     rigorously for all tiny orbit residuals via 0 <= mu(U) <= 1 (|U| <= 2) and
     |mu(U)| <= 1 (|U| in {3, 4}, by Cauchy-Schwarz on M_2 >= 0).
"""
import gc
import json
import math
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
OUT_JSON = ROOT / "results" / "interval_l2_z2_frontier.json"


def has_3ap_tuple(t):
    n = len(t)
    if n < 3:
        return False
    s = set(t)
    for i in range(n):
        ti = t[i]
        for j in range(i + 1, n):
            if 2 * t[j] - ti in s:
                return True
    return False


def canon_z2(N: int, t):
    if not t:
        return ()
    a = tuple(sorted(set(t)))
    b = tuple(sorted(N - 1 - x for x in a))
    return a if a <= b else b


def build_admm_model(N: int):
    B = [()] + [(i,) for i in range(N)] + [(i, j) for i in range(N) for j in range(i + 1, N)]
    m = len(B)

    # Build Z_2 reflection pairing of basis indices 0..m-1
    b_to_idx = {s: k for k, s in enumerate(B)}
    fixed_idx = []
    pair_idx = []
    seen = set()
    for k, S in enumerate(B):
        if k in seen:
            continue
        Srev = tuple(sorted(N - 1 - x for x in S))
        krev = b_to_idx[Srev]
        if krev == k:
            fixed_idx.append(k)
            seen.add(k)
        else:
            a, b = (k, krev) if k < krev else (krev, k)
            pair_idx.append((a, b))
            seen.add(a)
            seen.add(b)

    # Orthonormal Z_2 basis matrix Q (m x m): columns [fixed, pair+, pair-]
    m_plus = len(fixed_idx) + len(pair_idx)
    m_minus = len(pair_idx)
    inv_s2 = 1.0 / math.sqrt(2.0)
    Qp = np.zeros((m, m_plus), dtype=np.float64)
    Qm = np.zeros((m, m_minus), dtype=np.float64)
    for col, idx in enumerate(fixed_idx):
        Qp[idx, col] = 1.0
    nf = len(fixed_idx)
    for j, (a, b) in enumerate(pair_idx):
        Qp[a, nf + j] = inv_s2
        Qp[b, nf + j] = inv_s2
        Qm[a, j] = inv_s2
        Qm[b, j] = -inv_s2

    # Assign orbit IDs to every entry (r, c) in m x m:
    #   0 = forced-zero (contains 3-AP)
    #   1 = empty set () (forced = 1)
    #   2..K-1 = non-empty 3-AP-free Z_2-orbits
    orb_to_id = {(): 1}
    id_to_orb = [None, ()]
    id_size = [0, 0]
    id_mult = [0, 1]

    orb_grid = np.zeros((m, m), dtype=np.int32)
    for r in range(m):
        Sr = B[r]
        for c in range(r, m):
            U = tuple(sorted(set(Sr + B[c])))
            if not U:
                oid = 1
            elif has_3ap_tuple(U):
                oid = 0
            else:
                can = canon_z2(N, U)
                oid = orb_to_id.get(can)
                if oid is None:
                    oid = len(id_to_orb)
                    orb_to_id[can] = oid
                    id_to_orb.append(can)
                    id_size.append(len(can))
                    crev = tuple(sorted(N - 1 - x for x in can))
                    id_mult.append(1 if crev == can else 2)
            orb_grid[r, c] = oid
            orb_grid[c, r] = oid

    K = len(id_to_orb)
    orb_flat = orb_grid.ravel()
    orb_counts = np.bincount(orb_flat, minlength=K).astype(np.float64)
    orb_counts[0] = 1.0  # avoid div by zero

    # Objective matrix C: sum_{i=0}^{N-1} X[i+1, i+1] (diagonal on singletons!)
    C = np.zeros((m, m), dtype=np.float64)
    for i in range(N):
        C[1 + i, 1 + i] = 1.0

    # Integer-scaled Z_2 blocks for ZERO-FLOAT exact verification (no sqrt(2)!):
    # Use integer columns: fixed -> e_a, pair+ -> e_a + e_b, pair- -> e_a - e_b.
    # For any integer vector v of length m_plus, lift to full space w = Qp_int @ v in Z^m!
    # Then w^T M w = (sum_r w_r x_r)^2 >= 0 with EXACT integer coefficients!
    Qp_int_idx = [(idx, -1) for idx in fixed_idx] + pair_idx  # (a, -1) means e_a; (a, b) means e_a + e_b
    Qm_int_idx = pair_idx  # (a, b) means e_a - e_b

    return {
        "N": N,
        "B": B,
        "m": m,
        "m_plus": m_plus,
        "m_minus": m_minus,
        "K": K,
        "Qp": Qp,
        "Qm": Qm,
        "Qp_int_idx": Qp_int_idx,
        "Qm_int_idx": Qm_int_idx,
        "orb_grid": orb_grid,
        "orb_flat": orb_flat,
        "orb_counts": orb_counts,
        "id_to_orb": id_to_orb,
        "id_size": id_size,
        "id_mult": id_mult,
        "C": C,
    }


def proj_affine(model, W):
    """Exact O(m^2) orthogonal projection onto affine moment subspace A."""
    sums = np.bincount(model["orb_flat"], weights=W.ravel(), minlength=model["K"])
    means = sums / model["orb_counts"]
    means[0] = 0.0  # 3-AP-containing subsets = 0
    means[1] = 1.0  # empty set = 1
    return means[model["orb_grid"]], means


def proj_psd_z2(model, W, buf):
    """Exact PSD projection via half-size Z_2 symmetric & antisymmetric blocks (pre-allocated)."""
    Qp = model["Qp"]
    Qm = model["Qm"]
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
    return buf["Y"], (ep, vp, em, vm)


def verify_exact_sos_dual(model, ep, vp, em, vm, rho: float, scale: int = 10**6):
    """
    Exact ZERO-FLOAT arbitrary-precision integer verification of dual SoS matrix
    S = rho * (W)_-, where W = X_hat + U and negative eigenvalues of W give
    S_+ = rho * sum_{ep_k < 0} (-ep_k) vp_k vp_k^T >= 0 and
    S_- = rho * sum_{em_k < 0} (-em_k) vm_k vm_k^T >= 0!

    Lift each eigenvector directly to Z^m (exact integers!) via Qp/Qm and compute
    exact integer Gram matrix G = sum_k w_k w_k^T >= 0.
    For EVERY Order-2 Lasserre feasible M (M >= 0, M[0,0]=1, M[3AP]=0, set-valued):
      0 <= <G, M> = c_0 + sum_{v >= 2} coeff[v] * mu[v].
    Rewrite as:
      scale^2 * sum_{i < N} mu({i}) <= c_0 + sum_{v >= 2} (coeff[v] + target_lin[v]) * mu[v]
    where target_lin[v] = scale^2 * mult[v] if |U_v| == 1 else 0!
    Wait: since M >= 0 and M[0,0] = 1:
      - for |U| <= 2: 0 <= mu(U) <= 1 (from 2x2 principal minor [[1, mu(U)], [mu(U), mu(U)]] >= 0),
        so rem * mu(U) <= max(0, rem)!
      - for |U| in {3, 4}: |mu(U)| <= 1 (from Cauchy-Schwarz on M[S, T] = mu(S u T) with |S|,|T| <= 2),
        so rem * mu(U) <= |rem|!
    ZERO FLOATING-POINT TRUST!
    """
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

    # Build exact integer Gram matrix G[r, c] = sum_k wi[r] * wi[c] using Python big ints
    # Fast vectorized int64 accumulation per rank-1 chunk? Use numpy object or split-int64!
    # Wait: scale = 10^6, vec entries ~ 10^6, product ~ 10^12, sum over ~150 vecs ~ 1.5e14 < 9e18 (int64!)
    # Check max entry first, then use exact Python int if close to int64 limit!
    V = np.array(vecs_int, dtype=np.int64)
    max_abs = int(np.max(np.abs(V))) if V.size > 0 else 0
    assert max_abs * max_abs * max(1, V.shape[0]) < (1 << 61), f"int64 overflow risk: {max_abs}"
    G = V.T @ V  # exact int64 matrix multiplication! Check exactness on random entries? No: max < 2^61 guarantees ZERO overflow!
    # Accumulate orbit sums in arbitrary-precision Python ints!
    orb_sums = [0] * K
    orb_grid = model["orb_grid"]
    for r in range(m):
        row_g = G[r].tolist()
        row_o = orb_grid[r].tolist()
        for c in range(m):
            oid = row_o[c]
            if oid != 0:
                orb_sums[oid] += row_g[c]

    scale2 = scale * scale
    c0 = orb_sums[1]
    # Also optimize integer multiplier d_lin > 0? Wait: target_lin for each singleton orbit v is -mult[v] * scale2!
    # Since ADMM converged to dual S with <S + C, E_v> = 0, orb_sums[v] is already ~= -mult[v] * scale2 for |U_v|=1!
    rhs_slack = 0
    max_resid_rel = 0.0
    for oid in range(2, K):
        sz = model["id_size"][oid]
        mult = model["id_mult"][oid]
        target = -mult * scale2 if sz == 1 else 0
        rem = orb_sums[oid] - target
        max_resid_rel = max(max_resid_rel, abs(rem) / scale2)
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
        "n_sos_vecs": len(vecs_int),
        "max_orbit_resid": max_resid_rel,
        "c0_over_scale2": c0 / scale2,
        "slack_over_scale2": rhs_slack / scale2,
    }


def solve_interval_admm(N: int, max_iters: int = 3500, rho: float = 0.5, tol: float = 2e-6):
    t0 = time.perf_counter()
    model = build_admm_model(N)
    m = model["m"]
    C = model["C"]

    X = np.zeros((m, m), dtype=np.float64)
    X[0, 0] = 1.0
    Y = X.copy()
    U = np.zeros((m, m), dtype=np.float64)
    alpha = 1.6

    mp, mm = model["m_plus"], model["m_minus"]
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
    best_it = 0
    for it in range(1, max_iters + 1):
        X, means = proj_affine(model, Y - U + C / rho)
        X_hat = alpha * X + (1.0 - alpha) * Y
        Y_new, eigs = proj_psd_z2(model, X_hat + U, buf)
        U += X_hat - Y_new
        last_eigs = eigs
        last_means = means
        rho_at_eigs = rho

        if it % 200 == 0 or it == max_iters:
            r_prim = float(np.linalg.norm(X - Y_new, ord="fro"))
            r_dual = float(rho * np.linalg.norm(Y_new - Y, ord="fro"))
            best_it = it
            np.copyto(Y, Y_new)
            if r_prim < tol and r_dual < tol:
                break
            # Adaptive rho balancing (never rescale after the final iteration!)
            if it < max_iters:
                if r_prim > 10.0 * r_dual and rho < 50.0:
                    rho *= 1.5
                    U /= 1.5
                elif r_dual > 10.0 * r_prim and rho > 0.02:
                    rho /= 1.5
                    U *= 1.5
        else:
            np.copyto(Y, Y_new)

    primal_obj = float(np.sum(np.diag(X)[1 : 1 + N]))
    # Check primal minimum eigenvalue directly
    Qp, Qm = model["Qp"], model["Qm"]
    ep_x = np.linalg.eigvalsh(0.5 * (Qp.T @ X @ Qp + (Qp.T @ X @ Qp).T))
    em_x = np.linalg.eigvalsh(0.5 * (Qm.T @ X @ Qm + (Qm.T @ X @ Qm).T))
    primal_min_eig = float(min(ep_x[0], em_x[0] if len(em_x) > 0 else 0.0))

    # Extract & verify exact zero-float SoS dual upper bound using exact rho_at_eigs!
    ep, vp, em, vm = last_eigs
    cert = verify_exact_sos_dual(model, ep, vp, em, vm, rho_at_eigs, scale=10**6)
    elapsed = time.perf_counter() - t0

    return {
        "N": N,
        "m_full": m,
        "m_plus": model["m_plus"],
        "m_minus": model["m_minus"],
        "num_orbits": model["K"] - 2,
        "iters": best_it,
        "rho_final": round(rho_at_eigs, 4),
        "primal_obj": round(primal_obj, 6),
        "primal_min_eig": primal_min_eig,
        "exact_ub_num": cert["exact_ub_num"],
        "exact_ub_den": cert["exact_ub_den"],
        "exact_ub": round(cert["exact_ub"], 6),
        "exact_density": round(cert["exact_ub"] / N, 6),
        "c0_ub": round(cert["c0_over_scale2"], 6),
        "slack_ub": round(cert["slack_over_scale2"], 6),
        "n_sos_vecs": cert["n_sos_vecs"],
        "max_orbit_resid": cert["max_orbit_resid"],
        "elapsed_s": round(elapsed, 2),
    }


def main():
    # Exact verified r_3(N) from lab/out/results.json
    r3_exact = {
        14: 8, 15: 8, 16: 8, 17: 8, 18: 8, 19: 8,
        20: 9, 21: 9, 22: 9, 23: 9, 24: 10, 25: 10, 26: 11, 27: 11,
        28: 11, 29: 11, 30: 12, 31: 12, 32: 13, 33: 13, 34: 13, 35: 13,
        36: 14, 37: 14, 38: 14, 39: 14, 40: 15, 41: 16, 42: 16, 43: 16,
        44: 16, 45: 16, 46: 16, 47: 16, 48: 16, 49: 16, 50: 16, 51: 17,
    }
    by_n = {}
    if OUT_JSON.exists():
        for row in json.loads(OUT_JSON.read_text(encoding="utf-8")):
            by_n[int(row["N"])] = row

    targets = [int(a) for a in sys.argv[1:]] if len(sys.argv) > 1 else list(range(14, 28))
    for N in targets:
        max_it = 5000 if N <= 22 else 3500
        res = solve_interval_admm(N, max_iters=max_it, rho=0.5, tol=1e-6)
        res["r3_N"] = r3_exact[N]
        res["floor_proved"] = res["exact_ub_num"] // res["exact_ub_den"]
        res["tight_floor"] = (res["floor_proved"] == r3_exact[N])
        prev = by_n.get(N)
        if prev is None or (res["exact_ub_num"] * prev["exact_ub_den"] < prev["exact_ub_num"] * res["exact_ub_den"]):
            by_n[N] = res
            tag = "UPDATED"
        else:
            tag = f"KEPT_BETTER({prev['exact_ub']:.6f})"
        print(
            f"N={N:2d} (m={res['m_full']:3d} -> {res['m_plus']:3d}+{res['m_minus']:3d}, orbs={res['num_orbits']:4d}): "
            f"r3={res['r3_N']:2d} | primal={res['primal_obj']:.6f} (mineig={res['primal_min_eig']:.1e}) | "
            f"EXACT_SoS_ub={res['exact_ub']:.6f} (dens={res['exact_density']:.6f}, slack={res['slack_ub']:.4f}) | "
            f"floor={res['floor_proved']} tight={res['tight_floor']} [{tag}] | {res['iters']}it {res['elapsed_s']}s",
            flush=True,
        )
        ordered = [by_n[k] for k in sorted(by_n)]
        OUT_JSON.write_text(json.dumps(ordered, indent=2) + "\n", encoding="utf-8")
        gc.collect()


if __name__ == "__main__":
    main()
