#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
Generate compact pure-integer Lasserre3Theory.DualCert data for ALL 6 exact-floor primes
p in {5, 7, 11, 13, 17, 19} (certified for BOTH pure unconstrained CyclicLasserre L_3
and nonnegative CyclicLasserrePos L_3^+) AND the p = 23 DC-block B_0 (79x79) exact
integer Cholesky+Gershgorin PSD certificate!
"""
import json
import math
import sys
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[2]
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "lab" / "lasserre3_agl"))
from l3_agl_solver import build_basis_and_orbits, has_3ap_mod, canon_agl
from certify_l3_separation import solve_pure_vs_pos, build_exact_int_orbit_tables, exact_int_sos_row_B0


def mask_of(seq):
    m = 0
    for x in seq:
        m |= (1 << x)
    return m


def find_3ap_witness(U, p, inv2):
    s = set(U)
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            a, c = U[i], U[j]
            b = ((a + c) * inv2) % p
            if b in s and b != a and b != c:
                return (a, b, c)
    return None


def find_agl_witness(U, target_mask, p):
    for a in range(1, p):
        for b in range(p):
            img = 0
            for x in U:
                img |= (1 << ((a * x + b) % p))
            if img == target_mask:
                return (a, b)
    raise RuntimeError(f"No AGL witness for U={U} -> mask={target_mask} mod {p}")


def auto_corr(p, f, g):
    return [sum(f[t] * g[(t + d) % p] for t in range(p)) for d in range(p)]


def exact_b1_row_theory(p, m, n_orbs, pair_t_oid, rcc, rcs, rsc, rss, av, bv):
    """EXACT replica of Lasserre3Theory.evalB1Direct / addRowB1!"""
    row = [0] * n_orbs
    for i in range(m):
        ai, bi = av[i], bv[i]
        if ai == 0 and bi == 0:
            continue
        for j in range(i, m):
            aj, bj = av[j], bv[j]
            if aj == 0 and bj == 0:
                continue
            mult = 1 if i == j else 2
            c_cc = ai * aj
            c_cs = ai * bj
            c_sc = bi * aj
            c_ss = bi * bj
            for t, oid in pair_t_oid[(i, j)]:
                corr = c_cc * rcc[t] + c_cs * rcs[t] + c_sc * rsc[t] + c_ss * rss[t]
                row[oid] += mult * corr
    return row


def solve_compact_dual_for_prime(p, target_r3, cos_scale=1000, vec_scale=500):
    data, y_star, obj_f, min_eig, active = solve_pure_vs_pos(p, level=3, nonneg_all=False, tol=1e-8, max_iters=300)
    data2, pair_t_oid = build_exact_int_orbit_tables(p, level=3)
    m = data["m"]
    n_orbs = data["n_orbs"]
    orb_sz = [len(o) for o in data["id_to_orbit"]]

    cos_int = [int(round(cos_scale * math.cos(2.0 * math.pi * t / p))) for t in range(p)]
    sin_int = [int(round(cos_scale * math.sin(2.0 * math.pi * t / p))) for t in range(p)]
    rcc = auto_corr(p, cos_int, cos_int)
    rcs = auto_corr(p, cos_int, sin_int)
    rsc = auto_corr(p, sin_int, cos_int)
    rss = auto_corr(p, sin_int, sin_int)

    # Also build exact B0 & B1 integer candidates from active cuts!
    # Notice: Lasserre3Theory.evalB1Direct evaluates ONE real polynomial
    #   f(i, t) = av[i] * cosTab[t] + bv[i] * sinTab[t]
    # So for a complex eigenvector z = x + i y of B1 (where B1[i,j] uses omega^t = cos + i sin):
    #   Re(z^* omega^t) = x cos + y sin  =>  (av=x, bv=y)
    #   Im(z^* omega^t) = -y cos + x sin =>  (av=-y, bv=x)
    # Adding BOTH (x, y) and (-y, x) cancels 2*omega EXACTLY!
    cands = []
    cand_rows = []
    sp = math.sqrt(p)

    for _, kind, vec in active:
        if kind == "B0":
            u = np.zeros(m + 1)
            u[0] = vec[0] * sp
            u[1:] = vec[1:]
            mx = max(np.max(np.abs(u)), 1e-12)
            vi = [int(round(x / mx * vec_scale)) for x in u]
            row = exact_int_sos_row_B0(data, pair_t_oid, vi)
            cands.append(("B0", vi))
            cand_rows.append(row)
        else:
            # Match Re(z_i^* z_j omega^{+t}) = (x_i x_j + y_i y_j) cos(t) - (x_i y_j - y_i x_j) sin(t)
            # Using f(i, m) = a_i cos(m) + b_i sin(m), pairing (x, -y) and (y, x) gives exact match!
            x = np.real(vec)
            y = np.imag(vec)
            mx = max(np.max(np.abs(x)), np.max(np.abs(y)), 1e-12)
            xi = [int(round(v / mx * vec_scale)) for v in x]
            yi = [int(round(v / mx * vec_scale)) for v in y]
            ny = [-v for v in yi]
            r1 = exact_b1_row_theory(p, m, n_orbs, pair_t_oid, rcc, rcs, rsc, rss, xi, ny)
            r2 = exact_b1_row_theory(p, m, n_orbs, pair_t_oid, rcc, rcs, rsc, rss, yi, xi)
            cands.append(("B1_pair", (xi, yi)))
            cand_rows.append([r1[o] + r2[o] for o in range(n_orbs)])

    # Add trivial B0 diagonal anchors (needed if slack orbits want positivity)
    for j in range(m):
        vi = [0] * (m + 1)
        vi[1 + j] = vec_scale
        cands.append(("B0", vi))
        cand_rows.append(exact_int_sos_row_B0(data, pair_t_oid, vi))

    # Solve unconstrained L_3 dual LP (minimizing exact upper bound with abs slack on |U|>=4)!
    V = np.array(cand_rows, dtype=np.float64)
    nc = len(cands)
    n_rem = n_orbs - 2
    n_var = nc + 2 * n_rem
    # Scale each candidate column to O(1) for HiGHS numerical stability!
    col_scales = np.maximum(np.max(np.abs(V), axis=1), 1.0)
    Vn = V / col_scales[:, None]

    c_lp = np.zeros(n_var)
    c_lp[:nc] = Vn[:, 0]
    for k in range(n_rem):
        o = k + 2
        c_lp[nc + k] = 1.0  # positive part
        if orb_sz[o] >= 4:
            c_lp[nc + n_rem + k] = 1.0  # negative part also penalized (pure unconstrained L_3!)
    A_eq = np.zeros((1 + n_rem, n_var))
    b_eq = np.zeros(1 + n_rem)
    A_eq[0, :nc] = -Vn[:, 1]
    b_eq[0] = float(p)
    for k in range(n_rem):
        o = k + 2
        A_eq[1 + k, :nc] = Vn[:, o]
        A_eq[1 + k, nc + k] = -1.0
        A_eq[1 + k, nc + n_rem + k] = 1.0

    res = linprog(c_lp, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    assert res.success, f"LP failed for p={p}: {res.message}"

    # Recover unscaled weights and scale to clean positive integers!
    raw_w = res.x[:nc] / col_scales
    act_j = [j for j in range(nc) if raw_w[j] > 1e-18 * max(raw_w)]
    min_w = min(raw_w[j] for j in act_j)
    # Scale relative to min active weight so both B0 and B1 get >= 10^5 precision!
    W_base = 10**6 / min_w
    w_int = {j: max(1, int(round(raw_w[j] * W_base))) for j in act_j}

    # Expand B1_pair into two .b1 terms with equal weight!
    terms = []
    tot = [0] * n_orbs
    for j in sorted(w_int.keys()):
        wj = w_int[j]
        kind, payload = cands[j]
        if kind == "B0":
            terms.append({"kind": "B0", "w": wj, "v0": payload[0], "u": payload[1:]})
            row = exact_int_sos_row_B0(data, pair_t_oid, payload)
            for o in range(n_orbs):
                tot[o] += wj * row[o]
        else:
            xi, yi = payload
            ny = [-v for v in yi]
            terms.append({"kind": "B1", "w": wj, "a": xi, "b": ny})
            terms.append({"kind": "B1", "w": wj, "a": yi, "b": xi})
            r1 = exact_b1_row_theory(p, m, n_orbs, pair_t_oid, rcc, rcs, rsc, rss, xi, ny)
            r2 = exact_b1_row_theory(p, m, n_orbs, pair_t_oid, rcc, rcs, rsc, rss, yi, xi)
            for o in range(n_orbs):
                tot[o] += wj * (r1[o] + r2[o])

    B_den = -tot[1]
    assert B_den > 0
    abs_slack = 0
    pos_slack = 0
    for o in range(2, n_orbs):
        if tot[o] > 0:
            pos_slack += tot[o]
        if orb_sz[o] <= 3:
            if tot[o] > 0:
                abs_slack += tot[o]
        else:
            abs_slack += abs(tot[o])

    A_uncon = tot[0] + abs_slack
    A_pos = tot[0] + pos_slack
    # Find clean denominator ubDen = 10000 with num = ceil(p * A_uncon * ubDen / B_den)
    ubDen = 10000
    num_uncon = (p * A_uncon * ubDen + B_den - 1) // B_den
    num_pos = (p * A_pos * ubDen + B_den - 1) // B_den
    assert p * A_uncon * ubDen <= num_uncon * B_den
    assert num_uncon < (target_r3 + 1) * ubDen, f"p={p}: num_uncon={num_uncon} >= {(target_r3+1)*ubDen}"

    print(f"p={p:2d} (r_3={target_r3}): PURE L_3 <= {num_uncon}/{ubDen} ({num_uncon/ubDen:.4f}) | L_3^+ <= {num_pos}/{ubDen} | m={m} nO={n_orbs} terms={len(terms)}")

    # Build Lean witnesses
    inv_tab = [0] + [pow(a, -1, p) for a in range(1, p)]
    inv2 = inv_tab[2]
    reps = data["reps"]
    id_to_orbit = data["id_to_orbit"]
    o2id = {o: idx for idx, o in enumerate(id_to_orbit)}
    orb_masks = [mask_of(o) for o in id_to_orbit]
    rep_masks = [mask_of(r) for r in reps]
    rep_wits = []
    for r in reps:
        oid = o2id[canon_agl(r, p, inv_tab)]
        a, b = find_agl_witness(r, orb_masks[oid], p)
        rep_wits.append((a, b, oid))
    pair_wits = []
    for i in range(m):
        ri = set(reps[i])
        row_j = []
        for j in range(i, m):
            rj = reps[j]
            row_t = []
            for t in range(p):
                U = tuple(sorted(ri.union((x + t) % p for x in rj)))
                w3 = find_3ap_witness(U, p, inv2)
                if w3 is not None:
                    row_t.append(["ap3", w3[0], w3[1], w3[2]])
                else:
                    oid = o2id[canon_agl(U, p, inv_tab)]
                    a, b = find_agl_witness(U, orb_masks[oid], p)
                    row_t.append(["orb", a, b, oid])
            row_j.append(row_t)
        pair_wits.append(row_j)

    return {
        "p": p,
        "r3": target_r3,
        "m": m,
        "n_orbs": n_orbs,
        "orb_sz": orb_sz,
        "ubDen": ubDen,
        "num_uncon": int(num_uncon),
        "num_pos": int(num_pos),
        "inv_tab": inv_tab,
        "reps": rep_masks,
        "orb_masks": orb_masks,
        "rep_wits": rep_wits,
        "pair_wits": pair_wits,
        "cos_int": cos_int,
        "sin_int": sin_int,
        "terms": terms,
    }


def build_p23_B0_cert():
    p = 23
    summ = json.loads((OUT_DIR / "l3_p23_primal_summary.json").read_text(encoding="utf-8"))
    mu_int = summ["mu_int"]
    D = summ["D"]
    assert D == 10000000 and 23 * mu_int[1] == 60101806

    # Build exact integer 79x79 DC block B0_int (without sqrt(23): use scaling w0 = 1, w_a = 1 on (1, sum_s x_{Ra+s})!)
    # Wait: the unscaled DC basis vector is f_0 = 1, f_a = sum_{s=0}^{22} x_{Ra + s} (a = 1..78)!
    # Its Gram matrix under mu_23 is:
    #   G0[0, 0] = D
    #   G0[0, a] = G0[a, 0] = 23 * mu[orb(Ra)]
    #   G0[a, b] = 23 * sum_{s=0}^{22} mu[orb(Ra U (Rb + s))]  (100% EXACT INTEGER!!)
    sys.path.insert(0, str(OUT_DIR))
    import gen_l3_cyclic_certs as gc
    mod = gc.build_affine_model(23)
    nR = mod["nR"]
    assert nR == 79
    G0 = np.zeros((nR, nR), dtype=np.int64)
    G0[0, 0] = mu_int[0]
    for a in range(1, nR):
        G0[0, a] = G0[a, 0] = p * mu_int[mod["rep_orbs"][a]]
    for a, b, orbs_ab in mod["pair_orbs"]:
        s = sum(mu_int[o] for _, o in orbs_ab) * p
        G0[a, b] = s
        G0[b, a] = s

    # Scale with diagonal weights W = [25, 1, 1, ..., 1] and S = 20000 (or exact diagonal-balancing)
    w = np.array([1] * nR, dtype=np.int64)
    Gw = G0.copy()
    eigs = np.linalg.eigvalsh(Gw.astype(np.float64))
    min_eig = float(eigs[0])
    assert min_eig > 100.0, f"B0 min eig too small: {min_eig}"
    eps = 0.5 * min_eig
    L = np.linalg.cholesky(Gw.astype(np.float64) - eps * np.eye(nR))
    S = 50000
    Q = np.rint(S * L.T).astype(np.int64)
    # Exact Python big-int SDD verification!
    S2 = S * S
    min_margin = None
    for i in range(nR):
        rii = S2 * int(Gw[i, i]) - sum(int(Q[k, i]) * int(Q[k, i]) for k in range(i + 1))
        off = 0
        for j in range(nR):
            if j == i:
                continue
            lim = min(i, j) + 1
            rij = S2 * int(Gw[i, j]) - sum(int(Q[k, i]) * int(Q[k, j]) for k in range(lim))
            off += abs(rij)
        m_i = rii - off
        if min_margin is None or m_i < min_margin:
            min_margin = m_i
    assert min_margin > 0, f"B0 SDD margin failed: {min_margin} (min_eig={min_eig})"
    print(f"p=23 B0 (79x79) EXACT INTEGER CHOLESKY+SDD CERTIFIED: min_eig={min_eig:.2f}, S={S}, min_margin={min_margin}")
    return {
        "p": 23,
        "D": D,
        "obj_num": 60101806,
        "nR": nR,
        "mu_int": mu_int,
        "S": S,
        "w": [int(x) for x in w],
        "G0": [[int(G0[i, j]) for j in range(nR)] for i in range(nR)],
        "Q_cols": [[int(Q[k, j]) for k in range(j + 1)] for j in range(nR)],
        "min_margin": int(min_margin),
    }


def main():
    duals = {}
    for p, r3 in [(5, 2), (7, 3), (11, 4), (13, 4), (17, 5), (19, 6)]:
        duals[str(p)] = solve_compact_dual_for_prime(p, r3)
    p23_b0 = build_p23_B0_cert()
    out = {"duals": duals, "p23_B0": p23_b0}
    # Write compact json
    (OUT_DIR / "l3_phase_lean_bundle.json").write_text(json.dumps(out), encoding="utf-8")
    print("Saved lab/v023_critical_sos_chain/l3_phase_lean_bundle.json successfully!")


if __name__ == "__main__":
    main()
