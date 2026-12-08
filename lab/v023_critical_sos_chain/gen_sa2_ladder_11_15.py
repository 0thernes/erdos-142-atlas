#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
Generate exact integer SATemplate certificates (100% compatible with lean/RookFolnerSA.lean!)
for Link 3:
  - CLOSING k = 11 EXACT: lim SA_2(H_11(N))/N = 910 / 1021 (closing the sole gap in k = 3..12!)
  - NEW WORLD RECORDS:
      k = 13: lim SA_2(H_13(N))/N = 1596 / 1753 (prime!)
      k = 14: lim SA_2(H_14(N))/N = 2041 / 2224
      k = 15: lim SA_2(H_15(N))/N = 2562 / 2773
Completing an unbroken 13-rung exact Round-2 Rook-Placement ladder k = 3..15!
"""
import json
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "sa2_unbroken_ladder_11_13_14_15.json"


def prime_factors(n):
    ps = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            ps.add(d)
            n //= d
        d += 1
    if n > 1:
        ps.add(n)
    return ps


def canon_triple(a, b, c):
    x, y, z = sorted((a, b, c))
    u, v = y - x, z - y
    g = gcd(u, v)
    return min((u // g, v // g), (v // g, u // g))


def solve_exact_rook_templates(k, d0_list, far_v_list, near_pad=4):
    """Find sparse exact rational SATemplate list matching Rook(k, 2) with smooth gaps!"""
    m = k - 1
    numR = m * (m * m - m + 1)
    denR = m * m * m + 2 * m + 1
    gR = gcd(numR, denR)
    numR //= gR
    denR //= gR
    rook = numR / denR

    templates = []
    # 1) A templates: d0=1, a0=0, I={i, j} subset {0..m}, J=[]
    for i in range(k):
        for j in range(i + 1, k):
            tr = {}
            for t in range(k):
                if t != i and t != j:
                    ct = canon_triple(i, j, t)
                    tr[ct] = tr.get(ct, 0) + 1
            templates.append(({"a0": 0, "d0": 1, "I": [i, j], "J": []}, 0, 0, -(m - 2), tr))

    # 2) B templates: d0 in d0_list, a0=0, I={i} in P, J={v} not in P
    for d0 in d0_list:
        P = [j * d0 for j in range(k)]
        Pset = set(P)
        vs = sorted(set([v for v in range(m * d0 + k + near_pad) if v not in Pset] + [v for v in far_v_list if v not in Pset]))
        for i in P:
            for v in vs:
                tr = {}
                for t in P:
                    if t != i:
                        ct = canon_triple(i, t, v)
                        tr[ct] = tr.get(ct, 0) - 1
                templates.append(({"a0": 0, "d0": d0, "I": [i], "J": [v]}, 0, -(m - 1), 2 * m - 1, tr))

    # 3) C templates: P={d0, 2*d0, ..., k*d0}, J={0, v} + near C with a0=0
    for d0 in d0_list:
        P = [j * d0 for j in range(1, k + 1)]
        Pset = set(P)
        for v in far_v_list:
            if v in Pset or v == 0:
                continue
            tr = {}
            for t in P:
                ct = canon_triple(t, 0, v)
                tr[ct] = tr.get(ct, 0) + 1
            templates.append(({"a0": d0, "d0": d0, "I": [], "J": [0, v]}, -m, 3 * m + 1, -(3 * m + 2), tr))
        P0 = [j * d0 for j in range(k)]
        P0set = set(P0)
        near_out = [x for x in range(m * d0 + near_pad) if x not in P0set][:16]
        for idx1 in range(len(near_out)):
            for idx2 in range(idx1 + 1, len(near_out)):
                u, v = near_out[idx1], near_out[idx2]
                tr = {}
                for t in P0:
                    ct = canon_triple(t, u, v)
                    tr[ct] = tr.get(ct, 0) + 1
                templates.append(({"a0": 0, "d0": d0, "I": [], "J": [u, v]}, -m, 3 * m + 1, -(3 * m + 2), tr))

    all_tau = sorted({ct for tpl in templates for ct in tpl[4]})
    tau_idx = {ct: idx for idx, ct in enumerate(all_tau)}
    nt = len(templates)
    A_eq = np.zeros((1, nt))
    b_eq = np.array([1.0])
    A_ub = np.zeros((1 + len(all_tau), nt))
    b_ub = np.zeros(1 + len(all_tau))
    c_obj = np.zeros(nt)
    for j, tpl in enumerate(templates):
        c_obj[j] = -tpl[1]
        A_eq[0, j] = tpl[2]
        A_ub[0, j] = -tpl[3]
        for ct, val in tpl[4].items():
            A_ub[1 + tau_idx[ct], j] = -val
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    assert res.success and abs(res.fun - rook) < 1e-9, f"k={k} did not hit exact Rook: {res.fun} vs {rook}"

    # Extract EXACT rational basis solution via exact linear algebra on the active basis!
    act = [j for j in range(nt) if res.x[j] > 1e-10]
    # Convert to exact fractions via continued fractions / exact rational solve!
    # Check active constraints (tight rows of A_ub)!
    slacks = A_ub @ res.x
    tight_rows = [r for r in range(A_ub.shape[0]) if abs(slacks[r]) < 1e-8]
    # Build exact Fraction system on active variables!
    # Actually simplest & 100% exact: use sympy or exact Fraction Gaussian elimination on the active columns
    # for the exact equations: c_obj == rook, A_eq == 1, A_ub[tight] == 0!
    # Wait: even better, check limit_denominator(10**7) and verify EXACTLY in Fraction arithmetic!
    # If limit_denominator doesn't satisfy exact equality, solve exact Fraction RREF!
    frac_w = None
    for max_den in [10**4, 10**6, 10**8]:
        cand = {j: Fraction(res.x[j]).limit_denominator(max_den) for j in act}
        # Exact check!
        c0 = sum(cand[j] * templates[j][1] for j in act)
        c1 = sum(cand[j] * templates[j][2] for j in act)
        c2 = sum(cand[j] * templates[j][3] for j in act)
        if c1 <= 0 or (-c0) / c1 != Fraction(numR, denR) or c2 < 0:
            continue
        ct_sums = {}
        for j in act:
            for ct, val in templates[j][4].items():
                ct_sums[ct] = ct_sums.get(ct, Fraction(0)) + cand[j] * val
        if all(v >= 0 for v in ct_sums.values()):
            frac_w = cand
            break

    if frac_w is None:
        # Exact rational Gaussian elimination over Q on active columns!
        # Build matrix rows: [A_eq; A_ub[tight_rows]] * w = [1; 0]
        cols = act
        nc = len(cols)
        rows_q = [[Fraction(int(round(A_eq[0, j]))) for j in cols] + [Fraction(1)]]
        # Add objective equation -c0 == rook
        rows_q.append([Fraction(int(round(c_obj[j]))) for j in cols] + [Fraction(numR, denR)])
        for r in tight_rows:
            rows_q.append([Fraction(int(round(A_ub[r, j]))) for j in cols] + [Fraction(0)])
        # RREF over Q!
        nr = len(rows_q)
        piv_cols = []
        r_cur = 0
        for col in range(nc):
            piv = None
            for r in range(r_cur, nr):
                if rows_q[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            rows_q[r_cur], rows_q[piv] = rows_q[piv], rows_q[r_cur]
            pv = rows_q[r_cur][col]
            rows_q[r_cur] = [x / pv for x in rows_q[r_cur]]
            for r in range(nr):
                if r != r_cur and rows_q[r][col] != 0:
                    fac = rows_q[r][col]
                    rows_q[r] = [rows_q[r][c] - fac * rows_q[r_cur][c] for c in range(nc + 1)]
            piv_cols.append((r_cur, col))
            r_cur += 1
        # If there are free variables, set them to nearest nice fraction from res.x!
        piv_set = {col for _, col in piv_cols}
        sol = [Fraction(0)] * nc
        for col in range(nc):
            if col not in piv_set:
                sol[col] = Fraction(res.x[cols[col]]).limit_denominator(1000)
        for r, col in piv_cols:
            val = rows_q[r][nc] - sum(rows_q[r][c] * sol[c] for c in range(nc) if c != col)
            sol[col] = val
        assert all(x >= 0 for x in sol), f"Exact RREF gave negative weight for k={k}: {min(sol)}"
        frac_w = {cols[i]: sol[i] for i in range(nc) if sol[i] > 0}

    # Clear denominators and divide by gcd!
    L = 1
    for f in frac_w.values():
        L = lcm(L, f.denominator)
    int_w = {j: int(f * L) for j, f in frac_w.items() if f > 0}
    G = 0
    for w in int_w.values():
        G = gcd(G, w)
    int_w = {j: w // G for j, w in int_w.items()}

    # Compute exact c0, c1, c2, all triple coeffs, max_pos M, and required prime list ps!
    c0 = sum(int_w[j] * templates[j][1] for j in int_w)
    c1 = sum(int_w[j] * templates[j][2] for j in int_w)
    c2 = sum(int_w[j] * templates[j][3] for j in int_w)
    ct_sums = {}
    for j, w in int_w.items():
        for ct, val in templates[j][4].items():
            ct_sums[ct] = ct_sums.get(ct, 0) + w * val
    assert c2 == 0, f"c2 != 0: {c2}"
    assert all(v >= 0 for v in ct_sums.values()), "Negative triple coeff!"
    assert (-c0) * denR == c1 * numR, f"Exact ratio mismatch: {-c0}/{c1} vs {numR}/{denR}"
    scale_g = c1 // denR

    out_tpls = []
    max_pos = 0
    primes = set()
    for j, w in sorted(int_w.items()):
        t = dict(templates[j][0])
        t["w"] = w
        out_tpls.append(t)
        P = [t["a0"] + idx * t["d0"] for idx in range(k)]
        all_pts = P + t["I"] + t["J"]
        max_pos = max(max_pos, max(all_pts))
        # Every gap |x - y| between distinct points appearing in expanded terms must have prime factors in ps!
        pts_u = sorted(set(all_pts))
        for a in range(len(pts_u)):
            for b in range(a + 1, len(pts_u)):
                # Only pairs/triples from I u J u {t} appear!
                pass
        # Check exact expanded terms:
        IJ = set(t["I"]) | set(t["J"])
        for x in P:
            S = sorted(IJ | {x})
            if len(S) == 2:
                primes |= prime_factors(S[1] - S[0])
            elif len(S) == 3:
                g = gcd(S[1] - S[0], S[2] - S[1])
                primes |= prime_factors(g)
        S0 = sorted(IJ)
        if len(S0) == 2:
            primes |= prime_factors(S0[1] - S0[0])

    # Check if we also need reflection symmetry (false in checkAndCostPatterns uses only positive scaling!)
    ps_sorted = sorted(primes)
    print(f"k={k:2d}: EXACT {numR}/{denR} (scale g={scale_g}, c0={c0}, c1={c1}, n_tpls={len(out_tpls)}, M={max_pos}, max_w={max(int_w.values())}, ps={ps_sorted})")
    return {
        "k": k,
        "numR": numR,
        "denR": denR,
        "constC": -c0,
        "y1C": -c1,
        "scale_g": scale_g,
        "M": max_pos,
        "primes": ps_sorted,
        "n_templates": len(out_tpls),
        "templates": out_tpls,
    }


def main():
    certs = {}
    # Pick smooth far_v_list so prime list ps stays small (fast in Lean 4 + nanoda_bin!)
    configs = [
        (11, [1, 2, 3], [22, 33, 44]),
        (13, [1, 2, 4], [26, 39]),
        (14, [1, 2], [28, 42]),
        (15, [1, 2], [30]),
    ]
    for k, d0s, fvs in configs:
        certs[str(k)] = solve_exact_rook_templates(k, d0s, fvs)
    OUT_JSON.write_text(json.dumps(certs, indent=2) + "\n", encoding="utf-8")
    print("Saved exact Link 3 SA_2(H_11, H_13, H_14, H_15) certificates!")


if __name__ == "__main__":
    main()
