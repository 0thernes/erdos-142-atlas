# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Independent floating-point LP recomputation (scipy.optimize.linprog, HiGHS) of F(N), the optimum of the
# FULL one-round Sherali-Adams lift of the 3-AP independent-set LP on [0,N), claimed in seats/astra-full-sa.md:
#   F(N)=0,1,2,2,3,4,4,4,60/13,36/7,166/29 for N=0..10 and F(N)=4N/7 for every N>=11.
# This is a RELAXATION of r_3 (not r_3 itself). Written from the model description in that note, not from
# any other team's code. Standard library, numpy, scipy.
import sys, json, itertools
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def solve(N):
    if N == 0: return 0.0
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    pid = {p: N + k for k, p in enumerate(pairs)}
    nv = N + len(pairs)
    def Y(i, j):
        if i == j: return i
        return pid[(min(i, j), max(i, j))]
    rows = []  # each: dict var->coef, rhs ; constraint  sum coef*var <= rhs
    for (i, j) in pairs:
        v = pid[(i, j)]
        rows.append(({v: 1, i: -1}, 0))
        rows.append(({v: 1, j: -1}, 0))
        rows.append(({i: 1, j: 1, v: -1}, 1))
    aps = [(a, a + d, a + 2 * d) for d in range(1, N) for a in range(N) if a + 2 * d < N]
    for E in aps:
        rows.append(({i: 1 for i in E}, 2))
        for j in range(N):
            # x_j * (2 - sum x_i) >= 0  ->  sum_{i in E} Y_ji - 2 x_j <= 0
            r = {}
            for i in E: r[Y(j, i)] = r.get(Y(j, i), 0) + 1
            r[j] = r.get(j, 0) - 2
            rows.append((r, 0))
            # (1-x_j)(2 - sum x_i) >= 0 -> 2x_j - sum_E Y_ji + sum_E x_i <= 2
            r = {}
            r[j] = r.get(j, 0) + 2
            for i in E:
                r[Y(j, i)] = r.get(Y(j, i), 0) - 1
                r[i] = r.get(i, 0) + 1
            rows.append((r, 2))
    A = lil_matrix((len(rows), nv)); b = np.zeros(len(rows))
    for k, (r, rhs) in enumerate(rows):
        for v, c in r.items(): A[k, v] += c
        b[k] = rhs
    c = np.zeros(nv); c[:N] = -1
    res = linprog(c, A_ub=A.tocsr(), b_ub=b, bounds=(0, 1), method="highs")
    assert res.status == 0, (N, res.message)
    return -res.fun

if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 26
    exp = {0: Fraction(0), 1: Fraction(1), 2: Fraction(2), 3: Fraction(2), 4: Fraction(3), 5: Fraction(4), 6: Fraction(4), 7: Fraction(4),
           8: Fraction(60, 13), 9: Fraction(36, 7), 10: Fraction(166, 29)}
    out = {}
    ok = True
    for N in range(0, top + 1):
        v = solve(N)
        e = exp.get(N, Fraction(4 * N, 7))
        good = abs(v - float(e)) < 1e-7
        ok &= good
        out[N] = {"lp": round(v, 9), "claimed": str(e), "claimed_float": round(float(e), 9), "match": good}
        print(N, round(v, 9), str(e), "OK" if good else "MISMATCH", flush=True)
    json.dump({"all_match": ok, "results": out}, open("full_lift_lp_today.json", "w"), indent=1)
    print("ALL MATCH" if ok else "SOME MISMATCH")
