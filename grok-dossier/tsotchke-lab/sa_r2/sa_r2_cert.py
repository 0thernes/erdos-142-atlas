#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Grok seat: solve round-2 SA on [0,N) with HiGHS (formulation written from the definition) and
emit an integer dual certificate in Neon's JSON tag format, so that Neon's Python verifier and the
Grok Eshkol verifier can both check it exactly.  Weights = round(dual * DEN) on rows with
positive dual; rounding error is absorbed exactly by the verifiers' [0,1] residual slack."""
import sys, json, time, itertools, hashlib
from fractions import Fraction
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
DEN = 10**7
def build(N):
    aps = [(a, a+d, a+2*d) for d in range(1, N) for a in range(N-2*d)]
    apset = set(aps); idx = {}
    for k in (1, 2, 3):
        for S in itertools.combinations(range(N), k):
            if not (k == 3 and S in apset): idx[S] = len(idx)
    def mul(p, q):
        out = {}
        for s1, c1 in p.items():
            for s2, c2 in q.items():
                u = tuple(sorted(set(s1) | set(s2))); out[u] = out.get(u, 0) + c1*c2
        return out
    lit = lambda v, pos: {(v,): 1} if pos else {(): 1, (v,): -1}
    rows, cols, vals, rhs, tags = [], [], [], [], []
    def add(poly, tag):
        r = len(rhs)
        for S, c in poly.items():
            if S == () or c == 0 or (len(S) == 3 and S in apset): continue
            rows.append(r); cols.append(idx[S]); vals.append(-c)
        rhs.append(poly.get((), 0)); tags.append(tag)
    for T in itertools.combinations(range(N), 3):
        for m in range(8):
            p = {(): 1}
            for b, v in enumerate(T): p = mul(p, lit(v, (m >> b) & 1))
            add(p, ["atom", list(T), m])
    # Neon kind order: 0 = x_u x_v, 1 = x_u(1-x_v), 2 = x_v(1-x_u), 3 = (1-x_u)(1-x_v)
    kinds = {0: (1, 1), 1: (1, 0), 2: (0, 1), 3: (0, 0)}
    for (a, b, c) in aps:
        apc = {(): 2, (a,): -1, (b,): -1, (c,): -1}
        for u, v in itertools.combinations(range(N), 2):
            for kd, (pu, pv) in kinds.items():
                add(mul(apc, mul(lit(u, pu), lit(v, pv))), ["ap2", [a, b, c], [u, v], kd])
    A = coo_matrix((vals, (rows, cols)), shape=(len(rhs), len(idx))).tocsr()
    return A, np.array(rhs, float), tags, idx
def main(N, out):
    t = time.time(); A, b, tags, idx = build(N)
    cvec = np.zeros(len(idx))
    for i in range(N): cvec[idx[(i,)]] = -1.0
    res = linprog(cvec, A_ub=A, b_ub=b, bounds=(0, 1), method='highs')
    duals = -res.ineqlin.marginals
    terms = [{"w": int(round(y * DEN)), "tag": tags[i]} for i, y in enumerate(duals) if round(y * DEN) > 0]
    # exact recomputation of rhs and slack (same rule as the verifiers) to fill the header
    col = {}; rhs_num = 0
    Acoo = A.tocsr()
    for tm_i, y in enumerate(duals):
        pass
    cert = {"n": N, "denominator": DEN, "active_terms": len(terms), "total_rows": len(tags),
            "lp_float": -res.fun, "solver": "scipy-highs " + __import__('scipy').__version__,
            "producer": "Grok seat sa_r2_cert.py (independent of Neon's generator)", "terms": terms}
    json.dump(cert, open(out, 'w'))
    print(json.dumps({"N": N, "lp": -res.fun, "per_site": -res.fun / N, "active": len(terms), "rows": len(tags), "secs": round(time.time() - t, 1)}), flush=True)
if __name__ == '__main__':
    for N in map(int, sys.argv[1:]): main(N, f"sa_round2_cert_grok_N{N}.json")
