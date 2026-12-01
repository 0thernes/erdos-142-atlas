#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent primal solve of the round-2 Sherali-Adams LP on the 3-AP hypergraph of [0,N).
Written from the definition (Grok seat), not from Neon's generator.
Variables y_S for 1<=|S|<=3 (y_empty=1); y_T=0 for every 3-AP T (implied by SA level 2).
Rows: (a) for every triple T and sign mask, linearized prod of literals >= 0;
      (b) for every 3-AP (a,b,c), every pair u<v and every literal pair kind, linearized
          l_u l_v (2 - x_a - x_b - x_c) >= 0, with x_i^2 = x_i.
Objective: max sum_i y_i.  Solver: HiGHS (scipy.optimize.linprog, method='highs')."""
import sys, json, time, itertools
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def run(N):
    aps = [(a, a+d, a+2*d) for d in range(1, N) for a in range(N-2*d)]
    apset = set(aps)
    idx = {}
    for k in (1, 2, 3):
        for S in itertools.combinations(range(N), k):
            if k == 3 and S in apset: continue
            idx[S] = len(idx)
    def mul(p, q):
        out = {}
        for s1, c1 in p.items():
            for s2, c2 in q.items():
                u = tuple(sorted(set(s1) | set(s2)))
                out[u] = out.get(u, 0) + c1*c2
        return out
    lit = lambda v, pos: {(v,): 1} if pos else {(): 1, (v,): -1}
    rows, cols, vals, rhs = [], [], [], []
    r = 0
    def add(poly):  # poly(y) >= 0  ->  -sum_{S} c_S y_S <= c_empty
        nonlocal r
        for S, c in poly.items():
            if S == () or c == 0: continue
            if len(S) == 3 and S in apset: continue   # y_T = 0
            rows.append(r); cols.append(idx[S]); vals.append(-c)
        rhs.append(poly.get((), 0)); r += 1
    for T in itertools.combinations(range(N), 3):
        for m in range(8):
            p = {(): 1}
            for b, v in enumerate(T): p = mul(p, lit(v, (m >> b) & 1))
            add(p)
    for (a, b, c) in aps:
        apc = {(): 2, (a,): -1, (b,): -1, (c,): -1}
        for u, v in itertools.combinations(range(N), 2):
            for ku in (0, 1):
                for kv in (0, 1):
                    add(mul(apc, mul(lit(u, ku), lit(v, kv))))
    A = coo_matrix((vals, (rows, cols)), shape=(r, len(idx))).tocsr()
    cvec = np.zeros(len(idx))
    for i in range(N): cvec[idx[(i,)]] = -1.0
    t = time.time()
    res = linprog(cvec, A_ub=A, b_ub=np.array(rhs, float), bounds=(0, 1), method='highs')
    return dict(N=N, rows=r, vars=len(idx), status=res.status, value=-res.fun,
                per_site=-res.fun/N, secs=round(time.time()-t, 1))

if __name__ == '__main__':
    for N in map(int, sys.argv[1:]):
        print(json.dumps(run(N)), flush=True)
