#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Grok seat independent MILP (HiGHS) for s_k(n): the minimum size of a maximal (saturated)
k-AP-free subset of [1,n]. Different method from Neon's Rust search.
x_i in {0,1}; sum_{j in P} x_j <= k-1 for every k-AP P; for every y and every k-AP P containing y,
z_{P,y} <= x_j (j in P minus y); x_y + sum_P z_{P,y} >= 1.  Minimise sum x."""
import sys, json, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
def s(k, n):
    aps = [[a + j*d for j in range(k)] for d in range(1, n) for a in range(n - (k-1)*d)]
    pairs = [(pi, y) for pi, P in enumerate(aps) for y in P]
    nv = n + len(pairs)
    rows = []; lo = []; hi = []
    for P in aps: rows.append({j: 1 for j in P}); lo.append(-np.inf); hi.append(k - 1)
    for zi, (pi, y) in enumerate(pairs):
        for j in aps[pi]:
            if j != y: rows.append({n + zi: 1, j: -1}); lo.append(-np.inf); hi.append(0)
    by_y = {}
    for zi, (pi, y) in enumerate(pairs): by_y.setdefault(y, []).append(n + zi)
    for y in range(n):
        r = {y: 1}
        for v in by_y.get(y, []): r[v] = 1
        rows.append(r); lo.append(1); hi.append(np.inf)
    A = lil_matrix((len(rows), nv))
    for i, r in enumerate(rows):
        for j, c in r.items(): A[i, j] = c
    c = np.zeros(nv); c[:n] = 1
    t = time.time()
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=np.r_[np.ones(n), np.zeros(len(pairs))],
               bounds=Bounds(0, 1), options={"time_limit": 600})
    S = [i + 1 for i in range(n) if res.x is not None and res.x[i] > 0.5]
    return dict(k=k, n=n, status=int(res.status), s=int(round(res.fun)) if res.x is not None else None,
                witness=S, secs=round(time.time() - t, 2))
if __name__ == "__main__":
    k = int(sys.argv[1]); a = int(sys.argv[2]); b = int(sys.argv[3])
    for n in range(a, b + 1): print(json.dumps(s(k, n)), flush=True)
