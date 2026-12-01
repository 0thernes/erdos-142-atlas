# SPDX-License-Identifier: Apache-2.0
"""Independent Lasserre order-2 (degree-4 Boolean moment) bound for 3-AP-free sets in [n].
Same model as lab/astra_lasserre2 (ALS2A), coded from scratch with cvxpy.
Numerical observation only; rational certificates: see lab/astra_lasserre2/check.py."""
import itertools, sys, cvxpy as cp, numpy as np
def has_ap(S):
    s=sorted(S); ss=set(s)
    return any((2*b-a) in ss for a,b in itertools.combinations(s,2) if 2*b-a>b)
def L2(n, solver="CLARABEL"):
    idx=[()]+[(i,) for i in range(n)]+list(itertools.combinations(range(n),2))
    var={}
    def key(S):
        S=tuple(sorted(set(S)))
        if len(S)>=3 and has_ap(S): return None
        if S not in var: var[S]=len(var)
        return var[S]
    K=[[key(a+b) for b in idx] for a in idx]
    y=cp.Variable(len(var)); m=len(idx)
    import scipy.sparse as sp
    r,c=[],[]
    for i in range(m):
        for j in range(m):
            k=K[i][j]
            if k is not None: r.append(i*m+j); c.append(k)
    A=sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(m*m,len(var)))
    M=cp.reshape(A@y,(m,m),order="C")
    M=(M+M.T)/2
    cons=[M>>0, y[var[()]]==1]
    obj=cp.Maximize(sum(y[var[(i,)]] for i in range(n)))
    p=cp.Problem(obj,cons); p.solve(solver=solver)
    return p.value, m
if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        v,m=L2(n); print(f"n={n} order={m} L2={v:.6f} L2/n={v/n:.6f} {'<1/2' if v<n/2-1e-4 else '>=1/2 (numerically)'}",flush=True)
