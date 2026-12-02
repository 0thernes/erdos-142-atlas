# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
# Own SA round-2 LP on 3-AP hypergraph of [0,N) (from definition). Variables y_S, 1<=|S|<=3, AP triples fixed 0, 0<=y<=1.
# Rows: all products of <=3 literals on triples ("atoms") and (2-xa-xb-xc)*lit_u*lit_v (ap2, all 4 sign kinds) >= 0, multilinearised.
import sys, itertools, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
def run(N):
    aps = {(a, a+d, a+2*d) for d in range(1, N) for a in range(N-2*d)}
    idx = {}
    for k in (1,2,3):
        for S in itertools.combinations(range(N), k):
            if not (k == 3 and S in aps): idx[S] = len(idx)
    def mul(p, q):
        o = {}
        for s1, c1 in p.items():
            for s2, c2 in q.items():
                u = tuple(sorted(set(s1)|set(s2))); o[u] = o.get(u,0)+c1*c2
        return o
    lit = lambda v,pos: {(v,):1} if pos else {():1,(v,):-1}
    rows=[];cols=[];vals=[];rhs=[]
    def add(poly):
        r=len(rhs)
        for S,c in poly.items():
            if S==() or c==0 or (len(S)==3 and S in aps): continue
            rows.append(r); cols.append(idx[S]); vals.append(-c)
        rhs.append(poly.get((),0))
    for T in itertools.combinations(range(N),3):
        for m in range(8):
            p={():1}
            for b,v in enumerate(T): p=mul(p,lit(v,(m>>b)&1))
            add(p)
    for (a,b,c) in sorted(aps):
        apc={():2,(a,):-1,(b,):-1,(c,):-1}
        for u,v in itertools.combinations(range(N),2):
            for pu in (0,1):
                for pv in (0,1):
                    add(mul(apc,mul(lit(u,pu),lit(v,pv))))
    A=coo_matrix((vals,(rows,cols)),shape=(len(rhs),len(idx))).tocsr()
    cvec=np.zeros(len(idx))
    for i in range(N): cvec[idx[(i,)]]=-1
    res=linprog(cvec,A_ub=A,b_ub=np.array(rhs,float),bounds=(0,1),method='highs')
    return -res.fun, len(rhs)
for N in map(int, sys.argv[1:]):
    t=time.time(); v,r=run(N); print(N, r, repr(v), round(time.time()-t,1), flush=True)
