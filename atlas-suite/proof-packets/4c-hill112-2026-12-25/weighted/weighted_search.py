"""Exact finite carry transition search. Numerical LP only proposes candidates.
Every accepted primal or dual certificate is independently replayed with rationals.
"""
import json,random,sys,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from pathlib import Path
from hashlib import sha256
from math import lcm
import numpy as np
from scipy.optimize import linprog
import sympy as sp
P=Path(__file__).resolve().parent
matrix=(P.parent/"Dot-4c-Hill112-Lift-2026-12-25"/"hill112.matrix").read_bytes()
PIN="151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310"
def req(x,msg):
    if not x:raise ValueError(msg)
req(sha256(matrix).hexdigest()==PIN,"matrix")
m=[tuple(map(int,r)) for r in matrix.decode("ascii").splitlines()]
C=sorted(tuple(x*col[-1]%3 for x in col[:-1]) for col in zip(*m))
def check_cap(U):
    U=set(U)
    req(len(U)==112 and all(tuple((-a-b)%3 for a,b in zip(x,y)) not in U for x in U for y in U if x!=y),"cap")
def orientation(seed):
    if seed<0:return C,{"seed":seed,"natural":True}
    rng=random.Random(seed);perm=list(range(6));rng.shuffle(perm);shift=tuple(rng.randrange(3) for _ in range(6))
    U={tuple((v[i]+shift[k])%3 for k,i in enumerate(perm)) for v in C}
    shears=[]
    if seed%2:
        for _ in range(4):
            i,k=rng.sample(range(6),2);s=rng.choice((1,2));shears.append((i,k,s))
            U={tuple((x+s*v[k])%3 if h==i else x for h,x in enumerate(v)) for v in U}
    check_cap(U)
    return sorted(U),{"seed":seed,"permutation":perm,"shift":shift,"shears":shears}
def block_words(U,B):
    dig=[range(i,B,3) for i in range(3)]
    weights=[B**i for i in range(6)]
    F={}
    for t in U:
        for w in product(*(dig[a] for a in t)):F[sum(a*p for a,p in zip(w,weights))]=w
    return F
def feature(x,y,z,c,q):
    return tuple(a*a+d*d-2*b*b for a,b,d in zip(x,y,z))+(int(c==-1)-int(q==-1),int(c==1)-int(q==1))
def transitions(U,B):
    W=block_words(U,B);n=B**6;arcs=Counter();raw={}
    vals=sorted(W)
    for x,z in combinations_with_replacement(vals,2):
        for c,q in product((-1,0,1),repeat=2):
            a=x+z+c-n*q
            if a%2:continue
            y=a//2
            if y not in W:continue
            arcs[c,q]+=1
            if x==y==z and c==q==0:continue
            f=feature(W[x],W[y],W[z],c,q)
            raw.setdefault((c,q,f),(W[x],W[y],W[z],c,q))
    reach={0};back={0}
    for _ in range(3):
        reach.update(q for c,q in arcs if c in reach)
        back.update(c for c,q in arcs if q in back)
    live=reach&back
    # retain feature vectors from edges with both endpoints live
    R={}
    for (c,q,f),v in raw.items():
        if c in live and q in live:R.setdefault(f,v)
    return R,{"word_count":len(W),"transition_count":sum(arcs.values()),
               "arcs":{f"{c},{q}":k for (c,q),k in arcs.items()},
               "live":sorted(live),"distinct_live_nontrivial_features":len(R)}
def checked_primal(v,features):
    vv=[F(float(a)).limit_denominator(10**5) for a in v]
    d=lcm(*(a.denominator for a in vv));z=tuple(int(a*d) for a in vv)
    return z if min(z[:6])>0 and all(sum(a*b for a,b in zip(z,f))>0 for f in features) else None
def checked_dual(features,lam):
    # λ>=0, sum λ>0, weighted feature combination has negative/nonpositive
    # coordinate parts and zero potential. Try rationalizing first.
    ix=[i for i,x in enumerate(lam)if x>1e-8]
    r=[F(float(lam[i])).limit_denominator(10**5) for i in ix]
    def finish(r,ix):
        if not r or min(r)<=0:return None
        sm=[sum(r[j]*features[i][k] for j,i in enumerate(ix)) for k in range(8)]
        if max(sm[:6])>0 or sm[6:]!=[0,0]:return None
        den=lcm(*(a.denominator for a in r));return [(i,int(a*den)) for i,a in zip(ix,r)]
    ans=finish(r,ix)
    if ans:return ans
    # Exact support reconstruction using slack variables for the six weights.
    # LP includes sum lambda=1, constraints weighted coords <=0 and potentials=0.
    # Reconstruct Basic Feasible point on its numerical active support.
    M=sp.Matrix([[features[i][k] for i in ix] for k in range(8)]+[[1]*len(ix)])
    sm=np.asarray(features,dtype=float).T@lam
    slack=[k for k in range(6) if sm[k]<-1e-8]
    for k in slack:
        M=M.row_join(sp.Matrix([int(j==k) for j in range(9)]))
    target=sp.Matrix([0]*8+[1])
    try:sol,free=M.gauss_jordan_solve(target)
    except ValueError:return None
    if len(free):return None
    r=[F(int(x.p),int(x.q)) for x in sol[:len(ix)]]
    return finish(r,ix)
def solve_case(B,seed):
    U,orient=orientation(seed);R,stats=transitions(U,B);features=list(R)
    # Direct one-transition obstruction.
    dual=None
    for i,f in enumerate(features):
        if max(f[:6])<=0 and f[6:]==(0,0):dual=[(i,1)];break
    # Opposite vectors sum exactly zero.
    if dual is None:
        fi={f:i for i,f in enumerate(features)}
        for i,f in enumerate(features):
            neg=tuple(-x for x in f)
            if neg in fi:dual=[(i,1),(fi[neg],1)];break
    if dual is not None:status="dual"
    else:
        arr=np.array(features,dtype=float)
        result=linprog([1]*6+[0,0],A_ub=-arr,b_ub=np.full(len(arr),-1.0),bounds=[(1,None)]*6+[(None,None)]*2,method="highs")
        z=checked_primal(result.x,features) if result.success else None
        if z is not None:status="primal"
        else:
            lp=linprog(np.zeros(len(arr)),A_ub=arr[:,:6].T,b_ub=np.zeros(6),
                A_eq=np.vstack([arr[:,6:].T,np.ones(len(arr))]),b_eq=[0,0,1],bounds=[(0,None)]*len(arr),method="highs")
            dual=checked_dual(features,lp.x) if lp.success else None
            status="dual" if dual else "unresolved"
    out={"base":B,"orientation":orient,"stats":stats,"status":status}
    if status=="primal":out["weights"]=list(z[:6]);out["potential"]={"-1":z[6],"0":0,"1":z[7]};out["min_margin"]=min(sum(a*b for a,b in zip(z,f)) for f in features)
    if status=="dual":
        out["dual"]=[{"multiplicity":a,"feature":features[i],"witness":R[features[i]]}for i,a in dual]
        sm=[sum(a*features[i][k] for i,a in dual) for k in range(8)];req(max(sm[:6])<=0 and sm[6:]==[0,0],"dual invalid")
        out["dual_sum"]=sm
    return out
if __name__=="__main__":
    B=int(sys.argv[1]);N=int(sys.argv[2]);start=time.monotonic();records=[]
    for seed in [-1]+list(range(N)):
        o=solve_case(B,seed);records.append(o)
        print(B,seed,o["status"],o["stats"]["word_count"],o["stats"]["distinct_live_nontrivial_features"],o.get("weights",o.get("dual_sum")),flush=True)
        if time.monotonic()-start>80:break
    (P/f"search-B{B}.json").write_text(json.dumps(records,indent=2)+"\n",encoding="utf-8")
    print("elapsed",time.monotonic()-start,Counter(o["status"]for o in records),flush=True)
