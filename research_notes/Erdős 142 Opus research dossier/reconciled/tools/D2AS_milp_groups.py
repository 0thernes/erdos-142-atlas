# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Independent MILP recomputation (scipy.optimize.milp, HiGHS) of finite-group four-term maxima
# claimed in lab/astra_heisenberg: H_4 -> 32, (Z/4)^3 -> 36, (Z/8)^2 -> 28 (of 64 sites).
# Variant (finite groups); not about the interval problem of Erdos #142. Standard library + scipy.
import sys, json, time, itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def heis_sites(m):
    return [(x,y,z) for x in range(m) for y in range(m) for z in range(m)]
def heis_mul(a,b,m):
    return ((a[0]+b[0])%m,(a[1]+b[1])%m,(a[2]+b[2]+a[0]*b[1])%m)
def supports_group(sites, mul, k, m):
    idx={s:i for i,s in enumerate(sites)}
    sup=set()
    for a in sites:
        for g in sites:
            t=[a]
            for _ in range(k-1): t.append(mul(t[-1],g))
            if len(set(t))==k: sup.add(frozenset(idx[s] for s in t))
    return sorted(tuple(sorted(s)) for s in sup)
def abelian_supports(mods,k):
    sites=list(itertools.product(*[range(n) for n in mods]))
    idx={s:i for i,s in enumerate(sites)}
    sup=set()
    for a in sites:
        for d in sites:
            t=[tuple((a[i]+j*d[i])%mods[i] for i in range(len(mods))) for j in range(k)]
            if len(set(t))==k: sup.add(frozenset(idx[s] for s in t))
    return len(sites), sorted(tuple(sorted(s)) for s in sup)

def solve(name,n,sup,k,tl):
    A=lil_matrix((len(sup),n))
    for r,s in enumerate(sup):
        for i in s: A[r,i]=1
    t=time.time()
    res=milp(c=-np.ones(n),constraints=LinearConstraint(A.tocsr(),-np.inf,k-1),integrality=np.ones(n),bounds=Bounds(0,1),options={"time_limit":tl,"disp":False})
    out={"name":name,"supports":len(sup),"status":int(res.status),"message":res.message,"obj":None if res.fun is None else -round(res.fun),"dual_bound":getattr(res,"mip_dual_bound",None),"gap":getattr(res,"mip_gap",None),"seconds":round(time.time()-t,1)}
    print(json.dumps(out),flush=True)
    return out

if __name__=="__main__":
    tl=float(sys.argv[1]) if len(sys.argv)>1 else 300
    which=sys.argv[2:] or ["Z4cubed","Z8sq","H4"]
    outs=[]
    for w in which:
        if w=="Z4cubed":
            n,sup=abelian_supports((4,4,4),4); outs.append(solve("Z4^3 k=4",n,sup,4,tl))
        if w=="Z8sq":
            n,sup=abelian_supports((8,8),4); outs.append(solve("Z8^2 k=4",n,sup,4,tl))
        if w=="H4":
            sites=heis_sites(4); sup=supports_group(sites,lambda a,b:heis_mul(a,b,4),4,4); outs.append(solve("H4 k=4",64,sup,4,tl))
        if w=="H5":
            sites=heis_sites(5); sup=supports_group(sites,lambda a,b:heis_mul(a,b,5),4,5); outs.append(solve("H5 k=4",125,sup,4,tl))
        if w=="H4k5":
            sites=heis_sites(4); sup=supports_group(sites,lambda a,b:heis_mul(a,b,4),5,4); outs.append(solve("H4 k=5",64,sup,5,tl))
    json.dump(outs,open("milp_groups_"+"_".join(which)+".json","w"),indent=1)
