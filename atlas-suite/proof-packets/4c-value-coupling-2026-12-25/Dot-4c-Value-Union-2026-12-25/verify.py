import numpy as np,json,time,heapq
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction as Q
P=Path(__file__).parent;t0=time.monotonic();budget=100.0
def req(b,m):
    if not b:raise AssertionError(m)
D=json.loads((P/"shells.json").read_text());S={int(k):v for k,v in D["shells"].items()};B=15;M=B**6
score={x:k for k,A in S.items() for x in A};V=np.array(sorted(score),dtype=np.int32);n=len(V)
req(n==sum(map(len,S.values()))==25877,"union size")
# Build exact cyclic AP edges. Midpoint index j, unordered endpoints i<k.
# All arithmetic stays below 2M and int32 safe.
lookup=np.full(M,-1,dtype=np.int32);lookup[V]=np.arange(n,dtype=np.int32)
indices=np.arange(n,dtype=np.int32);L=[]
for j,y in enumerate(V):
    z=(2*y-V)%M;k=lookup[z];i=np.flatnonzero((k>=0)&(indices<k))
    if len(i):L.append(np.column_stack((i,np.full(len(i),j,dtype=np.int32),k[i])).astype(np.int32))
    req(time.monotonic()-t0<budget,"edge construction guard")
E=np.concatenate(L);del L
# A triple could admit several modular midpoints (order-3 cosets in this
# group). Preserve every oriented-centre edge for exact count, canonicalize
# as a hyperedge for optimization.
H=np.unique(np.sort(E,axis=1),axis=0);m=len(H)
req(np.all(H[:,0]<H[:,1]) and np.all(H[:,1]<H[:,2]),"proper hyperedges")
owner=H.ravel()
a=H[:,[1,2,0]].ravel();b=H[:,[2,0,1]].ravel()
order=np.argsort(owner,kind="stable");a=a[order];b=b[order]
deg=np.bincount(owner,minlength=n);ptr=np.concatenate(([0],np.cumsum(deg)))
del owner,order,lookup
def possible(v,K):
    q=slice(ptr[v],ptr[v+1]);return not np.any(K[a[q]]&K[b[q]])
def extend(order,K=None):
    if K is None:K=np.zeros(n,dtype=bool)
    for v in order:
        if not K[v] and possible(v,K):K[v]=True
    return K
best=np.zeros(n,dtype=bool);logs=[]
# Exact constructive baseline: start from each known clean shell.
for i,(s,A) in enumerate(sorted(S.items())):
    rng=np.random.default_rng(i);K=np.zeros(n,dtype=bool);K[np.searchsorted(V,np.array(A,dtype=np.int32))]=True
    req(not np.any(np.all(K[H],axis=1)),"source shell cyclic")
    K=extend(rng.permutation(n),K);logs.append({"kind":"shell_seed","seed":i,"size":int(K.sum())})
    if K.sum()>best.sum():best=K.copy()
# Degree-biased randomized greedy over actual values, not labels.
for seed in range(32):
    if time.monotonic()-t0>budget-25:break
    rng=np.random.default_rng(1000+seed)
    if seed%4==0:rank=rng.random(n)
    else:
        alpha=(0.15,0.40,1.0)[(seed%4)-1]
        rank=np.log1p(deg)+alpha*rng.exponential(size=n)
    K=extend(np.argsort(rank,kind="stable"));logs.append({"kind":"greedy","seed":seed,"size":int(K.sum())})
    if K.sum()>best.sum():best=K.copy()
print("greedy best",int(best.sum()),"edges",len(E),"unique",m,flush=True)
# Bounded one-out/multiple-in local replacement. For removed vertices,
# every blocking incident edge must include the same selected vertex.
swaps=0;rng=np.random.default_rng(2026)
while swaps<150 and time.monotonic()-t0<budget-10:
    unlock=defaultdict(list)
    for v in np.flatnonzero(~best):
        q=slice(ptr[v],ptr[v+1]);mask=best[a[q]]&best[b[q]]
        if not np.any(mask):best[v]=True;continue
        x=a[q][mask];y=b[q][mask]
        for u in (int(x[0]),int(y[0])):
            if np.all((x==u)|(y==u)):unlock[u].append(int(v))
    choices=[(u,L) for u,L in unlock.items() if len(L)>=2]
    rng.shuffle(choices);choices.sort(key=lambda e:-len(e[1]));progress=False
    for u,L in choices:
        if not best[u]:continue
        best[u]=False;new=[]
        rng.shuffle(L)
        for v in L:
            if not best[v] and possible(v,best):best[v]=True;new.append(v)
        if len(new)>=2:swaps+=1;progress=True;break
        for v in new:best[v]=False
        best[u]=True
    if not progress:break
req(not np.any(np.all(best[H],axis=1)),"hypergraph witness")
A=V[best];q=len(A)
# Independent direct integer searchsorted check on selected values. Different
# algorithm from generating dense lookups and no use of prior edge lists.
pairs=0
for y in A:
    z=(2*y-A)%M;k=np.searchsorted(A,z);i=np.flatnonzero(k<q)
    req(not np.any((A[k[i]]==z[i])&(A[i]!=y)),"independent cyclic AP check")
    pairs+=q-1
req(all(int(v) in score for v in A),"union membership")
hist=dict(Counter(score[int(x)] for x in A))
# Exact ratios; all fixed-base finite diagnostics only.
out={"scope":"Constructive finite cyclic AP-free mixed-score subset; greedy lower witness not optimality claim; no 4c exponent claim",
     "source_manifest":"e2c54a0cf23d200afe12374f0f067a389b799c3f0d487ba85f94c57e7554bc8a",
     "modulus":M,"union_size":n,"oriented_midpoint_AP_edges":len(E),"distinct_AP_hyperedges":m,
     "construction_runs":logs,"local_swaps":swaps,"witness_size":q,"score_histogram":hist,
     "ordered_distinct_cyclic_pair_checks":pairs,"density":str(Q(q,M)),"ratio_vs_best_single_shell":str(Q(q,4406)),
     "retention_of_union":str(Q(q,n)),"selected_values":[int(x) for x in A]}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({k:v for k,v in out.items() if k not in ("construction_runs","selected_values")}),flush=True)