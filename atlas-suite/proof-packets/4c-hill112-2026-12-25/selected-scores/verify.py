from itertools import product,combinations
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction as Q
import numpy as np
import heapq,time,random,json

P=Path(__file__).parent;t0=time.monotonic()
def req(b,m):
    if not b:raise AssertionError(m)
def guard():req(time.monotonic()-t0<90,"90 second guard; result not complete")
def enc(w,B):return sum(v*B**i for i,v in enumerate(w))
def digs(x,B):
    w=[]
    for i in range(6):x,r=divmod(x,B);w.append(r)
    return tuple(w)
R=[tuple(map(int,r)) for r in (P/"hill112.matrix").read_text().splitlines()]
C={tuple(v[-1]*x%3 for x in v[:-1]) for v in zip(*R)}
a=json.loads((P/"orientation.json").read_text())["sample0"]
U={tuple((v[q]+a["translation"][i])%3 for i,q in enumerate(a["permutation"])) for v in C}
for x,y,s in a["shears"]:U={tuple((v[i]+s*v[y])%3 if i==x else v[i] for i in range(6)) for v in U}
req(len(U)==112 and all(tuple((-x-y)%3 for x,y in zip(a,b)) not in U for a in U for b in U if a!=b),"cap")
def convolve_count(B):
    f=Counter({0:1})
    for i in range(6):
        g=Counter()
        for x,c in f.items():
            for v in range(B):g[x+v*v]+=c
        f=g
    return f
def exact_edges(values):
    v=np.array(sorted(values),dtype=np.int64);n=len(v);E=[]
    for j in range(1,n-1):
        z=2*v[j]-v[:j];k=np.searchsorted(v,z);valid=k<n
        inds=np.flatnonzero(valid)
        inds=inds[v[k[inds]]==z[inds]]
        E.extend((int(i),j,int(k[i])) for i in inds)
    return E,v
def repair(E,n):
    adj=[[] for _ in range(n)]
    for k,e in enumerate(E):
        for v in e:adj[v].append(k)
    best=[]
    for seed in range(5):
        rng=random.Random(seed);rank=list(range(n));rng.shuffle(rank)
        deg=list(map(len,adj));live=[True]*len(E);kept=[True]*n
        H=[(-deg[v],rank[v],v) for v in range(n)];heapq.heapify(H)
        while H:
            neg,_,v=heapq.heappop(H)
            if not kept[v] or -neg!=deg[v]:continue
            if deg[v]==0:break
            kept[v]=False
            for e in adj[v]:
                if live[e]:
                    live[e]=False
                    for u in E[e]:
                        if kept[u]:
                            deg[u]-=1;heapq.heappush(H,(-deg[u],rank[u],u))
        req(not any(live),"live edge")
        removed=[v for v in range(n) if not kept[v]];rng.shuffle(removed)
        for v in removed:
            if all(not all(kept[u] for u in E[e] if u!=v) for e in adj[v]):kept[v]=True
        S=[v for v in range(n) if kept[v]]
        if len(S)>len(best):best=S
    req(all(not set(e)<=set(best) for e in E),"repair AP")
    return best
def matching(E):
    M=[];used=set()
    for e in E:
        if not used.intersection(e):M.append(e);used.update(e)
    return M
def count_aps_reference(A):
    # Independent pure-Python endpoint test for selected witness only.
    S=set(A)
    return sum((x+z)//2 in S for x,z in combinations(A,2) if (x+z)%2==0)
out=[]
for B,top in ((9,12),(15,6)):
    guard();scores=Counter()
    for a in U:
        for w in product(*(range(r,B,3) for r in a)):scores[sum(v*v for v in w)]+=1
    chosen=sorted(scores,key=lambda s:(-scores[s],s))[:top]
    G={s:[] for s in chosen}
    for a in U:
        for w in product(*(range(r,B,3) for r in a)):
            s=sum(v*v for v in w)
            if s in G:G[s].append(enc(w,B))
    full=convolve_count(B);guarded=convolve_count((B+1)//2)
    maxguard=max(guarded.values());maxguardscore=min(k for k,v in guarded.items() if v==maxguard)
    for s in chosen:
        guard();E,V=exact_edges(G[s]);n=len(V);req(n==scores[s] and len(set(V))==n,"shell count")
        selected=repair(E,n);M=matching(E)
        A=[int(V[i]) for i in selected]
        # Every AP edge indexed in E has exact relation and score; a disjoint
        # matching bounds any AP-free subset above by n-|M|.
        req(all(int(V[i])+int(V[k])==2*int(V[j]) for i,j,k in E),"edge identity")
        req(len(set(i for e in M for i in e))==3*len(M),"edge matching independence")
        req(all(sum(x*x for x in digs(v,B))==s and tuple(x%3 for x in digs(v,B)) in U for v in A),"selected membership")
        req(count_aps_reference(A)==0,"independent AP-free check")
        # Cross-check number of equal-multiset conflicts versus all equal-square
        # conflicts (a strict lower conflict family in the prior work).
        d=[tuple(sorted(digs(int(v),B))) for v in V]
        mult=sum(d[i]==d[j]==d[k] for i,j,k in E)
        eff=Q(729*len(A),full[s])
        out.append({"B":B,"score":s,"full_cube_shell":full[s],"raw_tag_shell":n,"square_AP_edges":len(E),"equal_multiset_APB":mult,
                    "certified_repair_size":len(A),"matching_upper":n-len(M),"matching_size":len(M),
                    "effective_tag_count_diagnostic":str(eff),"effective_tag_count_decimal":float(eff),
                    "guarded_same_score_size":guarded.get(s,0),"best_guarded_score":maxguardscore,"best_guarded_shell_size":maxguard,
                    "selected_values":A,"matching_APs":[[int(V[i]) for i in e] for e in M]})
        print(json.dumps({k:v for k,v in out[-1].items() if k not in ("selected_values","matching_APs")}),flush=True)
(P/"result.json").write_text(json.dumps({"scope":"Exact finite AP-free selected shell lower witnesses, greedy repair only; no general maximum or 4c exponent claim","raw_tag_density":"112/729","rows":out},indent=2)+"\n",encoding="utf8",newline="\n")