from pathlib import Path
from itertools import product,combinations
import numpy as np
from fractions import Fraction as Q
import json,time,random
P=Path(__file__).parent;D=json.loads((P/"result.json").read_text());start=time.monotonic()
R=[tuple(map(int,r)) for r in (P/"hill112.matrix").read_text().splitlines()]
C={tuple(v[-1]*x%3 for x in v[:-1]) for v in zip(*R)}
a=json.loads((P/"orientation.json").read_text())["sample0"]
U={tuple((v[q]+a["translation"][i])%3 for i,q in enumerate(a["permutation"])) for v in C}
def req(b,m):
    if not b:raise AssertionError(m)
def enc(w,B):return sum(v*B**i for i,v in enumerate(w))
def edges(V):
    v=np.array(V,dtype=np.int64);n=len(v);E=[]
    for j in range(1,n-1):
        z=2*v[j]-v[:j];k=np.searchsorted(v,z);valid=k<n
        inds=np.flatnonzero(valid);inds=inds[v[k[inds]]==z[inds]]
        E.extend((int(i),j,int(k[i])) for i in inds)
    return E
def adjacent(E,n):
    adj=[[] for _ in range(n)]
    for e in E:
        for v in e:adj[v].append(tuple(u for u in e if u!=v))
    return adj
def improve(V,E,S,seed,limit=150):
    n=len(V);adj=adjacent(E,n);kept=[False]*n
    for i in S:kept[i]=True
    rng=random.Random(seed);swaps=0
    while swaps<limit and time.monotonic()-start<35:
        unlock={}
        for v in range(n):
            if kept[v]:continue
            blocks=[set(e) for e in adj[v] if all(kept[u] for u in e)]
            if not blocks:
                kept[v]=True;continue
            hits=set.intersection(*blocks)
            for u in hits:unlock.setdefault(u,[]).append(v)
        candidates=[(u,V) for u,V in unlock.items() if len(V)>=2]
        rng.shuffle(candidates);candidates.sort(key=lambda e:-len(e[1]))
        progressed=False
        for u,A in candidates:
            kept[u]=False;rng.shuffle(A);new=[]
            for v in A:
                if not kept[v] and not any(all(kept[x] for x in e) for e in adj[v]):kept[v]=True;new.append(v)
            if len(new)>=2:
                swaps+=1;progressed=True;break
            for v in new:kept[v]=False
            kept[u]=True
        if not progressed:break
    return [v for v in range(n) if kept[v]],swaps
out=[]
for B,s in ((9,127),(15,355),(15,367)):
    r=next(r for r in D["rows"] if r["B"]==B and r["score"]==s)
    V=sorted(enc(w,B) for a in U for w in product(*(range(r,B,3) for r in a)) if sum(x*x for x in w)==s)
    req(len(V)==r["raw_tag_shell"],"raw count");ix={v:i for i,v in enumerate(V)};E=edges(V);req(len(E)==r["square_AP_edges"],"edge count")
    S=[ix[x] for x in r["selected_values"]];best=S;ns=0
    for seed in range(3):
        A,swaps=improve(V,E,S,seed)
        if len(A)>len(best):best=A;ns=swaps
    A=sorted(V[i] for i in best);Z=set(A)
    req(all((x+z)%2 or (x+z)//2 not in Z for x,z in combinations(A,2)),"independent AP-free")
    M=B**6
    wrap=0
    # Count directed cyclic APs crossing a boundary (could defeat block product).
    for y in A:
        for x in A:
            z=2*y-x
            if x<y and not 0<=z<M and z%M in Z:wrap+=1
            if x>y and not 0<=z<M and z%M in Z:wrap+=1
    out.append({"B":B,"score":s,"initial":len(S),"improved":len(A),"successful_single_swaps":ns,
                "effective_tag_count_diagnostic":str(Q(729*len(A),r["full_cube_shell"])),
                "extra_cyclic_oriented_AP_checks":wrap,"selected_values":A})
    print(json.dumps({k:v for k,v in out[-1].items() if k!="selected_values"}),flush=True)
(P/"improved-result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")