from itertools import combinations,product
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
import json
P=Path(__file__).parent
def ap(A,m):
    return [(x,y,z) for x,z in combinations(sorted(A),2) for y in sorted(A) if (x+z-2*y)%m==0]
def peel(A,m):
    A=set(A); order=[]
    while A:
        mid={y for x,y,z in ap(A,m)}
        if A<=mid:break
        v=min(A-mid);order.append(v);A.remove(v)
    return tuple(order),tuple(sorted(A))
def reach(v,edge):
    A={v}; queue=[v]
    while queue:
        for u in edge[queue.pop()]:
            if u not in A:A.add(u);queue.append(u)
    return A
@lru_cache(None)
def witness(core,m):
    edge={}
    for x,y,z in ap(core,m):edge.setdefault(y,(x,z))
    assert set(edge)==set(core)
    reachsets={v:reach(v,edge) for v in core}
    for v in core:
        C=tuple(u for u in core if u in reachsets[v] and v in reachsets[u])
        if all(set(edge[u])<=set(C) for u in C):break
    else:raise AssertionError("sink SCC")
    T={}
    for root in C:
        V=[u for u in C if u!=root]; count=0
        for dst in product(*(edge[u] for u in V)):
            assignment=dict(zip(V,dst)); good=True
            for u in V:
                visited=set()
                while u!=root and u not in visited:
                    visited.add(u);u=assignment[u]
                if u!=root:good=False;break
            count+=good
        T[root]=count
    assert all(1<=t<=2**(len(C)-1) for t in T.values())
    assert all(sum(T[u]*edge[u].count(v) for u in C)==2*T[v] for v in C)
    g=gcd(*T.values()); t={v:x//g for v,x in T.items()}
    assert all(sum(t[u]*edge[u].count(v) for u in C)==2*t[v] for v in C)
    X=[];Y=[];Z=[]
    for y in C:
        x,z=edge[y]
        for _ in range(t[y]):X.extend((x,z));Y.extend((y,y));Z.extend((z,x))
    assert len(X)==len(Y)==len(Z)<=len(C)*2**len(C)
    assert all((x+z-2*y)%m==0 for x,y,z in zip(X,Y,Z))
    assert len({tuple(X),tuple(Y),tuple(Z)})==3
    counts={v:2*t[v] for v in C}
    assert Counter(X)==Counter(Y)==Counter(Z)==counts
    # diagonal padding preserves every condition
    pad=list(core)+[core[0]]*3
    XX=X+pad;YY=Y+pad;ZZ=Z+pad
    assert Counter(XX)==Counter(YY)==Counter(ZZ)
    assert all((x+z-2*y)%m==0 for x,y,z in zip(XX,YY,ZZ))
    assert len({tuple(XX),tuple(YY),tuple(ZZ)})==3
    return dict(core=core,sink=C,edges=edge,trees=T,primitive_weights=t,histogram=counts,words=[X,Y,Z])
rows=[]; examples={}
for m in (3,5,7,9,11):
    reducible=irreducible=0; worst=0; maxR=0
    for mask in range(1<<m):
        A=tuple(i for i in range(m) if (mask>>i)&1)
        order,core=peel(A,m)
        if not core:
            reducible+=1;maxR=max(maxR,len(A))
            f={v:3**(len(order)-i-1) for i,v in enumerate(order)}
            assert all(f[x]+f[z]-2*f[y]>0 for x,y,z in ap(A,m))
        else:
            irreducible+=1
            w=witness(core,m);worst=max(worst,len(w["words"][0]))
            assert all(w["histogram"][v]<=2**len(A) for v in w["sink"])
            if str(m) not in examples:examples[str(m)]=w
    rows.append(dict(m=m,subsets=1<<m,reducible=reducible,irreducible=irreducible,maxR=maxR,worst_primitive_witness_length=worst))
    print(rows[-1],flush=True)
# Torsion score obstruction with only one nontrivial AP in Z7.
A=(0,1,2); f={0:0,1:0,2:1}
assert ap(A,7)==[(0,1,2)]
X=(0,2,0,2);Y=(1,1,1,1);Z=(2,0,2,0)
assert all((x+z-2*y)%7==0 for x,y,z in zip(X,Y,Z))
assert len({sum(f[a] for a in w)%2 for w in (X,Y,Z)})==1
assert len({sum(f[a] for a in w) for w in (X,Y,Z)})==2
# Even group caveat: all distinct endpoint deltas positive, but
# a degenerate torsion-coordinate AP gives negative delta, so proper
# triples in powers can collide.
A=(0,1,2,3);f={v:v*v for v in A}
assert ap(A,6)==[(0,1,2),(1,2,3)]
assert all(f[x]+f[z]-2*f[y]==2 for x,y,z in ap(A,6))
steps=[(0,1,2)]*9+[(0,3,0)]
assert all((x+z-2*y)%6==0 for x,y,z in steps)
X=tuple(v for x,y,z in steps for v in (x,z))
Y=tuple(v for x,y,z in steps for v in (y,y))
Z=tuple(v for x,y,z in steps for v in (z,x))
assert len({X,Y,Z})==3 and len({sum(f[v] for v in W) for W in (X,Y,Z)})==1
out=dict(rows=rows,examples=examples,cache=str(witness.cache_info()),
         torsion_score_example={"group":7,"score_modulus":2,"equal_scores_at_length":4},
         even_group_counterexample={"group":6,"score":f,"steps":steps,"words":[X,Y,Z]})
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
print("PASS",witness.cache_info())
