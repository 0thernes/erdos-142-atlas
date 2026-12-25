"""Bounded direct B9 regression: 112 chosen valid words, not full B9 scan."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations_with_replacement
from hashlib import sha256
import json,time
P=Path(__file__).resolve().parent
src=(P.parent/"Dot-4c-Hill112-Lift-2026-12-25"/"hill112.matrix").read_bytes()
assert sha256(src).hexdigest()=="151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310"
m=[tuple(map(int,x)) for x in src.decode("ascii").splitlines()]
cap=sorted({tuple(v*c[-1]%3 for v in c[:6])for c in zip(*m)})
natural=next(x for x in json.loads((P/"liftable-fiber-cycles.json").read_text()) if x["orientation"]["seed"]==-1)
B=9;S=natural["slope_by_position"]
W={}
for t in cap:
    w=tuple(v+S[i][v]*3 for i,v in enumerate(t))
    assert all(0<=x<B for x in w) and tuple(x%3 for x in w)==t
    W[sum(x*B**i for i,x in enumerate(w))]=w
assert len(W)==112
R=defaultdict(dict);arcs=defaultdict(int)
for x,z in combinations_with_replacement(sorted(W),2):
    for c,q in ((0,-1),(-1,1),(1,0)):
        total=x+z+c-q*B**6
        if total%2 or total//2 not in W:continue
        y=total//2;arcs[c,q]+=1
        for a,d in [(x,z),(z,x)] if x!=z else [(x,z)]:
            X,Y,Z=W[a],W[y],W[d]
            f=tuple(int(v%3==j)-int(u%3==j)for v,u in zip(X,Y)for j in range(3))+tuple(int(v%3==j)-int(u%3==j)for v,u in zip(Z,Y)for j in range(3))
            R[c,q].setdefault(f,(X,Y,Z,c,q))
cycle=None
for f,e in R[0,-1].items():
    for g,t in R[-1,1].items():
        h=tuple(-a-b for a,b in zip(f,g))
        if h in R[1,0]:cycle=[e,t,R[1,0][h]];break
    if cycle:break
assert cycle
words=[tuple(v for t in cycle for v in t[i])for i in range(3)]
vals=[sum(v*B**i for i,v in enumerate(w))for w in words]
assert vals[0]+vals[2]==2*vals[1] and len(set(vals))==3
assert all(sorted(w[i::6])==sorted(words[0][i::6])for i in range(6)for w in words)
result={"base":B,"subset_words":len(W),"scope":"Exact direct integer search among 112 chosen valid words only","searched_arc_counts":{str(k):v for k,v in arcs.items()},"cycle":cycle,"integers":vals}
(P/"limited-B9.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print(json.dumps(result))
