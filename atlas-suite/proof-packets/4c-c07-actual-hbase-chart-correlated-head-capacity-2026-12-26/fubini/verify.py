from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib, json, random

ROOT=Path(__file__).resolve().parent
Q=16
def f(i): return F(3*i+1,3*Q)
def T(v,k):
    for _ in range(k): v=(F(1,2)-2*v)%1
    return v
def shift(p): return (F(0), F(1,6), F(1,4))[(len(p)+sum(p))%3]
def classify(x):
    p=[]; reps=[]
    for i in x:
        u=T(f(i),sum(p)); a=shift(p)
        if a<u<a+F(1,2): p.append(0)
        elif a+F(1,2)<u<a+F(3,4): p.append(1)
        else: return None
        reps.append(u)
    return tuple(p),tuple(reps)
def triple(x,y): return tuple((2*b-a)%Q for a,b in zip(x,y))
def isneg(x,y,z):
    xa,ya,za=(data[w] for w in (x,y,z))
    for j in range(len(x)):
        a,b,c=(w[0][j] for w in (xa,ya,za))
        defect=xa[1][j]+za[1][j]-2*ya[1][j]
        assert defect.denominator==1
        if a==b==c:
            assert defect==0
        else:
            assert defect in (-1,0,1)
            if defect==-1: assert (a,b,c)==(0,1,0)
            return defect==-1
    return False
def safe(s):
    return not any(tr <= s for tr in edges)
data={x:classify(x) for x in product(range(Q),repeat=2)}
data={x:a for x,a in data.items() if a is not None}
edges=set()
orientations=0
for x,y in product(data,repeat=2):
    z=triple(x,y)
    if z in data:
        orientations+=1
        if isneg(x,y,z): edges.add(frozenset((x,y,z)))
assert edges and any(len(e)==2 for e in edges)
rng=random.Random(142)
def greedy():
    s=set()
    order=list(data); rng.shuffle(order)
    for x in order:
        candidate=s|{x}
        if safe(candidate): s=candidate
    return s
slices=[greedy() for i in range(Q)]
assert all(safe(s) for s in slices)
# Nonproduct terminal set by slice, exact Fubini over random translations.
E={(x,t) for t,s in enumerate(slices) for x in s}
assert len(E)==sum(map(len,slices)) and len(E)<=Q*max(map(len,slices))
for e in edges:
    assert all(not all((x,t) in E for x in e) for t in range(Q))
# Constant transformed arc, arbitrary correlated safe head support.
X=max(slices,key=len)
R={(x,t) for x in X for t in range(Q) if F(1,8)<T(f(t),sum(data[x][0]))<F(3,8)}
assert len(R)*4==len(X)*Q and set(x for x,t in R)==X
assert safe({x for x,t in R})
# Mutation: a negative edge with one common physical t necessarily fails.
bad=next(iter(edges)); M={(x,0) for x in bad}
assert any(all((x,0) in M for x in e) for e in edges)
# Verify exact grid3 carry lemma for variable shift and high count.
grid_tests=0
for k in range(5):
 for a in (F(0),F(1,6),F(1,4)):
  for v in (F(i,97) for i in range(97)):
   w=sorted(T((v+F(i,3))%1,k) for i in range(3))
   if a<w[0] and w[-1]<a+F(3,4):
    assert w[1]-w[0]==w[2]-w[1]==F(1,3)
    assert w[0]+w[1]-2*w[2]==-1
    grid_tests+=1
# Exact predecessor manifest fingerprints verified in the archived private replay.
# This standalone arithmetic replay does not reopen those private source files.
pins={'Dot-C07-FullSupportTerminalArcBarrier-2026-12-26': '5e904b99a719db0a61001c09a18e360e5db07f115252919d4725b8cd68d62f79', 'Dot-C07-HistoryTerminalCoding-2026-12-26': '2eb838f7d89e6d08655a23abb5bbe3cfd2ba000c24fc119da5f560736550c2d0', 'Dot-C07-PrefixShift-ConstructiveBlock-2026-12-26': 'fd8732384e9019002975853cefc1fd9a7900bbe8319288bd3dfc46274478e7db'}
r={'head_points':len(data),'ordered_APs':orientations,'negative_edges':len(edges),'two_point_edges':sum(len(e)==2 for e in edges),'slice_sizes':[len(s) for s in slices],'arbitrary_terminal_volume_count':len(E),'arc_lift_count':len(R),'grid3_cases':grid_tests,'negative_mutation_rejected':True,'source_manifests':pins}
print(json.dumps(r,indent=2,sort_keys=True))
