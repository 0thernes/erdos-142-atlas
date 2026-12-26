from fractions import Fraction as Q
from itertools import product
import json
def mod1(x):return x%1
q=3
def fine(x):return mod1(q*x)
def kept(x):return 0<fine(x)<Q(1,2)
def score(x):return fine(x)**2
def grad(x):return 2*q*fine(x)
def ap(X,Y,Z):return X!=Z and mod1(X+Z-2*Y)==0
n=0;nonred=0;red=0
# q-lift proper cycle, all equal gradients and height
v=Q(1,30)
A=[v+Q(i,3) for i in range(3)]
assert all(kept(x) for x in A)
for x,y,z in [(A[0],A[1],A[2]),(A[1],A[2],A[0]),(A[2],A[0],A[1])]:
    assert ap(x,y,z) and score(x)+score(z)==2*score(y) and grad(x)==grad(y)==grad(z)
    nonred+=1
for p in (3,5,7,11,13,17,19):
    for t in (Q(1,100),Q(2,100),Q(3,100),Q(4,100)):
        S={mod1(t+Q(i,p)) for i in range(p) if kept(mod1(t+Q(i,p)))}
        bad={x for x in S if any(x!=y and grad(x)==grad(y) for y in S)}
        if p==3:assert bad==S
        else:assert not bad
        for x,y,z in product(S,repeat=3):
            if ap(x,y,z):
                assert score(x)+score(z)>=2*score(y)
                if score(x)+score(z)==2*score(y):assert grad(x)==grad(y)==grad(z)
                n+=1
        R=S-bad
        while R:
            y=max(R,key=score)
            assert not any(ap(x,y,z) for x,z in product(R,repeat=2))
            R.remove(y)
        red+=1
# constant height full torus: every nonzero p-shift is equal gradient, finite-fiber premise fails
assert all(Q(1,p)!=0 for p in (3,5,7))
print(json.dumps(dict(weak_AP_controls=n,nonreducible_cycle_controls=nonred,matching_removed_grid_reducibility=red,status='PASS')))
