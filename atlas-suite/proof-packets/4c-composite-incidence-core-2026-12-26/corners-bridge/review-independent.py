from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction as F
import json
local=0
for B in range(6,81,4):
 for a in range(B//2):
    b=a+B//2; a0=a%2
    for A,U in product(range(2),repeat=2):
      u0=U^A^a0
      for u in range(u0,B-1,2):
        v=u+1
        R=[(b,v,a,u),(a,v,b,u),(b,u,a,v),(a,u,b,v)]
        def parity(w):return (w[0]%2,w[1]%2)
        # Decode by actual parity instead of asserted formula.
        M={parity(w):w for w in R};W=[M[A,U],M[A^1,U],M[A,U^1]]
        V=[sum(x*B**i for i,x in enumerate(w))for w in W]
        assert V[0]+V[2]==2*V[1] and V[0]!=V[2]
        assert all(Counter(w)==Counter(W[0]) and sum(x%2 for x in w)==2 for w in W)
        local+=1
# Exact example of weighted equal-mass suborbits first-h good blocks; any p_j.
orbits=defaultdict(list);n=12;h=2
for p in product(range(2),repeat=n):
    G=[j for j in range(n//4) if p[4*j]!=p[4*j+2] and p[4*j+1]!=p[4*j+3]]
    if len(G)<h:continue
    q=list(p)
    for j in G[:h]:q[4*j:4*j+4]=[0,0,1,1]
    orbits[tuple(q)].append(p)
weighted=F(0)
for P in orbits.values():
    assert len(P)==4**h and len({sum(p)for p in P})==1
    mass=F(2,5)**sum(P[0])*F(3,5)**(n-sum(P[0]))
    weighted+=len(P)*mass
assert 0<weighted<1
print(json.dumps(dict(local_corner_APs=local,exact_equal_weight_suborbits=len(orbits),status='PASS')))
