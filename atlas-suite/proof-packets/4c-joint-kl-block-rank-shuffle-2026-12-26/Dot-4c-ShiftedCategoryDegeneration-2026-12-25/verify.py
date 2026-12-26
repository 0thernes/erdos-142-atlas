from itertools import product
from collections import Counter
import json
q,r,K=3,2,2
alphabet=list(product(range(q),range(r)))
A=[(i,1) for i in range(q)]
E=list(product(A,repeat=K))
def allowed(x,y,z,c):
    return abs(x[0]+z[0]-2*y[0]-q*c)<=1 and (x[1]+z[1]-2*y[1]+c)%r==0
checks=0
for X,Y,Z in product(E,repeat=3):
    for c in product((-1,0,1),repeat=K):
        if all(allowed(x,y,z,t) for x,y,z,t in zip(X,Y,Z,c)):
            assert all(t==0 for t in c)
            checks+=1
L=4*r;B=q*L
local=0
for X,Y,Z in product(alphabet,repeat=3):
    for c,cc in product((-1,0,1),repeat=2):
        opts=lambda a: range(L*a[0]+a[1],L*(a[0]+1),r)
        feasible=any(2*y-x+B*cc-c in opts(Z) for x in opts(X) for y in opts(Y))
        expected=abs(X[0]+Z[0]-2*Y[0]-q*cc)<=1 and (X[1]+Z[1]-2*Y[1]+c)%r==0
        assert feasible==expected
        local+=1
counts=Counter(tuple((x[i]//L,x[i+1]%r) for i in range(K)) for x in product(range(B),repeat=K+1))
assert len(counts)==(q*r)**K
assert set(counts.values())=={q*r*(L//r)**(K+1)}
assert len(E)==9 and len(E)/(q*r)**K==1/4
print(json.dumps(dict(block_admissible_controls=checks,local_transition_controls=local,label_multiplicity_controls=len(counts),status='PASS')))
