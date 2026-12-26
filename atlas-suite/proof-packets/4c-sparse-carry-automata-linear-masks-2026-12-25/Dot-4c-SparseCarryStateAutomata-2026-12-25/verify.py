from itertools import product
import json
def box_contains(x,b):return all(a<=v<=z for v,(a,z) in zip(x,b))
def insert(X,Y,B):
    d=len(X); c=[0]+[-((Y[i]>X[i])-(Y[i]<X[i])) for i in range(d-1)]+[0]
    Z=[2*b-a+B*c[i+1]-c[i] for i,(a,b) in enumerate(zip(X,Y))]
    enc=lambda p:sum(z*B**i for i,z in enumerate(p))
    assert enc(X)+enc(Z)==2*enc(Y)
    assert all(abs(a-z)<=2 for a,z in zip(X,Z))
    assert c.count(-1)+c.count(1)==sum(a!=b for a,b in zip(X,Y))
    if X!=Y:assert enc(X)!=enc(Z)
    return Z,c
n=0
for B in range(7,24):
    h=B//2; d=4
    for u in range(h):
        for a,b in product(product((0,1),repeat=d-1),repeat=2):
            X=[u+h*i for i in a]+[h]
            Y=[u+h*i for i in b]+[h]
            if min(X+Y)<2 or max(X+Y)>B-3:continue
            Z,c=insert(X,Y,B)
            assert box_contains(Z,[(0,B-1)]*d)
            _,c2=insert(Y,X,B)
            dist=sum(a!=b for a,b in zip(X,Y))
            assert max(c.count(-1),c2.count(-1))>=(dist+1)//2
            n+=1
checks=0
for q,L in product(range(2,9),range(3,6)):
    B=q*L
    for i,j,k in product(range(q),repeat=3):
        low=(i+k-2*j-2)*L+2 ; high=(i+k-2*j+2)*L-2
        vals={x+z-2*y for x in range(i*L,(i+1)*L) for y in range(j*L,(j+1)*L) for z in range(k*L,(k+1)*L)}
        assert vals==set(range(low,high+1))
        for c,cc in product(range(-1,2),repeat=2):
            assert ((B*cc-c) in vals)==(abs(i+k-2*j-q*cc)<=1)
            checks+=1
def trimcheck(edges,initial,term):
    n=len(edges)
    reach=[{i} for i in range(n)]
    for i,row in enumerate(edges):reach[i].update(j for j,c in row)
    for j in range(n):
        for i in range(n):
            if j in reach[i]:reach[i]|=reach[j]
    trim={i for i in reach[initial] if reach[i]&term}
    return all(not(c==-1 and j in trim and i in reach[j]) for i in trim for j,c in edges[i])
assert trimcheck([[(1,-1)],[(1,1),(2,0)],[]],0,{2})
assert not trimcheck([[(1,-1)],[(0,1),(2,0)],[]],0,{2})
assert trimcheck([[(1,0)],[],[(2,-1)]],0,{1})
assert trimcheck([[(1,0),(2,-1)],[],[(2,-1)]],0,{1})
print(json.dumps(dict(half_partner_controls=n,category_transition_controls=checks,trim_controls=4,status='PASS')))
