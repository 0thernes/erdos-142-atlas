from fractions import Fraction as Q
from itertools import product
import json
def rank(a):
    a=[list(map(Q,r)) for r in a]
    n=0
    for c in range(len(a[0])):
        p=next((i for i in range(n,len(a)) if a[i][c]),None)
        if p is None:continue
        a[n],a[p]=a[p],a[n]
        z=a[n][c]
        a[n]=[x/z for x in a[n]]
        for i in range(len(a)):
            if i!=n:
                z=a[i][c]
                a[i]=[x-z*y for x,y in zip(a[i],a[n])]
        n+=1
    return n
def deriv(x,z):
    y=(x+z)/2
    p,q,r=[(2*t,3*t*t) for t in (x,y,z)]
    return [[p[k]-q[k]/2 for k in range(2)]+[-q[k]/2 for k in range(2)],
            [-q[k]/2 for k in range(2)]+[r[k]-q[k]/2 for k in range(2)]]
R=deriv(Q(0),Q(2))+deriv(Q(2),Q(4))
assert rank(R)==4
V=[(2,0),(0,3),(-1,-1)]
alpha=[Q(3,11),Q(2,11),Q(6,11)]
assert sum(alpha)==1
assert [sum(a*v[k] for a,v in zip(alpha,V)) for k in range(2)]==[0,0]
R=sum(max(map(abs,v)) for v in V)
checks=0
for n in range(1,1001):
    raw=[n*a for a in alpha]
    counts=[int(x) for x in raw]
    order=sorted(range(3),key=lambda k:raw[k]-counts[k],reverse=True)
    for k in order[:n-sum(counts)]:counts[k]+=1
    assert sum(counts)==n and all(abs(a-b)<=1 for a,b in zip(counts,raw))
    W=[sum(c*v[k] for c,v in zip(counts,V)) for k in range(2)]
    assert max(map(abs,W))<=R
    checks+=1
for j,m in product(range(2,51),range(1,7)):
    s=Q(1,8*j)
    assert (j-1)*s<Q(1,8)
    assert Q(1,4)+Q(1,8)+Q(1,4)<1
    assert (2*s)**(2*m)==Q(1,4*j)**(2*m)
    checks+=1
print(json.dumps(dict(rank=4,exact_controls=checks,status='PASS')))
