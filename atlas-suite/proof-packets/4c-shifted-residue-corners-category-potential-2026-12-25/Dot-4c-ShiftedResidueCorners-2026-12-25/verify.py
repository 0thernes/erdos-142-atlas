from itertools import product
from random import Random
import json
rng=Random(79942)
def options(B,r,b,p):
    L=B//2
    return range(b*L+p,(b+1)*L,r)
def wit(B,r,bs,ps,c,cc):
    for x in options(B,r,bs[0],ps[0]):
        for y in options(B,r,bs[1],ps[1]):
            z=2*y-x+B*cc-c
            if z in options(B,r,bs[2],ps[2]):return x,y,z
    return None
local=0;apchecks=0;negative=0
for r in (1,2,3,4):
    B=8*r
    for bs in product((0,1),repeat=3):
        for ps in product(range(r),repeat=3):
            for c,cc in product((-1,0,1),repeat=2):
                expected=abs(bs[0]+bs[2]-2*bs[1]-2*cc)<=1 and (ps[0]+ps[2]-2*ps[1]+c)%r==0
                assert (wit(B,r,bs,ps,c,cc) is not None)==expected
                local+=1
    for n in range(1,11):
        for _ in range(20):
            b=[rng.randrange(2) for i in range(n)]
            bp=[rng.randrange(2) for i in range(n)]
            p=[rng.randrange(r) for i in range(n)]
            pp=[(a+x-y)%r for a,x,y in zip(p,b,bp)]
            if b==bp:continue
            c=[0]+[a-e for a,e in zip(b,bp)]+[0]
            vals=[]
            for i in range(n+1):
                bs=(b[i],bp[i],bp[i]) if i<n else (0,0,0)
                ps=(0,0,0) if i==0 else (p[i-1],pp[i-1],pp[i-1])
                w=wit(B,r,bs,ps,c[i],c[i+1]);assert w is not None
                vals.append(w)
            X,Y,Z=[sum(row[k]*B**i for i,row in enumerate(vals)) for k in range(3)]
            assert X+Z==2*Y and X!=Z
            apchecks+=1
for n in range(1,8):
    r=2;B=16;C={(b,b) for b in range(1<<n)}
    assert all((b^h,p) not in C for b,p in C for h in range(1,1<<n))
    # all-negative label pair 0^n vs 1^n
    c=[0]+[-1]*n+[0]; vals=[]
    for i in range(n+1):
        bs=(0,1,1) if i<n else (0,0,0)
        ps=(0,0,0) if i==0 else (0,1,1)
        w=wit(B,r,bs,ps,c[i],c[i+1]);assert w is not None
        vals.append(w)
    X,Y,Z=[sum(row[k]*B**i for i,row in enumerate(vals)) for k in range(3)]
    assert X+Z==2*Y and X!=Z
    negative+=1
assert 39**2*8>4**6
print(json.dumps(dict(local_transition_controls=local,proper_integer_AP_controls=apchecks,diagonal_cornerfree_allnegative_controls=negative,status='PASS')))
