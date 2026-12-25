from itertools import product
from pathlib import Path
from random import Random
from fractions import Fraction
import math,json
rng=Random(142)
cells=0;unions=0;dist_checks=0;unsafe=0;safe_unions=0

def intervals(p,cuts):
    v=[0]+sorted(cuts)+[p]
    return [tuple(range(a,b)) for a,b in zip(v,v[1:])]

def order(p,a):
    return math.lcm(*(p//math.gcd(p,x) for x in a))

def centers(p,a,D):
    return [tuple((j*x)%p for x in a) for j in range(1,D+1)]

def check(p,a,D,parts,all_unions=False):
    global cells,unions,dist_checks,unsafe,safe_unions
    assert order(p,a)>D
    H=centers(p,a,D)
    # exact endpoint distribution for uneven interval lengths
    for P in parts:
        dist=[min(j,len(I)-1-j)+1 for I in P for j,x in enumerate(I)]
        for u in range(p+1):
            assert sum(z<=u for z in dist)<=2*len(P)*u
            dist_checks+=1
    C=[set(product(*I)) for I in product(*parts)]
    Lprod=math.prod(len(P) for P in parts)
    for I,Q in zip(product(*parts),C):
        lengths=[len(v) for v in I]
        b=[(v-1)//2 for v in lengths]
        cert=any(all(min(h,p-h)<=z for h,z in zip(hh,b)) for hh in H)
        wrapped=False;ordinary=False
        for x in Q:
            for h in H:
                y=tuple((u-v)%p for u,v in zip(x,h))
                z=tuple((u+v)%p for u,v in zip(x,h))
                if y in Q and z in Q:
                    wrapped=True
                    signed=tuple(v if 2*v<p else v-p for v in h)
                    if y==tuple(u-v for u,v in zip(x,signed)) and z==tuple(u+v for u,v in zip(x,signed)):
                        ordinary=True
        assert cert==ordinary
        assert not cert or wrapped
        Mprod=math.prod((p+((v+1)//2)-1)//((v+1)//2) for v in lengths)
        if not wrapped:
            assert Mprod>D
            assert D*len(Q)<3**len(a)*p**len(a)
        else:unsafe+=1
        if Mprod<=D:assert cert
        cells+=1
    if all_unions:
        for mask in range(1,1<<len(C)):
            S=set().union(*(Q for i,Q in enumerate(C) if mask>>i&1))
            valid=not any(tuple((u-v)%p for u,v in zip(x,h)) in S and tuple((u+v)%p for u,v in zip(x,h)) in S for x in S for h in H)
            if valid:
                safe_unions+=1
                assert D*len(S)<3**len(a)*Lprod*p**len(a)
                for x in S:
                    b=[min(u-I[0],I[-1]-u) for u,P in zip(x,parts) for I in P if u in I]
                    assert len(b)==len(a)
                    assert math.prod((p+b_i)//(b_i+1) for b_i in b)>D
            unions+=1
for p in (5,6,7,11):
    for _ in range(8):
        m=2; a=(1,rng.randrange(p));D=rng.randrange(1,p)
        parts=[intervals(p,rng.sample(range(1,p),rng.randrange(0,min(3,p)))) for i in range(m)]
        check(p,a,D,parts,True)
for p,D in [(31,20),(101,90)]:
    for _ in range(5):
        a=(1,rng.randrange(p))
        parts=[intervals(p,rng.sample(range(1,p),rng.randrange(1,4))) for i in range(2)]
        check(p,a,D,parts,False)
# Distinction when order<=D: singleton vector set has no distinct endpoints,
# but its word repeats at the order step.
p=6;a=(2,4);assert order(p,a)==3
out=dict(status='PASS',cells_checked=cells,unsafe_cells=unsafe,unions_checked=unions,safe_unions=safe_unions,endpoint_distribution_checks=dist_checks,orbit_order_negative_control=dict(p=p,a=a,order=3))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
