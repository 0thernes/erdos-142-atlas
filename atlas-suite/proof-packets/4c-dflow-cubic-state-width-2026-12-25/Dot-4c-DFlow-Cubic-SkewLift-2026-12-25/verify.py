from pathlib import Path
from collections import Counter
import math,json
def prime(p):return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
def root(p):
    assert p%3==1
    z=next(z for z in range(2,p) if (z*z+z+1)%p==0)
    t=pow(z-1,-1,p)
    assert (3*t*t+3*t+1)%p==0
    return t
pair=0;lattice=0;cubic=0;cases=[]
for p in (7,13,19,31,37,61,97,1009,100003,1000003):
    assert prime(p) and p%3==1
    t=root(p);a=1;C=-6*a*t%p;assert C
    for d in range(-min(p,100),min(p,100)+1):
        u=t*d%p
        if u>p//2:u-=p
        if d or u:
            Q=d*d+3*d*u+3*u*u
            assert Q>0 and Q%p==0 and Q<=4*(d*d+u*u)
            assert 4*(d*d+u*u)>=p
            lattice+=1
    K=p//10
    eligible=[d for d in range(1,K+1) if K<=t*d%p<=p-1-K]
    if K*K>=400*p: assert 4*len(eligible)>=K
    for d in eligible:
        u=t*d%p
        assert 0<=u-d<u<u+d<p
        for b in (0,p//2,p-1):
            v=(a*u**3+b)%p;x=u+p*v
            y=x-d;z=x+d
            assert (z//p-a*(z%p)**3)%p==b
            assert (y//p-a*(y%p)**3)%p==(b+C*d**3)%p
            assert C*d**3%p
            pair+=1
    if p<=97:
        for h in range(1,p):
            # verify exact differencing polynomial and nonzero leading coefficient
            for x in range(p):
                diff=((x+h)**3-x**3)%p
                assert diff==(3*h*x*x+3*h*h*x+h**3)%p
                assert 3*h%p
                cubic+=1
    cases.append(dict(p=p,t=t,K=K,eligible=len(eligible),bound_nonvacuous=K*K>=400*p))
out=dict(status='PASS',short_pair_AP_checks=pair,positive_definite_lattice_checks=lattice,cubic_differencing_checks=cubic,cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
for c in cases:print(c)
