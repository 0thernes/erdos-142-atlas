from pathlib import Path
from random import Random
import math,json
import numpy as np
rng=Random(142)
def prime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
def iroot(n,k):
    lo,hi=0,n+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k<=n:lo=mid
        else:hi=mid
    return lo
def centered(x,p):
    return np.minimum(x%p,(-x)%p)
cases=[]; total=0; masks=0;random_checks=0
for r,base,s in [(1,100,3),(2,40,3),(3,20,3)]:
    p=base**(r+1)+1
    while not prime(p):p+=1
    D=(p-1)//4
    assert 4*D<p<8*D
    q=iroot(p,r+1); assert q==base and q>=2*(r+1)
    a=np.array([1]*s+[q**i for i in range(1,r+1)],dtype=np.int64)
    j=np.arange(1,D+1,dtype=np.int64)
    R=centered(j[:,None]*a[None,:],p)
    h=int(R.max(axis=1).min())
    assert 4*q*h>=p and h*q<=p
    total+=D*(r+s)
    witnesses=[]
    for i in range(1,r+1):
        num=p*(q//2); den=q**(i+1)
        ji=(2*num+den)//(2*den)
        assert 1<=ji<=D
        rr=[(ji*int(v))%p for v in a]
        # primary within 1/q of p/2; all other centered residues <= p/q
        assert q*abs(2*rr[s+i-1]-p)<=2*p
        assert all(q*min(v,p-v)<=p for idx,v in enumerate(rr) if idx!=s+i-1)
        witnesses.append(dict(i=i,j=ji,residues=rr));masks+=len(rr)
    random=[]
    for _ in range(8):
        fast=np.array([rng.randrange(p) for i in range(r)],dtype=np.int64)
        A=np.array([1]*s+fast.tolist(),dtype=np.int64)
        h2=int(centered(j[:,None]*A[None,:],p).max(axis=1).min())
        meets=D*(24*h2)**(r+1)>p**(r+1)
        random.append(dict(min_centered=h2,above_guaranteed_threshold=bool(meets)))
        random_checks+=D*len(A)
    cases.append(dict(p=p,D=D,r=r,s=s,q=q,exact_min_centered=h,mask_witnesses=witnesses,random_fast_observations=random))
out=dict(status='PASS',integer_recurrence_coordinate_checks=total,mask_coordinate_checks=masks,random_fast_coordinate_checks=random_checks,cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
for c in cases:print(c['D'],c['p'],c['r'],c['q'],c['exact_min_centered'])
