from fractions import Fraction as F
from random import Random
from math import isqrt
import json
rng=Random(142)
def choose4(r,M):
    # Find four squares by ordered pairs bounded by sqrt(r), deterministic.
    tab={}
    for a in range(isqrt(r)+1):
        for b in range(a,isqrt(r-a*a)+1):tab[a*a+b*b]=(a,b)
    for x,p in tab.items():
        if r-x in tab:return p+tab[r-x]
    raise AssertionError
cases=0
for B,L in ((1600,16384),(2048,32768)):
    M=(3*B//4-1)//2; R=isqrt(256*L)
    if R*R<256*L:R+=1
    f=L-R
    for u in (F(1,8),F(1,4),F(1,2),F(3,4),F(7,8)):
        T=int(u*L*M*M);mu=F(2*T-R*M*M,2*f)
        ell=max(1,int(M/100))
        # O(1) exact closed formula for consecutive-window squared mean.
        mean=lambda a:F(ell*a*a+a*ell*(ell-1)+(ell-1)*ell*(2*ell-1)//6,ell)
        lo=0;hi=M-ell+1
        while lo+1<hi:
            m=(lo+hi)//2
            if mean(m)<mu:lo=m
            else:hi=m
        start=min((lo,hi),key=lambda a:abs(mean(a)-mu));assert abs(mean(start)-mu)<=2*M+1
        for _ in range(3):
            free=[rng.randrange(start,start+ell)for i in range(f)]
            rem=T-sum(x*x for x in free);assert 0<=rem<=(R-4)*M*M
            h,q=divmod(rem,M*M);tail=[M]*h+list(choose4(q,M))+[0]*(R-h-4)
            out=free+tail;assert len(out)==L and min(out)>=0 and max(out)<=M and sum(x*x for x in out)==T
            cases+=1
assert 2**435>3**272
print(json.dumps(dict(independent_exact_padding_completions=cases,threshold_integer_comparison=True,status='PASS')))
