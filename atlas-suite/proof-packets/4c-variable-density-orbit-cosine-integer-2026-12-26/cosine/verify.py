from fractions import Fraction as F
from math import factorial
import json

def atan_bounds(z,n=48):
    S=sum(((-1)**j*z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
    R=z**(2*n+1)/F(2*n+1)
    return S,S+R # n even
p1,P1=atan_bounds(F(1,5));p2,P2=atan_bounds(F(1,239))
pi0,pi1=16*p1-4*P2,16*P1-4*p2
assert 3<pi0<pi1<4
# Round outward from the exact Machin enclosure to a fixed rational denominator.
den=10**30; pi0=F((pi0*den).__floor__(),den);pi1=F((pi1*den).__ceil__(),den)
cache={}
def cos_phase(a,N):
    key=(a%N,N)
    if key in cache:return cache[key]
    q=F(key[0],N);q=min(q,1-q);lo=2*q*pi0;hi=2*q*pi1
    # Interval sum Taylor terms + alternating tail bound; signs accounted for.
    L=F(0);U=F(0)
    for j in range(24):
        a0=lo**(2*j)/factorial(2*j);b0=hi**(2*j)/factorial(2*j)
        if j%2:L-=b0;U-=a0
        else:L+=a0;U+=b0
    # next term positive, magnitude <= hi^48/48!.
    U+=hi**48/factorial(48)
    assert L<=U and U-L<F(1,10**20)
    cache[key]=(L,U);return L,U
results=[]
for B,n,delta in [(8,3,F(1,8)),(12,3,F(1,12)),(16,3,F(1,16)),(24,3,F(1,24)),(12,4,F(1,12))]:
    N=B**n;a=int(B*(F(1,4)+delta));b=int(B*(F(3,4)-delta)); assert F(a,B)==F(1,4)+delta and F(b,B)==F(3,4)-delta
    D=[]
    for x in range(N):
        z=x;ok=True
        for _ in range(n):
            if not a<=z%B<b:ok=False;break
            z//=B
        if ok:D.append(x)
    assert len(D)==(b-a)**n
    # eta=sin(2pi delta)>=4delta for delta<=1/4 via chord. Use narrower bin w=delta/B^2.
    w=delta/B**2;bins={};uncertain=0
    for x in D:
        lo=hi=F(0)
        for j in range(n):
            l,u=cos_phase((B**j*x)%N,N);lo+=l;hi+=u
        # use lower endpoint; actual values differ by <=w+tiny <=2w, still safe
        assert hi-lo<w
        idx=lo//w;bins.setdefault(idx,[]).append(x)
    A=max(bins.values(),key=len);S=set(A)
    assert not any((a+c)%2==0 and (a+c)//2 in S for a in S for c in S if a<c)
    results.append(dict(B=B,n=n,delta=str(delta),N=N,digit_count=len(D),occupied_bins=len(bins),witness=A))
print(json.dumps(dict(cases=results,distinct_cos_enclosures=len(cache)),sort_keys=True,indent=2))
