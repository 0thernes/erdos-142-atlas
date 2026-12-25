"""Exact rational/integer checks. Analytic theorem in paper.tex."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod, factorial
from pathlib import Path
import json, random
# Standard rational pi enclosure; alternating Taylor on [0,pi].
PI_LO=F(314159265358979323846,10**20)
PI_HI=F(314159265358979323847,10**20)
# These are certified independently below by Machin's identity.
def atan_interval(q,n):
    val=sum((F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n)),F(0))
    nxt=F((-1)**n,(2*n+1)*q**(2*n+1))
    return min(val,val+nxt),max(val,val+nxt)
l5,h5=atan_interval(5,20); l239,h239=atan_interval(239,10)
assert PI_LO<16*l5-4*h239<16*h5-4*l239<PI_HI
S=10**12
def flo(x): return x.numerator//x.denominator
def cei(x): return -flo(-x)
@lru_cache(None)
def cosine(t):
    t=t%1;t=min(t,1-t)
    # Taylor with Lagrange remainder <= x^26/26! and pi jitter.
    x=2*t*PI_LO
    f=sum(((-1)**k*x**(2*k)/factorial(2*k) for k in range(13)),F(0))
    err=x**26/factorial(26)+2*t*(PI_HI-PI_LO)
    return flo((f-err)*S),cei((f+err)*S)
def coords(B):
    P=prod(B)
    Q=[prod(B[i:]) for i in range(len(B))]+[1]
    return P,Q
def digits(t,B,Q):
    return tuple(t//Q[i+1]%B[i] for i in range(len(B)))
def phase(t,x,Q,i): return x[i]+F(t,Q[i])
def score(t,x,Q,m):
    cs=[cosine(phase(t,x,Q,i)) for i in range(m)]
    return sum(x[0] for x in cs),sum(x[1] for x in cs)
def all_masks(t,x,Q,m,b):
    # Outer enclosure: provably excludes any point failing necessary mask.
    return all(F(cosine(phase(t,x,Q,i))[1],S)>=-F(3,b*b) for i in range(m))
def count_window(intervals,W):
    # Every interval with actual value in [v,v+W] has upper>=v lower<=v+W.
    # Max overlap of intervals [lower-W,upper] in variable v.
    events=[]
    for lo,hi in intervals:
        events.extend([(lo-W,+1),(hi,-1)])
    n=mx=0
    for _,delta in sorted(events,key=lambda e:(e[0],-e[1])):
        n+=delta;mx=max(mx,n)
    return mx
rng=random.Random(142)
r={'radix_bijections':0,'mask_step_coordinates':0,'short_return_coordinates':0,'shortest_step_cover':0,'partial_digit_fibres':0,'max_admissible_fibre':0,'outer_mask_bin_tests':0,'strict_lower_mask_points':0,'certified_periodic_words':[],'checked_AP_centres':0}
for B in [(16,16),(16,18),(18,16),(16,20,16),(18,16,20)]:
    m=len(B);P,Q=coords(B);b=min(B);M=max(B);i=B.index(M)
    for t in range(P):
        ds=digits(t,B,Q)
        assert all(0<=ds[k]<B[k] for k in range(m))
        assert sum(ds[k]*Q[k+1] for k in range(m))==t
        r['radix_bijections']+=1
    for k in range(m):
        j=Q[k]//2
        assert 1<=j<=P//2
        for l in range(m):
            v=F(j,Q[l])
            if l>k: assert v.denominator==1
            elif l==k: assert v==F(1,2)
            else: assert v<=F(1,2*b**(k-l))
            r['mask_step_coordinates']+=1
    j=Q[i+1]
    for k in range(m):
        v=F(j,Q[k])
        if k>i: assert v.denominator==1
        elif k==i: assert v==F(1,M)
        else: assert v<=F(1,M*b**(i-k))
        r['short_return_coordinates']+=1
    for j in range(1,P):
        k=max(k for k in range(m) if j%Q[k])
        assert j%Q[k+1]==0 and (F(j,Q[k])%1).denominator>1
        assert F(j,Q[k])%1>=F(1,B[k]) and F(j,Q[k])%1<=1-F(1,B[k])
        r['shortest_step_cover']+=1
    # Offsets include off-grid rationals, not just line through origin.
    for x in [tuple(F(0) for _ in B),tuple(F(rng.randrange(97),97) for _ in B)]:
        scores={t:score(t,x,Q,m) for t in range(P)}
        for t in range(P):
            if digits(t,B,Q)[i]!=0: continue
            intervals=[scores[t+d*Q[i+1]] for d in range(M)]
            mx=count_window(intervals, F(14*S,M*M))
            assert mx<=50
            r['partial_digit_fibres']+=1
            r['max_admissible_fibre']=max(r['max_admissible_fibre'],mx)
        cand=[scores[t] for t in range(P) if all_masks(t,x,Q,m,b)]
        mx=count_window(cand,F(14*S,M*M))
        bound=F(50*P,M)*(F(1,2)+F(5,b))**(m-1)
        assert mx<=bound
        r['outer_mask_bin_tests']+=1
        if m==2:
            # Strict positive mask and a rational width/T ensure exact AP gate.
            T=F(4,m*M*M)
            strict=[t for t in range(P) if all(F(cosine(phase(t,x,Q,k))[0],S)>=F(1,m) for k in range(m))]
            r['strict_lower_mask_points']+=len(strict)
            bins={}
            for t in strict:
                lo,hi=scores[t]
                n=flo(F(lo,S)/T)
                if F(hi,S)<(n+1)*T:
                    bins.setdefault(n,[]).append(t)
            A=set(max(bins.values(),key=len))
            for t in A:
                for j in range(1,P//2+1):
                    assert not ((t-j)%P in A and (t+j)%P in A)
                    r['checked_AP_centres']+=1
            r['certified_periodic_words'].append({'radices':B,'offsets':[str(v) for v in x],'count':len(A),'period':P,'cutoff':P//2,'selected':sorted(A)})
Path('result.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in r.items() if k!='certified_periodic_words'},indent=2))
print('certified_words',[(a['period'],a['count']) for a in r['certified_periodic_words']])
print('EXACT REPLAY PASS')
