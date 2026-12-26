"""Exact finite norm convolutions and arithmetic controls; not asymptotic proof."""
from math import gcd,isqrt,ceil,log
from fractions import Fraction as F
from collections import Counter
import random,json

def val(B,w):return sum(a*B**i for i,a in enumerate(w))
def trade(B,S,M=0):
    S=set(S);b=B//2
    a=next(d for d in S if d+b in S);u=next(d for d in S if d+1 in S)
    t=a+b;v=u+1
    W=((t,u,a,v),(a,v,t,u),(t,v,a,u))
    x,y,z=(val(B,w) for w in W)
    assert x!=z and x+z==2*y
    assert Counter(W[0])==Counter(W[1])==Counter(W[2])
    return sum((d-M)**2 for d in W[0]),W

def test_bin(B,S,n,M=0):
    c=Counter((d-M)**2%3 for d in S);r,m=c.most_common(1)[0]
    minor=len(S)-m
    use_dominant=minor*minor*n<len(S)*len(S) and 2*m>B
    S0=[d for d in S if (d-M)**2%3==r] if use_dominant else S
    Q0,W=trade(B,S0,M)
    if use_dominant:assert Q0%3==4*r%3
    sq=[(d-M)**2 for d in S];P=[1];lower=None
    for i in range(1,n+1):
        R=[0]*(len(P)+max(sq))
        for d in sq:
            for j,c in enumerate(P):R[j+d]+=c
        P=R
        if i==n-4:lower=P
    assert sum(P)==len(S)**n and sum(lower)==len(S)**(n-4)
    peak=max(P);targets=[q for q,v in enumerate(P) if v==peak]
    positive=[q for q in targets if 0<=q-Q0<len(lower) and lower[q-Q0]]
    central=[q for q,v in enumerate(P) if v and 50*abs(len(S)*q-n*sum(sq))<=len(S)*n*B*B]
    central_bad=sum(0<=q-Q0<len(lower) and bool(lower[q-Q0]) for q in central)
    safe_max=max((v for q,v in enumerate(P) if not(0<=q-Q0<len(lower) and lower[q-Q0])),default=0)
    err=max(abs(v-len(S)**4*(lower[q-Q0] if 0<=q-Q0<len(lower) else 0)) for q,v in enumerate(P))
    # Include any shifted support beyond total n digit-square range: cannot
    # occur since Q0 is the norm of four allowed digits.
    assert Q0+len(lower)<=len(P)
    return dict(B=B,s=len(S),support=S,center=M,n=n,dominant_trade=use_dominant,peak_targets=targets,
                contaminated_peak_targets=positive, central_targets=len(central),
                contaminated_central_targets=central_bad,
                central_missing=[q for q in central if not(0<=q-Q0<len(lower) and lower[q-Q0])],
                safe_max_count=safe_max,peak_count=peak,
                normalized_uniform_error_times_B2n=[err*B*B*n,len(S)**n])

def arithmetic():
    congr=0;orth=0;space=0
    for q in range(2,1001):
        C=Counter(x*x%q for x in range(q))
        if q!=3:assert 2*max(C.values())<=q
        else:assert max(C.values())==2
        congr+=1
    for q in range(1,129):
        for a in range(q):
            if gcd(a,q)!=1:continue
            assert sum(2*a*h%q==0 for h in range(q))<=2;orth+=1
            # 2t reduced denominator q' and exact spacing for differences
            # at most q'/4 under permitted |2beta|≤2/q'^2.
            gp=gcd(2*a,q);qq=q//gp;aa=2*a//gp
            for d in range(1,qq//4+1):
                r=F(aa*d,qq)
                r=r-r.numerator//r.denominator
                dist=min(r,1-r)
                assert dist-F(2*d,qq*qq)>=F(1,2*qq)
                space+=1
    assert 58**3>100*42**2
    return congr,orth,space

def two_square_controls():
    from math import isqrt
    pairs=Counter();roots={};n=0
    for x in range(1,90):
        for y in range(1,90):
            N=x*x+y*y;pairs[N]+=1
            if gcd(x,y)==1:
                t=x*pow(y,-1,N)%N
                assert t*t%N==N-1
                assert (N,t) not in roots or roots[N,t]==(x,y)
                roots[N,t]=(x,y);n+=1
    for N,k in pairs.items():
        d=sum(2 if N%j==0 and j*j!=N else 1 if N%j==0 else 0 for j in range(1,isqrt(N)+1))
        assert k<=d*d
    return n,len(pairs)
def main():
    rng=random.Random(142);data=[]
    for B in (8,12,16,20,24,28):
        for alpha_num in (60,75,90):
            s=max(B//2+1,ceil(B*alpha_num/100))
            S=sorted(rng.sample(range(B),s))
            n=max(8,round(2*log(B)/(-log(s/B)))) if s<B else 14
            n=min(n,28)
            data.append(test_bin(B,S,n))
            data.append(test_bin(B,S,n,B//2))
        S=[d for d in range(B) if d%3]
        if len(S)>B//2:
            data.append(test_bin(B,S,min(28,max(8,round(2*log(B)/(-log(len(S)/B)))))))
            if 0 not in S:data.append(test_bin(B,sorted(S+[0]),14))
    a,b,c=arithmetic();e,f=two_square_controls()
    print(json.dumps(dict(square_residue_controls=a,gauss_orthogonality_controls=b,
          spacing_controls=c,finite_convolution_instances=len(data),
          peak_bins_checked=sum(len(d['peak_targets']) for d in data),
          contaminated_peak_bins=sum(len(d['contaminated_peak_targets']) for d in data),
          central_targets_checked=sum(d['central_targets'] for d in data),
          contaminated_central_targets=sum(d['contaminated_central_targets'] for d in data),
          primitive_root_controls=e,two_square_count_controls=f,
          finite_results=data),indent=2))

if __name__=='__main__':main()
