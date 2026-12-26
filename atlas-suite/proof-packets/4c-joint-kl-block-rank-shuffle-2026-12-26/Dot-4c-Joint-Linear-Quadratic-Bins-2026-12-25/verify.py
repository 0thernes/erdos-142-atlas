"""Exact finite joint-score controls; asymptotic proof is in paper.tex."""
from collections import Counter
from math import gcd,ceil,isqrt
import random,json

def chars():
    controls=0;major=[]
    for q in range(1,97):
        for a in range(q):
            if gcd(a,q)!=1:continue
            for b in range(q):
                D=Counter((a*d*d+b*d)%q for d in range(q))
                large=[c for c,n in D.items() if 2*n>q]
                if large:
                    assert q in (1,2,3,6),(q,a,b,D)
                    if q in (2,6):assert a%2 and b%2
                    if q in (3,6):
                        r=(-b*pow(2*a,-1,3))%3
                        C={d for d in range(q) if (a*d*d+b*d)%q==large[0]}
                        assert C=={d for d in range(q) if d%3!=r}
                    major.append((q,a,b))
                controls+=1
    return controls,major

def trade(B,S):
    S=set(S);a=next(a for a in S if a+B//2 in S);u=next(u for u in S if u+1 in S)
    b=a+B//2;v=u+1;W=((b,u,a,v),(a,v,b,u),(b,v,a,u))
    assert Counter(W[0])==Counter(W[1])==Counter(W[2])
    p=[sum(d*B**i for i,d in enumerate(w)) for w in W]
    assert p[0]!=p[2] and p[0]+p[2]==2*p[1]
    return sum(W[0]),sum(d*d for d in W[0])

def convs(S,n):
    R=Counter({(0,0):1});out={0:R}
    D=[(d,d*d) for d in S]
    for m in range(1,n+1):
        T=Counter()
        for (u,v),c in R.items():
            for a,b in D:T[u+a,v+b]+=c
        R=T
        if m>=n-6:out[m]=R
    assert sum(R.values())==len(S)**n
    return out

def test(B,S,n):
    A=convs(S,n);N=A[n];peak=max(N.values())
    r,m=min(Counter({r:sum(d%3==r for d in S) for r in range(3)}).items(),key=lambda t:t[1])
    S0=[d for d in S if d%3!=r]
    use_dom=2*len(S0)>B and n*m**3<len(S)**3 # exact n^(-1/3) minority threshold
    if use_dom:
        T=convs(S0,n-4);u0,v0=trade(B,S0);minor=[d for d in S if d%3==r]
    else:u0,v0=trade(B,S);T=None;minor=[]
    def possible(U,V):
        if not use_dom:return (U-u0,V-v0) in A[n-4]
        if not minor:return (U-u0,V-v0) in T[n-4]
        k=(n*(1-r*r)-(V-2*r*U))%3
        d=minor[0]
        return (U-u0-k*d,V-v0-k*d*d) in T[n-4-k]
    P=[w for w,c in N.items() if c==peak];ok=sum(possible(*w) for w in P)
    C=[(u,v) for u,v in N if 20*abs(u*len(S)-n*sum(S))<=len(S)*n*B
        and 20*abs(v*len(S)-n*sum(d*d for d in S))<=len(S)*n*B*B]
    miss=[w for w in C if not possible(*w)]
    for U,V in N:assert (U-V)%2==0
    return dict(B=B,S=S,n=n,dominant_conditioning=use_dom,peak_bins=len(P),
                contaminated_peaks=ok,central_bins=len(C),central_missing=miss)

def primitive():
    D={};C=Counter();tests=0
    for p in range(1,100):
        for q in range(1,100):
            m=p*p+3*q*q;C[m]+=1
            if gcd(p,q)==1:
                assert gcd(q,m)==1
                t=p*pow(q,-1,m)%m
                assert (t*t+3)%m==0
                assert (m,t) not in D or D[m,t]==(p,q)
                D[m,t]=(p,q);tests+=1
    for m,k in C.items():
        d=sum(2 if m%j==0 and j*j!=m else 1 if m%j==0 else 0 for j in range(1,isqrt(m)+1))
        assert k<=d*d
    n=0
    for x in range(20):
        for y in range(20):
            for z in range(20):
                U=x+y+z;V=x*x+y*y+z*z
                assert (x+y-2*z)**2+3*(x-y)**2==6*V-2*U*U;n+=1
    return tests,len(C),n

def main():
    c,M=chars();p,d,i=primitive();rng=random.Random(142);R=[]
    for B in (8,10,12,14):
        for alpha in (60,75,90):
            S=sorted(rng.sample(range(B),max(B//2+1,ceil(B*alpha/100))))
            R.append(test(B,S,12))
        for r in range(3):
            S=[d for d in range(B) if d%3!=r]
            if len(S)>B//2:
                R.append(test(B,S,12))
                q=next((d for d in range(B) if d%3==r),None)
                if q is not None:R.append(test(B,sorted(S+[q]),12))
    assert 69**5>100**2*31**3
    print(json.dumps(dict(character_controls=c,exceptional_centers=M,
        primitive_root_controls=p,representation_counts=d,three_score_identities=i,
        finite_joint_instances=len(R),peak_bins=sum(r['peak_bins'] for r in R),
        contaminated_peaks=sum(r['contaminated_peaks'] for r in R),
        central_bins=sum(r['central_bins'] for r in R),
        central_padded=sum(r['central_bins']-len(r['central_missing']) for r in R),
        finite_results=R),indent=2))
if __name__=='__main__':main()
