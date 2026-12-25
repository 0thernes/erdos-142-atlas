from pathlib import Path
from math import isqrt
from itertools import product
import json
P=Path(__file__).parent
def req(b,m):
    if not b:raise AssertionError(m)
# Independent exact nonnegative four-square witnesses by pair sums.
N=35**2
two={}
for a in range(isqrt(N)+1):
    for b in range(isqrt(N-a*a)+1):two.setdefault(a*a+b*b,(a,b))
four={}
for j in range(N+1):
    k=next(k for k in two if 0<=j-k and j-k in two)
    w=two[k]+two[j-k]
    req(sum(a*a for a in w)==j and all(0<=a<=isqrt(j) for a in w),"four-square witness")
    four[j]=w
def make(q,d,m,L,t):
    req(q>=3 and d>=15 and 1<=m<=q//2,"parameters")
    L0=8*m*m+6;r=L-L0
    req(0<=r<=(d-15)*q*q and 2<=t<=2*m*m+1,"score interval")
    if t%2==0:j=t//2;odd=False
    else:j=(t-3)//2;odd=True
    a=four[j];req(all(x<=m for x in a),"core displacement")
    y=[m]*8+[2,1,1];h=[x for z in a for x in (z,-z)]+([1,-1,-1] if odd else [0,0,0])
    n,r0=divmod(r,q*q);tail=[q]*n+list(four[r0]);tail +=[0]*(d-11-len(tail))
    req(len(tail)==d-11 and all(0<=x<=q for x in tail),"tail digit/count")
    y+=tail;h+=[0]*len(tail)
    x=[a-b for a,b in zip(y,h)];z=[a+b for a,b in zip(y,h)]
    W=(x,y,z);scores=[sum(v*v for v in w) for w in W]
    req(all(len(w)==d and all(0<=a<=q for a in w) for w in W),"box")
    req(sum(a*b for a,b in zip(y,h))==0 and sum(v*v for v in h)==t,"dot/gap")
    req(scores==[L+t,L,L+t] and x!=z,"score")
    B=2*q+1;A=[sum(2*v*B**i for i,v in enumerate(w)) for w in W]
    req(A[0]+A[2]==2*A[1] and A[0]!=A[2],"encoded AP")
    return {"q":q,"d":d,"m":m,"L":L,"t":t,"scaled_words":W,"scaled_scores":scores,"actual_digit_scores":[4*s for s in scores],"integers":A}
# Exact exhaustive central range for q<=10, d15..18.
central=0;samples=[]
for q in range(3,11):
    m=q//2;L0=8*m*m+6
    for d in range(15,19):
        for L in range(L0,L0+(d-15)*q*q+1):
            for t in range(2,2*m*m+2):
                r=make(q,d,m,L,t);central+=1
                if q in (3,7,10) and d in (15,18) and L==L0+(d-15)*q*q and t in (2,3,2*m*m+1):samples.append(r)
# Lower-tail variable m refinement. Every level, extreme even/odd gaps, q9..35, d16 and20.
lower=0
for q in range(9,36):
    for d in (16,20):
        for L in range(14,8*(q//2)**2+6):
            m=isqrt((L-6)//8)
            req(1<=m<=q//2 and L-(8*m*m+6)<=q*q,"variable midpoint")
            for t in sorted({2,3,2*m*m,2*m*m+1}):
                make(q,d,m,L,t);lower+=1
# Independent exact packing formula for forbidden gaps 2..T.
# Any selected sorted sequence breaks into consecutive clusters of size<=2.
# Brute-force all small windows validates min span formula.
packing=0
for T in range(2,9):
    for n in range(1,17):
        # DP by selecting next gap either 1 (if previous gap not 1) or >=T+1.
        max_pack=max(s for s in range(1,n+1) if s+T*((s+1)//2-1)<=n)
        # Independent enumeration for n<=12.
        if n<=12:
            best=0
            for mask in range(1<<n):
                a=[i for i in range(n) if mask>>i&1]
                if len(a)<=best:continue
                if all(not 2<=z-x<=T for i,x in enumerate(a) for z in a[i+1:]):best=len(a)
            req(best==max_pack,"packing formula")
        req(max_pack<=2*((n+T)//(T+1)),"window bound");packing+=1
for q in range(3,1000):
    m=q//2
    req(q*q<=5*(m*m+1),"window constant")
out={"scope":"Actual integer APs between two COMPLETE all-even parity scaled score levels, central/lower intervals only; no arbitrary subfiber or global 4c disproof",
     "four_square_remainders":N+1,"central_exhaustive_witnesses":central,"lower_tail_refinement_controls":lower,
     "packing_formula_controls":packing,"sample_witnesses":samples}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({k:v for k,v in out.items() if k!="sample_witnesses"}))