from pathlib import Path
from math import isqrt
from functools import lru_cache
import json,random
P=Path(__file__).parent
def req(b,m):
    if not b:raise AssertionError(m)
def m0(q,d):
    m=isqrt(32*q//d)
    while d*m*m<32*q:m+=1
    return m
def V0(U,d):
    m,r=divmod(U,d);return d*m*m+r*(2*m+1)
def F(U,q,d):return 2*q*U-V0(U,d)
def threshold(q,d):return max(4*q*d,2*q*(d*m0(q,d)+2))
@lru_cache(None)
def four(j):
    for a in range(isqrt(j)+1):
        for b in range(isqrt(j-a*a)+1):
            v=j-a*a-b*b
            for c in range(isqrt(v)+1):
                e=isqrt(v-c*c)
                if e*e==v-c*c:return (a,b,c,e)
    raise AssertionError("four squares")
def choose_U(D,q,d,C):
    req(d>=max(36,8*(C+1)) and q>=4 and threshold(q,d)<=D<=C*q*q,"high parameters")
    uhi=C*q+((D-C*q)%2)
    req(uhi//d+1<=q/2 and F(uhi,q,d)>=D,"upper endpoint")
    lo=0;hi=(uhi-D%2)//2
    while lo<hi:
        mid=(lo+hi)//2;U=D%2+2*mid
        if F(U,q,d)>=D:hi=mid
        else:lo=mid+1
    U=D%2+2*lo
    req(U>=d*m0(q,d)+2 and U>=2 and F(U-2,q,d)<D<=F(U,q,d),"minimal parity U")
    req(0<=F(U,q,d)-D<=4*q and (F(U,q,d)-D)%2==0,"overlap")
    return U
def make(D,q,d,C,t=None):
    U=choose_U(D,q,d,C);m,r=divmod(U,d)
    req(m>=m0(q,d) and m*4*q*d>=D and m+1<=q/2,"mean bound")
    z=[m]*(d-r)+[m+1]*r
    pairs=[(i,i+1) for i in range(0,d-r-1,2)]+[(i,i+1) for i in range(d-r,d-1,2)]
    req(len(pairs)>=(d-2)//2,"equal pairs")
    core=pairs[:4];tail=pairs[4:];l=len(tail)//4
    req(16*l>=d and 2*l*m*m>=4*q,"tail capacity")
    J=(F(U,q,d)-D)//2
    for k in range(l):
        j=min(J,m*m);J-=j;aa=four(j);req(max(aa)<=m,"tail square")
        for (i,b),a in zip(tail[4*k:4*k+4],aa):
            z[i]+=a;z[b]-=a
    req(J==0 and all(0<=a<=q for a in z) and sum(z)==U,"tail assignment")
    req(sum(2*q*a-a*a for a in z)==D,"deficit exact")
    if t is None:t=2*m*m
    req(t%2==0 and 2<=t<=2*m*m,"gap")
    h=[0]*d
    for (i,b),a in zip(core,four(t//2)):h[i]=a;h[b]=-a
    y=[q-a for a in z];x=[v+a for v,a in zip(y,h)];w=[v-a for v,a in zip(y,h)]
    req(all(0<=v<=q for word in (x,y,w) for v in word),"box")
    req(sum(h)==0 and sum(a*b for a,b in zip(y,h))==0,"orthogonality")
    scores=[sum(v*v for v in word) for word in (x,y,w)]
    req(scores==[d*q*q-D+t,d*q*q-D,d*q*q-D+t],"levels")
    B=2*q+1;ints=[sum(2*v*B**i for i,v in enumerate(word)) for word in (x,y,w)]
    req(ints[0]+ints[2]==2*ints[1] and ints[0]!=ints[2],"proper AP")
    return {"q":q,"d":d,"C":C,"D":D,"gap":t,"slack_sum":U,"m":m,"tail_groups":l,"scores":scores,"words":[x,y,w],"integers":ints}
rng=random.Random(2026);rows=[];controls=0;nonempty=0
# Exhaust shallow interval q=100,d128 where high range is nonempty, plus
# boundary/sampled controls across growing q,d and several tail widths.
C=15;q=100;d=128;S=threshold(q,d)
for D in range(S,C*q*q+1):
    w=make(D,q,d,C,2);controls+=1
    if D in (S,C*q*q):rows.append(w)
for C in (1,5,15,20):
    for q in (80,100,200,500,1000,2000):
        for d in (128,160,256,512):
            if d<max(36,8*(C+1)):continue
            S=threshold(q,d)
            if S>C*q*q:continue
            nonempty+=1
            for D in sorted({S,min(S+1,C*q*q),C*q*q,*[rng.randint(S,C*q*q) for _ in range(8)]}):
                U=choose_U(D,q,d,C);m=U//d
                for t in sorted({2,2*m*m,2*rng.randint(1,m*m)}):
                    w=make(D,q,d,C,t);controls+=1
                    if D in (S,C*q*q) and t==2*m*m:rows.append(w)
# Exact high-tail window bound check (integer ceiling) and low cardinality
# weak-composition inequality on parameter grid.
packing=0
for C in (1,5,15,20):
    for q in range(4,1000,7):
        for d in (128,160,256,512):
            if d<max(36,8*(C+1)):continue
            S=threshold(q,d)
            req(S<=q*(8*d+12*isqrt(q*d)+12),"low threshold bound")
            if S>C*q*q:continue
            R=S;K=0;windows=0
            while R<=C*q*q:
                T=R*R//(8*q*q*d*d);req(T>=2,"window gap")
                n=min(R,C*q*q-R+1);K+=2*((n+T)//(T+1));windows+=1;R*=2
            # Exact rational bound on the geometric sum.
            req((K-2*windows)*S<=32*q*q*d*d,"dyadic count")
            packing+=1
out={"scope":"Complete all-even score level unions, high deficit tail D<=C q² with d>=max(36,8(C+1)); no proper subfiber or global 4c claim",
     "exact_high_tail_witness_controls":controls,"nonempty_sample_parameter_pairs":nonempty,
     "packing_and_threshold_controls":packing,"representative_witnesses":rows}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({k:v for k,v in out.items() if k!="representative_witnesses"}))