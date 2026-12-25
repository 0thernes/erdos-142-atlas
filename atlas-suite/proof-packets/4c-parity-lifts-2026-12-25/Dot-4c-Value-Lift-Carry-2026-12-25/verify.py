from pathlib import Path
from math import isqrt
import json,numpy as np
P=Path(__file__).parent
R=json.loads((P/"cap.json").read_text());M=R["modulus"];A=set(R["values"]);V=np.array(sorted(A),dtype=np.int64)
def req(b,m):
    if not b:raise AssertionError(m)
req(M==15**6 and len(A)==9491 and all(v%2==1 for v in A),"source cap/parity")
T=np.zeros(M,dtype=bool);T[V]=True
for y in V:
    z=(2*y-V)%M
    req(not np.any(T[z]&(V!=y)),"source cyclic cap")
# Exact counts of shifted tag triples.
shifted={}
for c in (-1,1):
    count=0
    for y in V:count+=int(np.count_nonzero(T[(2*y-V-c)%M]))
    shifted[str(c)]=count
def delta(w):return w[0]+w[2]-2*w[1]
def energy(w):return w[0]**2+w[2]**2-2*w[1]**2
def shift(w,h):return tuple(x+h for x in w)
Rp=(9536479,10965625,12394770);Rn=(11088151,11935602,12783054)
req(delta(Rp)==-1 and delta(Rn)==1,"return equations")
req(all(x%M in A for x in Rp+Rn),"return residues")
h=(energy(Rp)+energy(Rn))//(2*M);req(h==242360 and energy(Rp)+energy(Rn)==2*M*h,"energy divisibility")
Rps=shift(Rp,M*h);req(energy(Rps)+energy(Rn)==0 and delta(Rps)==-1,"balanced returns")
qmin=h+2
a=min(A)
def lift(w):return tuple(a+M*x for x in w)
def four(q):
    # Exact finite oracle for the regression only; analytic existence uses
    # the classical four-square theorem. Pair sums require O(q) cheap work.
    S={}
    for x in range(isqrt(q)+1):
        for y in range(x,isqrt(q-x*x)+1):S.setdefault(x*x+y*y,(x,y))
    for k,t in S.items():
        if q-k in S:return t+S[q-k]
    raise AssertionError("four square failed")
def odd_starts(q):
    f=four(q);req(sum(v*v for v in f)==q,"four square")
    x,y,z,w=f
    d=tuple(abs(v) for v in (x+y+z+w,x+y-z-w,x-y+z-w,x-y-z+w))
    req(all(v%2==1 and 0<v<=q-2 for v in d) and sum(v*v for v in d)==4*q,"Hadamard odd squares")
    # Positives use y+ range 0..(q-d-2)//2, negatives y- range
    # (q+d)//2..q-1. Need sum(y-)-sum(y+)=q+1.
    up=[(q-v-2)//2 for v in d[:2]];lo=[(q+v)//2 for v in d[2:]]
    yp=up.copy();yn=lo.copy()
    target=q+1;cur=sum(yn)-sum(yp);req(cur<=target<=2*(q-1),"midpoint feasibility")
    gap=target-cur
    for i in range(2):
        change=min(gap,yp[i]);yp[i]-=change;gap-=change
    for i in range(2):
        change=min(gap,q-1-yn[i]);yn[i]+=change;gap-=change
    req(gap==0 and sum(yn)-sum(yp)==target,"midpoint adjustment")
    W=[]
    for i,y in enumerate(yp):W.append(((2*y+q-d[i])//2,y,(2*y+q+d[i])//2))
    for i,y in enumerate(yn):W.append(((2*y-q-d[2+i])//2,y,(2*y-q+d[2+i])//2))
    req(all(0<=x<q for w in W for x in w) and [delta(w) for w in W]==[q,q,-q,-q],"odd start digit constraints")
    req(sum(energy(w) for w in W)==0,"odd start energy")
    return W,{"four_squares":f,"odd_separations":d,"positive_midpoints":yp,"negative_midpoints":yn}
def make(q):
    req(q>=qmin,"q threshold")
    B=M*q
    if q%2==0:
        k=q//2;W=[(k,0,k),(0,k,0)];evidence={}
    else:W,evidence=odd_starts(q)
    req(sum(delta(w) for w in W)==0 and sum(energy(w) for w in W)==0,"start balances")
    starts=[lift(w) for w in W]
    req(sum(energy(w) for w in starts)==0,"lift energy")
    cycles=[]
    for w in starts:
        c=delta(w)//B;req(c in (-1,1) and delta(w)==B*c,"outgoing carry")
        ret=Rps if c==1 else Rn
        req(delta(ret)==-c and all(0<=x<B and x%M in A for x in w+ret),"cycle")
        # Each two-digit cycle is an exact integer AP.
        v=[x+B*y for x,y in zip(w,ret)]
        req(delta(v)==0 and v[0]!=v[2],"cycle AP")
        cycles.append((w,ret))
    req(sum(energy(w)+energy(r) for w,r in cycles)==0,"cycle energy balance")
    digits=[]
    for w,r in cycles:digits.extend((w,r,w[::-1],r[::-1]))
    X,Y,Z=tuple(zip(*digits))
    ints=[sum(x*B**i for i,x in enumerate(w)) for w in (X,Y,Z)]
    scores=[sum(x*x for x in w) for w in (X,Y,Z)]
    req(ints[0]+ints[2]==2*ints[1] and ints[0]!=ints[2] and len(set(scores))==1,"global proper same-score AP")
    req(all(0<=x<B and x%M in A for w in (X,Y,Z) for x in w),"global digits")
    c=0;path=[0]
    for w in digits:
        u=c+delta(w);req(u%B==0,"carry integer");c=u//B;req(c in (-1,0,1),"carry state");path.append(c)
    req(c==0,"carry terminal")
    return {"q":q,"B":B,"dimension":len(X),"digits":[X,Y,Z],"square_score":scores[0],"integers":ints,"carry":path,**evidence}
rows=[make(q) for q in (242362,242363,242364,242365,300000,300001,500000,500001)]
# For q>=4, verify the directed state graph on -1,0,1 is complete.
# For c=0 choose identical tags. For c=±1 choose fixed return tag triple,
# whose quotient equation has h=(delta(tags)+c)/M in {-1,1}.
reach=[]
for q in (4,5,10,242362):
    B=M*q
    for c in (-1,0,1):
        tags=(a,)*3 if c==0 else tuple(x%M for x in (Rp if c==1 else Rn))
        h0=(delta(tags)+c)//M;req(delta(tags)+c==M*h0,"tag carry residue")
        for nextc in (-1,0,1):
            target=q*nextc-h0
            # Any delta in [-2(q-1),2(q-1)] realized with quotient digits.
            if target>=0:t=(min(target,q-1),0,max(0,target-(q-1)))
            else:
                # Complement digits of a positive-difference triple.
                d=-target;s=(min(d,q-1),0,max(0,d-(q-1)));t=tuple(q-1-x for x in s)
            req(all(0<=x<q for x in t) and delta(t)==target,"quotient reach")
            w=tuple(v+M*x for v,x in zip(tags,t))
            req(c+delta(w)==B*nextc,"reachable edge")
            reach.append({"q":q,"in":c,"out":nextc,"digits":w})
parity_edges={str(b):[(c,d) for c in (-1,0,1) for d in (-1,0,1) if (c-b*d)%2==0] for b in (0,1)}
req(parity_edges["0"]==[(0,-1),(0,0),(0,1)] and parity_edges["1"]==[(-1,-1),(-1,1),(0,0),(1,-1),(1,1)],"parity transition")
out={"parity_guard_allowed_edges":parity_edges,"scope":"Bare full residue lift of one actual cyclic cap; same-square-score AP for all sufficiently large integer q; not arbitrary selected subfibers or 4c obstruction",
     "source_cap_ordered_pair_checks":len(A)*(len(A)-1),"shifted_tag_triples":shifted,"balanced_return_shift":h,
     "return_plus":Rp,"return_minus":Rn,"shifted_return_plus":Rps,"q_min":qmin,
     "sample_witnesses":rows,"reachable_state_examples":reach}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({"source_cap":len(A),"shifted":shifted,"qmin":qmin,"witness_dimensions":[(r["q"],r["dimension"]) for r in rows],"reach":len(reach)}))