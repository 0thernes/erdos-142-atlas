from pathlib import Path
from itertools import accumulate
from collections import Counter
import json
P=Path(__file__).parent
def req(b,m):
    if not b:raise AssertionError(m)
def delta(w):return w[0]+w[2]-2*w[1]
def enc(w,B):return sum(x*B**i for i,x in enumerate(w))
def prefix(w):return list(accumulate(w))
def Q(w):return sum(x*x for x in prefix(w))
def Qs(w):return Q(w[::-1])
def L(w):return sum(prefix(w))
def pair(v,C,order):
    X=(1,v,0);Y=(v,0,1);Z=(0,v,1)
    a=(X,Y,Z);b=tuple(tuple(C-x for x in w) for w in a)
    return tuple(x+y if order=="+-" else y+x for x,y in zip(a,b))
def spec(v):return ((v,"+-"),(v,"-+"),(v+2,"-+"),(v+4,"+-"),(2*v-2,"+-"))
def expected(v):
    return [4*v*v-2*v,-8*v*v+10*v,-8*v*v-6*v+12,4*v*v+14*v-24,8*v*v-16*v+12]
def make(v):
    B=2*v-1;Ps=[pair(v,C,s) for C,s in spec(v)]
    es=expected(v);H=0
    for W,e in zip(Ps,es):
        req(all(0<=x<B for w in W for x in w),"digit bounds")
        req(delta(tuple(enc(w,B) for w in W))==0 and W[0]!=W[2],"pair AP")
        req(Counter(W[0])==Counter(W[1])==Counter(W[2]),"histogram")
        req(L(W[0])==L(W[1])==L(W[2]),"prefix linear")
        req(delta(tuple(Q(w) for w in W))==e,"pair polynomial")
        # Check the pair's second difference after arbitrary common offsets.
        for off in (0,1,B,2*B+H,17*B):
            q=[sum((off+x)**2 for x in prefix(w)) for w in W]
            req(delta(q)==e,"offset invariance")
        H+=sum(W[0])
    req(sum(es)==0,"polynomial sum")
    W=tuple(tuple(x for pairW in Ps for x in pairW[c]) for c in range(3))
    req(len(W[0])==30 and delta(tuple(Q(w) for w in W))==0,"30-digit cancellation")
    req(len({L(w) for w in W})==1,"30-digit linear")
    T=tuple(W[i]+W[2-i] for i in range(3))
    ints=tuple(enc(w,B) for w in T)
    req(len(T[0])==60 and delta(ints)==0 and ints[0]!=ints[2],"global AP")
    req(Counter(T[0])==Counter(T[1])==Counter(T[2]),"global composition")
    req(len({Q(w) for w in T})==len({Qs(w) for w in T})==len({L(w) for w in T})==1,"nonlocal scores")
    # Explicit state replay for the full 60-digit AP.
    c=0;path=[0]
    for x,y,z in zip(*T):
        n=c+x+z-2*y;req(n%B==0,"carry integer");c=n//B;req(c in (-1,0,1),"carry");path.append(c)
    req(c==0,"terminal carry")
    return {"B":B,"dimension":60,"words":T,"AP":ints,"prefix_square":Q(T[0]),
            "suffix_square":Qs(T[0]),"prefix_linear":L(T[0]),"square_sum":sum(x*x for x in T[0]),"carry":path}
samples=[]
for v in range(6,1006):
    r=make(v)
    if v in (6,7,8,10,50,100,1000):samples.append(r)
out={"scope":"Exact odd-base complete-histogram and prefix/suffix quadratic checksum obstruction, fixed height 60; no universal nonlinear or 4c claim",
     "odd_base_count":1000,"base_range":[11,2009],
     "pair_polynomial_coefficients":[[4,-2,0],[-8,10,0],[-8,-6,12],[4,14,-24],[8,-16,12]],
     "sample_witnesses":samples}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({"bases":1000,"height":60,"sample_bases":[x["B"] for x in samples],"prefix_offset_checks":25000}))