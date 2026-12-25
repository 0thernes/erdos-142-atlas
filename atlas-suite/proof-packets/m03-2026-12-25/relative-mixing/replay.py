from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import json,random,math
F=range(5)
triples=list(product(F,repeat=3))
U={t:i for i,t in enumerate(triples)}
addition=[[U[tuple((a+b)%5 for a,b in zip(u,v))] for v in triples] for u in triples]
base=Counter(tuple(((a+j*c)*(b+j*d))%5 for j in range(3)) for a,b,c,d in product(F,repeat=4))
marg=Counter((a*b)%5 for a,b in product(F,repeat=2))
assert sum(base.values())==625 and sum(marg.values())==25
D=[0]*125;D[0]=1;M=[1,0,0,0,0]
spec=[]
for t in range(1,9):
    nxt=[0]*125
    for i,x in enumerate(D):
        for v,b in base.items():nxt[addition[i][U[v]]]+=x*b
    D=nxt
    nxt=[0]*5
    for i,x in enumerate(M):
        for j,b in marg.items():nxt[(i+j)%5]+=x*b
    M=nxt
    assert sum(D)==625**t and sum(M)==25**t
    err=max(Fraction(abs(x*125-625**t),625**t) for x in D)
    pred=Fraction(24,5**t)+Fraction(100,5**(2*t))
    assert err==pred and Fraction(D[0]*125-625**t,625**t)==pred
    assert max(Fraction(abs(x*5-25**t),25**t) for x in M)==Fraction(4,5**t)
    spec.append({"t":t,"rank":2*t,"zero_count":D[0],"max_relative_error":str(err)})
    if t==5:Dt=D[:];Mt=M[:]
# Independent direct enumeration of a single hyperbolic pair (all x,y)
direct=[0]*125
for x in product(F,repeat=2):
    for y in product(F,repeat=2):
        vals=tuple(((x[0]+j*y[0])*(x[1]+j*y[1]))%5 for j in range(4))
        assert (vals[0]-3*vals[1]+3*vals[2]-vals[3])%5==0
        direct[U[vals[:3]]]+=1
assert direct==[base[a] for a in triples]
# Check all one-label binary and ternary weighted profiles via independent sums.
def model(weights):
    h=[0]*5
    for a,b in product(F,repeat=2):h[(a-3*b)%5]+=weights[a]*weights[b]
    via_bucket=sum(k*k for k in h)
    via_triples=sum(weights[a]*weights[b]*weights[c]*weights[(a-3*b+3*c)%5] for a,b,c in triples)
    assert via_bucket==via_triples and 5*via_bucket>=sum(weights)**4
    return via_triples
profiles=0;min_ratio=None
for w in product(range(3),repeat=5):
    if not sum(w):continue
    profiles+=1
    model(w)
    # This models a relative cell W = Q0=0, with Q1 an independent hyperbolic form of rank 10.
    alpha=Fraction(sum(w[i]*Mt[i] for i in F),2*sum(Mt))
    actual=Fraction(sum(Dt[U[(a,b,c)]]*w[a]*w[b]*w[c]*w[(a-3*b+3*c)%5] for a,b,c in triples),16*sum(Dt))
    assert 3*actual>=2*alpha**4
    rat=actual/alpha**4
    min_ratio=rat if min_ratio is None else min(min_ratio,rat)
# F5^2 label-key collision equality for deterministic random integer profiles
G=list(product(F,repeat=2));ix={a:i for i,a in enumerate(G)}
tab=[[[ix[tuple((a_i-3*b_i+3*c_i)%5 for a_i,b_i,c_i in zip(a,b,c))] for c in G] for b in G] for a in G]
pairTab=[[ix[tuple((a_i-3*b_i)%5 for a_i,b_i in zip(a,b))] for b in G] for a in G]
rng=random.Random(20261225); two=256
for _ in range(two):
    w=[rng.randrange(5) for _ in G];h=[0]*25
    for i,a in enumerate(G):
        for j,b in enumerate(G):h[pairTab[i][j]]+=w[i]*w[j]
    c1=sum(v*v for v in h)
    c2=sum(w[i]*w[j]*w[k]*w[tab[i][j][k]] for i in range(25) for j in range(25) for k in range(25))
    assert c1==c2 and 25*c1>=sum(w)**4
table=[]
for m in (1,2,4,8,10,16,32,64,128):
    t=0
    while 25*(5**(2*t)+24*5**t+100)**m>26*5**(2*t*m):t+=1
    assert (1+Fraction(24,5**t)+Fraction(100,5**(2*t)))**m-1<=Fraction(1,25)
    table.append({"m":m,"t":t,"split_min_rank":2*t,"generic_rank":6*m+4})
out={"hyperbolic_spectrum":spec,"scalar_nonzero_profiles":profiles,
     "two_label_profiles":two,"min_relative_ratio_at_t5":str(min_ratio),
     "scope":"Independent split rank and label counts; not proof of arbitrary A spread-to-mixing",
     "rank_budget_table":table}
Path("replay.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
print(json.dumps(out,indent=2))
