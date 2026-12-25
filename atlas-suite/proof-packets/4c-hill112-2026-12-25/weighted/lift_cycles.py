from pathlib import Path
from itertools import product
import json
P=Path(__file__).resolve().parent
def carry(t,B):
    X,Y,Z,c,q=t;k=c;out=[k]
    for a,b,d in zip(X,Y,Z):
        s=a+d-2*b+k
        if s%B:raise ValueError("carry")
        k=s//B;out.append(k)
    if k!=q:raise ValueError("end carry")
    return out
def slope(cyc,B=3):
    cs=[carry(t,B) for t in cyc];out=[]
    for i in range(6):
        # independent common affine map per cyclic coordinate position i
        good=[]
        for r in product(range(3),repeat=B):
            if all(r[t[0][i]]+r[t[2][i]]-2*r[t[1][i]]==2*k[i+1] for t,k in zip(cyc,cs)):
                good.append(r)
        if not good:return None
        out.append(good[0])
    return out
def verify(cyc,S,B0,B):
    req=(B-B0)%6==0 and B>=B0
    if not req:raise ValueError("base domain")
    out=[(tuple(x+S[i][x]*(B-B0)//2 for i,x in enumerate(t[0])),
          tuple(x+S[i][x]*(B-B0)//2 for i,x in enumerate(t[1])),
          tuple(x+S[i][x]*(B-B0)//2 for i,x in enumerate(t[2])),t[-2],t[-1]) for t in cyc]
    if any(carry(a,B0)!=carry(b,B) for a,b in zip(cyc,out)):raise ValueError("carry changed")
    allwords=[[x for t in out for x in t[i]]for i in range(3)]
    if any(not 0<=x<B for w in allwords for x in w):raise ValueError("digit")
    for i in range(6):
        if not all(sorted(w[i::6])==sorted(allwords[0][i::6])for w in allwords):raise ValueError("hist")
    vals=[sum(x*B**i for i,x in enumerate(w)) for w in allwords]
    if vals[0]+vals[2]!=2*vals[1] or len(set(vals))!=3:raise ValueError("AP")
    return vals
out=[]
for d in json.loads((P/'fiber-cycles-B3.json').read_text()):
    cyc=d['cycle'];S=slope(cyc);seed=d['orientation']['seed']
    print(seed,"liftable",bool(S))
    if S:
        for B in (3,9,15,63,603):verify(cyc,S,3,B)
        d["slope_by_position"]=S;d["symbolic_lift"]="B=3+6n"
        out.append(d)
(P/'liftable-fiber-cycles.json').write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print("liftable",len(out))
