from fractions import Fraction
import json
from pathlib import Path
from hashlib import sha256

def replay(m, weight):
    n=3*m
    a=[weight(x) for x in range(n)]
    total=sum(a)
    sq=sum(w*w for w in a)
    p=[0,0,0]; t=0
    for x in range(n):
        for d in range(n):
            u,v,w=a[x],a[(x+d)%n],a[(x+2*d)%n]
            p[0]+=u*v; p[1]+=u*w; p[2]+=v*w; t+=u*v*w
    return total,sq,p,t

rows=[]
for m in range(1,65):
    n=3*m
    total,sq,p,t = replay(m, lambda x: 0 if x%3==0 else 3)
    assert total==2*n and sq==6*n and p==[4*n*n]*3 and t==6*n*n
    assert Fraction(sq,4*n)==Fraction(3,2)
    assert all(Fraction(z,4*n*n)==1 for z in p)
    assert Fraction(t,8*n*n)==Fraction(3,4)
    rows.append(dict(m=m,n=n,sum=total,squareSum=sq,pairs=p,triple=t))
# Failures a verifier must catch: substituting a 3-form count with its pairwise-normalized prediction,
# mixing the denominator of scaled weights, and falsely treating zero-step/degenerated pair as distinct.
n=3*8
total,sq,p,t=replay(8,lambda x: 0 if x%3==0 else 3)
wrongTriple=8*n*n
assert wrongTriple != t
assert total != n
degenerate=sum((0 if x%3==0 else 3)**2 for x in range(n) for d in range(n))
assert degenerate != 4*n*n
c=replay(8,lambda x: 2)
assert c[0]==2*n and c[1]==4*n and c[2]==[4*n*n]*3 and c[3]==8*n*n
receipt=dict(scope='Finite exact arithmetic independent of Lean',cases=len(rows),pairsEnumerated=sum(r['n']**2 for r in rows),normalized={'mass':'1','second':'3/2','pair':'1','triple':'3/4'},negativeControls={'falsePredictedTriple':'rejected','lostScaleDenominator':'rejected','degeneratePair':'rejected','constantControl':'passed'},rows=rows)
Path('replay.json').write_text(json.dumps(receipt,indent=2))
print({k: v for k,v in receipt.items() if k!='rows'})
