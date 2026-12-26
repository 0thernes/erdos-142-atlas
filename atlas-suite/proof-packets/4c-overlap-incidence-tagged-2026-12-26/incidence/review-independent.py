from collections import Counter,defaultdict
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json,bisect
rows=json.loads(Path('witnesses.json').read_text())
def parents(B,n,kind,score):
    k=(3*B+3)//4
    A=[(0,0,0,())]
    for i in range(n):
        P=[]
        for x,s,p,w in A:
            digits=(range(B) if kind=='full' else range(k) if kind=='majority' else
                    (range(k) if p==0 else range(B-k,B)) if kind=='state' else
                    [v for v in range(B) if v%4!=2])
            P.extend((x+v*B**i,s+v*v,v%2,w+(v,)) for v in digits)
        A=P
    hist=Counter(s for _,s,_,_ in A); selected={x:w for x,s,_,w in A if s==score}
    return hist,selected
def ap_midpoint(S):
    vals=sorted(S);cnt=0;mid=set()
    for i,y in enumerate(vals):
        for x in vals[:i]:
            if 2*y-x>vals[-1]:continue
            if 2*y-x in S:cnt+=1;mid.add(y)
    return cnt,mid
pcount=tcount=pairs=0
for r in rows:
    B,n,kind,score=r['B'],r['n'],r['kind'],r['score'];hist,P=parents(B,n,kind,score); S=set(P)
    assert len(S)==r['parentSize'] and score in [a for a,b in sorted(hist.items(),key=lambda v:(-v[1],v[0]))[:5]]
    T,_=ap_midpoint(S);assert T==r['T']
    q=r['q'];target=r['target'];W=r['weights']
    kept={x for x,w in P.items() if sum(W[i][a] for i,a in enumerate(w))%q==target}
    _,removed=ap_midpoint(kept);A=kept-removed
    assert sorted(A)==r['retained'] and len(kept)==r['parentSelected'] and len(removed)==r['removedMidpoints']
    assert ap_midpoint(A)[0]==0 and max(0,ceil(F(len(S)*q*q-T,q**3)))==r['certifiedLower']<=len(A)
    assert r['period']==2*B**n-1 and r['D']==r['period']-1
    pcount+=len(S);tcount+=T;pairs+=len(A)*(len(A)-1)//2
# Additional exact carry rectangle regression: simultaneous four-word rectangle excluded but AP subset valid.
B=8;T=6;Y=(0,1,4,0);X=(4,0,0,1);W=(0,0,4,1);Z=(4,1,0,0)
def valid(w):
    p=0
    for d in w:
        if not (d<T if p==0 else d>=B-T):return False
        p=d%2
    return True
assert all(valid(x) for x in (Y,X,W)) and not valid(Z)
v=[sum(x*B**i for i,x in enumerate(w)) for w in (Y,X,W)]
assert v==[264,516,768] and v[0]+v[2]==2*v[1]
assert all(sum(x*x for x in w)==17 for w in (Y,X,W))
print(json.dumps(dict(cases=len(rows),parent_points=pcount,actual_APs=tcount,retained_endpoint_pairs=pairs,
                      gamma_AP_subtriple_counterexample=v,status='PASS')))
