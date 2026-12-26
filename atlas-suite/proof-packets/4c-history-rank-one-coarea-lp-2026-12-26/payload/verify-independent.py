from pathlib import Path
from fractions import Fraction as F
from math import comb
from itertools import product
from collections import Counter
import hashlib,subprocess,json,sys
P=Path(__file__).resolve().parent
members=12 # Historical predecessor/primary manifest receipt, not revalidated here.
# Alternative LP: minimize convex dual across all breakpoints, detect weighted
# interpolation independently via residual cost and exact feasible total.
depths=0; lower=0
for d in range(1,181):
    n=d-1
    A_h=[F(comb(n,h),2**(d+h)) for h in range(d)]
    c=[2**(d-h) for h in range(d)]
    candidates=[sum(A_h)]
    for l in (F(1,x) for x in c):
        candidates.append(l+sum(max(0,1-l*y)*a for a,y in zip(A_h,c)))
    L=min(candidates)
    budget=F(1);val=F(0)
    for h in sorted(range(d),key=lambda h:c[h]):
        x=min(A_h[h],budget/c[h]);budget-=x*c[h];val+=x
    assert val==L and budget==0
    assert L**2*2**(d+1)<=1
    assert L**4*d*2**(2*d)<=F(81,4)
    depths+=1
    if d>=65:
        q=n//2;k=(d.bit_length()-1)//4;h=q-k
        assert comb(n,h)*2>=comb(n,q)
        x=min(A_h[h],F(1,c[h]))
        assert x**4*d*2**(2*d)>=F(1,64**4)
        lower+=1
# Actual finite dyadic grid with prefix-dependent state/branch transforms:
# all accepted heads interior to an open half-interval, guaranteeing no negative defect.
def accepted(word,q,mode):
    hist=[];h=0
    while len(word)>1:
        x,*tail=word
        # head within half interval; variable split depends on preceding observed heads
        if not 0<x<q//2:return None
        cut=q//4+(sum(hist)+mode)%max(1,q//10)
        if x==cut:return None
        high=x>cut
        hist.append(x)
        if high:
            h+=1
            j=(sum(hist)+mode)%len(tail)
            tail[j]=2*tail[j]
        # invertible shear, then parity-relevant translations depending on observed history
        if len(tail)>1:tail[0]+=tail[-1]
        word=tuple((v+(sum(hist)+mode)*(i+1))%q for i,v in enumerate(tail))
    return h if 0<word[0]<q//2 else None
fib_controls=0; retained=0; coarea=0
for q,d,mode in ((12,3,1),(12,3,2),(12,4,1),(12,4,2),(16,3,3)):
    C=Counter()
    points=[]
    for word in product(range(q),repeat=d):
        h=accepted(word,q,mode)
        if h is not None:
            y=tuple(2*x%q for x in word); C[y]+=1; points.append((y,h))
    for y,h in points:
        assert C[y]<=2**h
        fib_controls+=1
    assert sum(F(2**d,C[y]) for y,h in points)/q**d==F(len(C),(q//2)**d)
    assert sum(F(2**(d-h),q**d) for y,h in points)<=1
    retained+=len(points);coarea+=1
# Omitted-premise identity-tail witness.
x,z,y=F(9,100),F(11,100),F(3,5)
assert x+z-2*y==-1 and x!=z
assert (F(3,4)**11/2)**2*2**13>1
out=subprocess.check_output([sys.executable,'-B',str(P/'verify-primary.py')],text=True)
assert json.loads(out)==json.loads((P/'primary-receipt.json').read_text())
print(json.dumps({'exact_source_members':members,'alternative_dual_depths':depths,'lower_controls':lower,'actual_grid_fiber_point_checks':fib_controls,'coarea_controls':coarea,'original_replay':'PASS','scope':'restricted rank-one history-recursive architecture; no global coefficient or physical relaxation attainment'},indent=2))
