from fractions import Fraction
from itertools import product
from collections import Counter
from random import Random
import json
from pathlib import Path
rng=Random(142)
checks=Counter()
def dist(p,a,x):
    k=a*x%p
    return min(k,p-k)
def bohr(p,aa,rr):
    return {x for x in range(p) if all(dist(p,a,x)<=p*r for a,r in zip(aa,rr))}
def cells(p,aa,mm,x):
    return tuple((a*x%p)*m//p for a,m in zip(aa,mm))
for p in [11,17,29,43,61,101,127,251,503]:
  for r in [1,2,3]:
    for _ in range(12):
      aa=[rng.randrange(1,p) for _ in range(r)]
      rr=[Fraction(rng.randrange(2,6),10) for _ in range(r)]
      mm=[-(-8*x.denominator//x.numerator) for x in rr]
      M=1
      for m in mm:M*=m
      U=bohr(p,aa,rr);V=bohr(p,aa,[x/2 for x in rr]);W=bohr(p,aa,[x/8 for x in rr])
      assert len(W)*M>=p
      checks['W_size']+=1
      B=set(rng.sample(range(p),rng.randrange(1,p+1)))
      g={b:rng.randrange(p) for b in B}
      groups={}
      for b in B:groups.setdefault(cells(p,aa,mm,g[b]),[]).append(b)
      bp=max(groups.values(),key=len);g0=g[bp[0]]
      assert len(bp)*M>=len(B)
      common={(g0+x)%p for x in V}
      for b in bp:
        assert common<={(g[b]+x)%p for x in U}
        checks['common_memberships']+=len(common)
      for K in [min(10,p//10),p//8,p//2]:
        if K<1:continue
        counts=Counter(cells(p,aa,mm,x) for x in range(K+1))
        pairs=sum(n*(n-1)//2 for n in counts.values())
        diffs={y-x for x in range(K+1) for y in range(x+1,K+1) if cells(p,aa,mm,x)==cells(p,aa,mm,y)}
        assert diffs<=W
        assert len(diffs)*(K+1)>=pairs
        assert 2*M*pairs>=(K+1)**2-M*(K+1)
        checks['short_difference']+=1
        if K>=2*M:assert 4*M*len(diffs)>=K
        centers={(x+g0)%p for x in W}&set(range(K,p-K))
        assert len(centers)>=len(W)-2*K
        for u,d in product(centers,diffs):
          assert all(z in common for z in [u-d,u,u+d])
          checks['actual_low_AP']+=1
# Additional constructive nonvacuity: a single repeated frequency with
# rho=1/2 (one radius), p=10007 permits K>=2M and K<=p/(8M).
p=10007; aa=[1]; rr=[Fraction(1,2)]; M=16;K=p//(8*M)
W=bohr(p,aa,[rr[0]/8]); V=bohr(p,aa,[rr[0]/2])
steps=set(range(1,K+1))&W
centers=W&set(range(K,p-K))
assert K>=2*M and 4*M*len(steps)>=K and 2*M*len(centers)>=p
for u,d in product(centers,steps):
  assert u-d in V and u in V and u+d in V
  checks['large_low_AP']+=1
# Exact edge identities independent of Bohr argument, no-wrap only.
for p in [7,11,17,29,43]:
 for alpha in [1,2,p-1]:
  for d in range(1,p//3+1):
   for u in range(d,p-d):
    for b0 in range(p):
     bm=(b0-alpha*d*d+2*alpha*u*d)%p
     bp=(b0-alpha*d*d-2*alpha*u*d)%p
     assert (bm+bp-2*b0+2*alpha*d*d)%p==0
     assert (bm-bp-4*alpha*u*d)%p==0
     checks['actual_edge_identities']+=1
res={'status':'PASS','scope':'exact finite membership and analytic premises; no global coefficient or Lean','checks':dict(checks),'nonvacuity':{'p':10007,'M':M,'K':K,'centers':len(centers),'steps':len(steps)}}
Path(__file__).with_name('result.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res))
