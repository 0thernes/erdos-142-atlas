from random import Random
from itertools import product
from collections import Counter
from pathlib import Path
import json,math
rng=Random(142);ap_checks=0;unique_checks=0;quad_checks=0;blocks=0;varn_checks=0;cases=[]
for p in (31,61,101):
  for q in (1,2,3,5):
    for _ in range(4):
      a=rng.randrange(1,p);r=rng.randrange(q)
      U0=list(range(r,p,q));L=len(U0);K=min(p//10,q*L//10)
      if K<2*q:continue
      U=[u for u in U0 if u-U0[0]>=K and U0[-1]-u>=K]
      I=list(range(q,K+1,q))
      assert len(I)*2*q>=K and len(U)*2>=L
      B=set(rng.sample(range(p),rng.randrange(p//3,p+1)))
      labels=[]
      for u,d,b in product(U,I,B):
        assert u-d in U0 and u+d in U0
        bm=(b+2*a*u*d-a*d*d)%p;bp=(b-2*a*u*d-a*d*d)%p
        if bm in B and bp in B:
          v=(a*u*u+b)%p;x=u+p*v
          assert (x-d)//p==v==(x+d)//p
          assert ((x-d)//p-a*((x-d)%p)**2)%p==bm
          assert ((x+d)//p-a*((x+d)%p)**2)%p==bp
          labels.append((bm,b,bp));ap_checks+=1
      assert len(set(labels))==len(labels)
      assert sum(len(set(t))<3 for t in labels)<=3*len(B)**2
      unique_checks+=len(labels)
      cases.append(dict(p=p,q=q,K=K,U=len(U),I=len(I),b=len(B),APs=len(labels)))
# Quantization: arbitrary ordinary AP segments of >=4L sites contain a full aligned block.
for p in (31,101,1009):
  for q in range(1,8):
    for c in range(q):
      base=list(range(c,p,q))
      for L in range(1,max(2,len(base)//4+1)):
        for start in (0,1,2,3,max(0,len(base)-4*L)):
          if start+4*L>len(base):continue
          U=set(base[start:start+4*L])
          assert any(set(base[k:k+L])<=U for k in range(0,len(base)-L+1,L))
          blocks+=1
# Exact exponent distributions for complete 2-variable sums.
for p in (5,7,11,13):
  for _ in range(100):
    A,B,C,E=(rng.randrange(p) for i in range(4))
    if B==0 and A==0:continue
    H=Counter((A*d*d+B*u*d+C*u+E*d)%p for u,d in product(range(p),repeat=2))
    if B:
      d0=-C*pow(B,-1,p)%p;t0=(A*d0*d0+E*d0)%p
      assert all(H[r]==p-1+(p if r==t0 else 0) for r in range(p))
    elif C:
      assert all(H[r]==p for r in range(p))
    else:
      assert all(H[r]%p==0 for r in range(p))
      G=[H[r]//p for r in range(p)]
      # rank-one quadratic value multiplicity correlation proves magnitude sqrt(p).
      H2=Counter((x-y)%p for x,y in product(range(p),repeat=2) for _ in range(G[x]*G[y]))
      assert H2[0]==2*p-1 and all(H2[r]==p-1 for r in range(1,p))
    quad_checks+=1
# Varnavides container multiplicity: each fixed ordinary 3AP lies in ≤t²
# ordinary length-t APs with positive integer steps.
for N in (20,40,61):
  for t in (3,5,8):
    M=Counter()
    for e in range(1,(N-1)//(t-1)+1):
      for x in range(N-(t-1)*e):
        for k in range(1,(t-1)//2+1):
          for i in range(t-2*k):
            M[(x+i*e,k*e)]+=1
    assert all(v<=t*t for v in M.values());varn_checks+=len(M)
out=dict(status='PASS',shared_segment_AP_identity_checks=ap_checks,unique_ordered_triple_checks=unique_checks,aligned_block_quantization_checks=blocks,exact_complete_bivariate_distribution_checks=quad_checks,Varnavides_container_checks=varn_checks,cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
