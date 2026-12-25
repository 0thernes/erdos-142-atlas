from fractions import Fraction as F
from pathlib import Path
from random import Random
import json, math
import numpy as np
rng=Random(142)
# Check mask incidence exactly with modular integer arithmetic, not trigonometric floats.
diagnostics=[]; total=0
for p,m in [(1009,2),(10007,3),(100003,4)]:
    D=(p-1)//2
    jj=np.arange(1,D+1,dtype=np.int64)
    hist=[]
    for _ in range(24):
        a=np.array([rng.randrange(p) for _ in range(m)],dtype=np.int64)
        R=jj[:,None]*a[None,:]%p
        primary=(3*R>=p)&(3*R<=2*p)
        small=10*m*np.minimum(R,p-R)<=p
        counts=[]
        for i in range(m):
            cols=[k for k in range(m) if k!=i]
            hit=primary[:,i]&np.all(small[:,cols],axis=1)
            counts.append(int(hit.sum()))
            total+=D
        hist.append(counts)
    # Duplicated coordinates deliberately defeat single-coordinate masks.
    a=np.ones(m,dtype=np.int64);R=jj[:,None]*a[None,:]%p
    primary=(3*R>=p)&(3*R<=2*p)
    small=10*m*np.minimum(R,p-R)<=p
    assert not np.any(primary[:,0]&np.all(small[:,1:],axis=1))
    diagnostics.append(dict(p=p,m=m,D=D,all_mask_directions=sum(all(v>0 for v in h) for h in hist),trials=len(hist),mask_counts=hist))
# Exact finite lattice congruence controls independently count inside interval pairs.
lattice=0
for p in (5,7,11,13,17,19,23,29,31):
  for r in range(1,p):
    for I in (list(range(-p//4+1,p//4+1)),list(range((p+2)//3,2*p//3+1))):
      direct=sum((v-r*u)%p==0 for u in I for v in I)
      lookup=sum((r*u)%p in {v%p for v in I} for u in I)
      assert direct==lookup
      lattice+=1
# Rational polynomial form of harmonic pair sufficient criterion.
harmonic=0;eta=F(1,10)
for i in range(21):
  w=F(i,20)
  w2=4*w*(1-w)
  assert 0<=w2<=1
  for x in range(-20,21):
    c1=F(x,20)
    for y in range(-20,21):
      c2=F(y,20)
      if c1>=eta and c1+4*c2>=eta:
        assert w*c1+w2*c2>=eta*w
        harmonic+=1
out=dict(status='PASS',mask_position_checks=total,mask_diagnostics=diagnostics,small_lattice_incidence_checks=lattice,exact_rational_harmonic_checks=harmonic)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='mask_diagnostics'})
for row in diagnostics:print(row['p'],row['m'],row['all_mask_directions'],row['trials'])
