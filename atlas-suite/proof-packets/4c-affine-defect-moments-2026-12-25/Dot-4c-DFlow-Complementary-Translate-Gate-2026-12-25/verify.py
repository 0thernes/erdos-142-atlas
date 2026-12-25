from itertools import product
from pathlib import Path
from random import Random
import json,math
rng=Random(142)
wrap=0;averages=0;intervals=0;distinct=0
def Delta(B,p):return {(x+z-2*y)%p for x,y,z in product(B,repeat=3)}
for p in (5,7,11,13,17,19):
  for _ in range(8):
    a=rng.randrange(1,p);bsize=rng.randrange(1,p+1);usize=rng.randrange(1,p+1)
    B=set(rng.sample(range(p),bsize));U=set(rng.sample(range(p),usize));g={b:rng.randrange(p) for b in B}
    Js=[{b for b in B if (t-g[b])%p in U} for t in range(p)]
    assert sum(map(len,Js))==bsize*usize
    J=max(Js,key=len);t=Js.index(J);assert p*len(J)>=bsize*usize
    DU=Delta(U,p)
    for x,y,z in product(J,repeat=3):
      assert (-(g[x]+g[z]-2*g[y]))%p in DU
      averages+=1
      if len({x,y,z})==3:distinct+=1
    for low,v,d in product(range(p),range(p),range(1,p)):
      x=low+p*v;yy=(x-d)%(p*p);zz=(x+d)%(p*p)
      um,up=yy%p,zz%p;vm,vp=yy//p,zz//p
      c=(um+up-2*low)//p
      assert um+up-2*low==c*p and c in (-1,0,1)
      bm=(vm-a*um*um)%p;b0=(v-a*low*low)%p;bp=(vp-a*up*up)%p
      assert (bm+bp-2*b0)%p==(-c-2*a*d*d)%p
      wrap+=1
    for l1,l2,k in [(bsize,usize,rng.randrange(1,p))]:
      rb=(l1-1)//2;ru=(l2-1)//2
      F={s%p for s in range(-rb,rb+1) if min((-k*s)%p,(k*s)%p)<=ru}
      assert 8*p*len(F)>=l1*l2
      intervals+=1
p=101;D=100;a=1;B=set(range(5));U=set(range(5));k=pow(11,-1,p)
QR={d*d%p for d in range(1,p)}
assert (-2*a)%p not in QR
T={(-2*a*d*d-c)%p for d in range(1,D+1) for c in (-1,0,1)}
assert 0 not in T
assert Delta(B,p)&{(-pow(k,-1,p)*v)%p for v in Delta(U,p)}=={0}
A={u+p*((a*u*u+b)%p) for b in B for r in U for u in [(r+k*b)%p]}
assert len(A)==len(B)*len(U)
assert not any((x-d)%(p*p) in A and (x+d)%(p*p) in A for x in A for d in range(1,D+1))
out=dict(status='PASS',wrapped_residual_identity_checks=wrap,translate_intersection_triple_checks=averages,distinct_triple_checks=distinct,interval_intersection_checks=intervals,positive_example=dict(p=p,D=D,alpha=a,kappa=k,B=sorted(B),U=sorted(U),occupied=sorted(A),step_checks=len(A)*D))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
