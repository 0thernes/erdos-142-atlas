from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json,random
ROOT=Path(__file__).resolve().parent
rng=random.Random(142)
# Exact constant sum rank coupling on a rational grid avoiding zero seams.
rank_controls=0
for Q in (3,7,13,19,31):
 ts=[F(3*i+1,3*Q) for i in range(Q)]
 for t in ts:
   ranks=(t,(t+F(1,2))%1,(-2*t)%1)
   assert all(0<r<1 for r in ranks) and sum(ranks)==F(3,2)
   rank_controls+=1
# Exact integral of arbitrary integer-grid decreasing quantiles under the
# continuous affine rank coupling: split at every preimage of a break.
rank_integrals=0
for trial in range(100):
 N=rng.randint(2,11)
 vals=[sorted([rng.randrange(15) for _ in range(N)],reverse=True) for j in range(3)]
 breaks={F(0),F(1),F(1,2)}
 for j in range(N+1):
   u=F(j,N);breaks.add(u);breaks.add((u-F(1,2))%1)
   for k in (-2,-1,0,1,2):
     t=-(u+k)/2
     if 0<t<1:breaks.add(t)
 breaks=sorted(breaks)
 L=[F(0)]*3
 for a,b in zip(breaks,breaks[1:]):
   t=(a+b)/2
   for j,u in enumerate((t,(t+F(1,2))%1,(-2*t)%1)):
     L[j]+=(b-a)*vals[j][int(N*u)]
 assert L==[F(sum(v),N) for v in vals]
 rank_integrals+=1
# Prime finite analog when rank mass strictly beats finite +1 slack.
finite=APs=0
for p,n in ((13,10),(17,13),(29,22),(41,31)):
 assert F(3*n,2)>p+1
 for trial in range(100):
   A,B,C=[rng.sample(range(p),n) for j in range(3)]
   f,g,h=[{x:rng.randrange(20) for x in S} for S in (A,B,C)]
   scores=[f[x]+g[z]+h[y] for x,z in product(A,B) for y in [(x+z)*pow(2,-1,p)%p] if y in C]
   M=max(scores)
   assert F(sum(f.values())+sum(g.values())+sum(h.values()),n)<=M
   finite+=1; APs+=len(scores)
# Exact linear recurrence.
b=F(1,2)
for d in range(1,101):
 assert b==F(1,3)*F(3,4)**(d-1)+F(1,6)*F(1,4)**(d-1)
 if d==2:assert b==F(7,24)
 if d==3:assert b==F(19,96)
 if d==4:assert b==F(55,384)
 b=F(1,6)*F(3,4)**(d-1)+b/4
# Archived predecessor fingerprints; portable replay does not reopen omitted predecessor files.
pins={'Dot-C07-PhysicalSheetCrossFiber-2026-12-26': '281d42e8e6c35762b4fc4544ca0fff954a4ba7b15285940c252ff5d95f2f82a9', 'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1', 'Dot-C07-TwoRowAttainment-ThreeRowCoupling-2026-12-26': '03033c18e2f96bad8723489ea62ca7498f1c291da3b6d5782ce46acf1de7e94e', 'Dot-C07-TwoRowCorrelatedCap-2026-12-26': '2aa42226b3e4f57e48ae133f6b0c48532f4f5691ed4d49fef0b4b424198a79df'}
print(json.dumps({'rank_controls':rank_controls,'rank_integrals':rank_integrals,'finite_quantile_cases':finite,'finite_APs':APs,'recurrence_cases':100,'source_manifests':pins},indent=2,sort_keys=True))
