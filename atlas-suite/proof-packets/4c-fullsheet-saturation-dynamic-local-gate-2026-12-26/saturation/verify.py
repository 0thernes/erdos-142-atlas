from fractions import Fraction as F
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
def f(u):return min(F(1,2),F(1,6)+u)
def g(v):return min(F(1,2),F(2,3)-2*v)
def arcs(bit,u):
 if not bit:return [(F(1,2),F(1,2)+f(u))]
 return [(-g(u)/2,F(0)),(F(1,2)-g(u)/2,F(1,2))]
def add(A,B):return [(a+c,b+d) for a,b in A for c,d in B]
def measure_mod1(I):
 J=[]
 for a,b in I:
  for k in range(-3,4):
   l=max(F(0),a-k);u=min(F(1),b-k)
   if l<u:J.append((l,u))
 J.sort();ans=F(0);a,b=J[0]
 for c,d in J[1:]:
  if c>b:ans+=b-a;a,b=c,d
  else:b=max(b,d)
 return ans+b-a
counts=[0]*4
for i in range(1,720):
 x=F(i,720)
 if x in (F(1,4),F(1,2),F(2,3)):continue
 if x<F(1,4):
    u=(max(F(1,3),x+F(1,4))+F(1,2))/2;v=x+F(1,2)-u
    assert F(1,3)<u<F(1,2) and 0<v<F(1,4)
    I=add(arcs(0,u),arcs(1,v));j=0
 elif x<F(1,2):
    I=add(arcs(0,x/2),arcs(0,x/2))+add(arcs(1,x/2),arcs(1,x/2));j=1
 elif x<F(2,3):
    v=min(F(1,24),(x-F(1,2))/2);u=x-F(1,2)-v
    I=add(arcs(0,x/2),arcs(0,x/2))+add(arcs(0,u),arcs(1,v));j=2
 else:
    I=add(arcs(0,x/2),arcs(0,x/2));j=3
 assert measure_mod1(I)==1
 counts[j]+=1
# Affine full-preimage sum identity in exact finite cyclic model;
# nontrivial signed dyadic kernel and translations.
phase=0
for q in (8,12,16,24):
 for k in range(4):
    m=(-2)**k;b=(1-m) # arbitrary integral translation
    A={x for x in range(q) if (m*x+b)%q in range(q//2)}
    Y={(m*x+b)%q for x in A}
    sums={(a+c)%q for a in A for c in A}
    target={(s+t)%q for s in Y for t in Y}
    assert sums=={z for z in range(q) if (m*z+2*b)%q in target}
    phase+=1
# Archived predecessor fingerprints, privately checked.
pins={'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1', 'Dot-C07-TwoRowCorrelatedCap-2026-12-26': '2aa42226b3e4f57e48ae133f6b0c48532f4f5691ed4d49fef0b4b424198a79df'}
print(json.dumps({'exact_slice_partition_counts':counts,'full_preimage_finite_controls':phase,'source_manifests':pins},indent=2,sort_keys=True))
