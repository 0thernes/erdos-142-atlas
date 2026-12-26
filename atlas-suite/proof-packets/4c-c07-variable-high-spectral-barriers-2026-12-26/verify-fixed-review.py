from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json,random
pins={'Dot-C07-VariableHighShiftSixthBarrier-2026-12-26':'0c9d0205bfaa9767ebb94d4cd28b818bf29ef9fb2a5e3aa246e003cc2cd2afa4','Dot-C07-PartialReservoirSpectralBarrier-2026-12-26':'44bc3f2865ba81486e1f23a5b7576614224ca9d40e8e6d0eecae97d25177437e','Dot-C07-ShiftedReservoirFiniteRenewal-2026-12-26':'796792f2c1a153f29be382ed6bae64ce3f4c605cb6a56a2a192353ec98c9f3c8'}
H=lambda b:hashlib.sha256(b).hexdigest();members=0
# Recorded predecessor/primary membership count; public replay is arithmetic only.
members=12
# Exact open torus arcs, split only at integer endpoints. Volumes ignore
# null hyperplanes; chosen new holes are open arrangement cells, avoiding
# every actual sum boundary, so containment is pointwise.
def split(a,b):
 if b-a>=1:return [(F(0),F(1))]
 return [(max(F(0),a-k),min(F(1),b-k)) for k in range(a.__floor__(),b.__ceil__()) if max(F(0),a-k)<min(F(1),b-k)]
def union(rows):
 if not rows:return []
 rows=sorted(rows);out=[rows[0]]
 for a,b in rows[1:]:
    if a<=out[-1][1]:out[-1]=(out[-1][0],max(b,out[-1][1]))
    else:out.append((a,b))
 return out
def length(rows):return sum(b-a for a,b in union(rows))
def inv_interval(a,b):return split((F(1,2)-b)/2,(F(1,2)-a)/2)+split((F(3,2)-b)/2,(F(3,2)-a)/2)
def tinv(box):return list(product(*(inv_interval(a,b) for a,b in box)))
def reflect_sum(a,b):
 return list(product(*(split(F(1,2)-x1-y1,F(1,2)-x0-y0) for (x0,x1),(y0,y1) in zip(a,b))))
def inside(p,box):return all(a<x<b for x,(a,b) in zip(p,box))
def vol(box):return __import__('math').prod(b-a for a,b in box)
def arrangement(A):
 d=len(A[0]);S=list(set(z for a in A for b in A for z in reflect_sum(a,b)))
 xs=[sorted({F(0),F(1)}|{u for box in A+S for u in box[i]}) for i in range(d)]
 # Pre-filter by midpoint of first coordinate, speeding up exact 3-D cases.
 hole=[];av=qv=F(0);cells=0
 for l,r in zip(xs[0],xs[0][1:]):
    mid=(l+r)/2;AA=[a for a in A if a[0][0]<mid<a[0][1]]
    if not AA:continue
    SS=[a for a in S if a[0][0]<mid<a[0][1]]
    for rem in product(*(list(zip(x,x[1:])) for x in xs[1:])):
      c=((l,r),)+rem;p=tuple((a+b)/2 for a,b in c)
      if not any(inside(p,a) for a in AA):continue
      v=vol(c);av+=v;cells+=1
      if not any(inside(p,a) for a in SS):hole.append(c);qv+=v
 return av,qv,hole,cells
a=F(1,6)
def prepend(A,high):
 return [((a,a+F(1,2)),)+box for box in A]+[((a+F(1,2)+v,a+F(1,2)+w),)+c for v,w,Bs in high for box in Bs for c in tinv(box)]
# Actual variable-high sets with changing B_v sections, one disjoint
# root strip selected from each of multiple Q_Z output cells.
rng=random.Random(159);runs=0;cell_count=0
for lo,hi,u in [(F(1,100),F(2,100),F(1,8)),(F(1,200),F(3,200),F(1,16)),(F(1,80),F(3,80),F(3,16)),(F(1,60),F(1,30),F(1,8))]:
 A=[((lo,hi),)]
 V,q,QA,c=arrangement(A);assert V==q==hi-lo;mid=(lo+hi)/2
 Z=prepend(A,[(F(0),u,[((lo,mid),)]),(u,F(1,4),[ ((mid,hi),) ])])
 V1,q1,QZ,c1=arrangement(Z);b=(hi-lo)/2;assert V1==V/2+b/4 and q1<=q/2+b/4
 # Select a real low Q_Z cell (if available) and a high Q_Z cell
 # with arbitrary weights and different root fibers, avoids seams.
 lows=[x for x in QZ if x[0][1]<=a+F(1,2)]
 highs=[x for x in QZ if x[0][0]>=a+F(1,2)]
 choice1=[max(lows,key=vol)] if lows else []
 choice2=[max(highs,key=vol)] if highs else choice1[:]
 high2=[(F(0),F(1,8),choice1),(F(1,8),F(1,4),choice2)]
 Z2=prepend(Z,high2);V2,q2,Q2,c2=arrangement(Z2)
 bp=F(1,2)*(sum(map(vol,choice1))+sum(map(vol,choice2)))
 assert V2==V1/2+bp/4 and q2<=(q1+q)/4
 # Exact t for U=A up to midpoint, and d from actual Q_Z low sections.
 d=q/2-sum(map(vol,lows));assert d>=0
 t=F(1,2)*(sum(map(vol,[x for x in choice1 if x in lows]))+sum(map(vol,[x for x in choice2 if x in lows])))
 assert t>=bp+b/4-q/2
 # Exact final low/high sector measures
 l2=sum(vol(x) for x in Q2 if x[0][1]<=a+F(1,2));h2=q2-l2
 assert l2<=q1/2-t/8+d/4 and h2<=bp/4-t/8
 runs+=1;cell_count+=c+c1+c2
# Disconnected continuous section test using exact interval pullbacks,
# not an aligned finite parity grid. Different v shifts are tested.
sections=0
for mask in range(1,256):
 S=[(F(i,37),F(i,37)+F(1,91)) for i in range(8) if mask>>i&1]
 for v in (F(1,101),F(2,17),F(3,13)):
    pre=[]
    for x,y in S:
      for k in (-1,0,1,2):
       l=max(F(0),(x-2*v+k)/2);r=min(F(1,2),(y-2*v+k)/2)
       if l<r:pre.append((l,r))
    assert length(pre)==length(S)/2;sections+=1
# High inverse root sheet: two targets differ by half, avoiding finite endpoints,
# verify using actual shift a and T(root), not a surrogate relative equation.
inverse=exceptions=0
for r,v in list(product([F(i,97) for i in range(1,49)],[F(i,101) for i in range(1,26)]))+[(F(i,97),F(i,194)) for i in range(1,49)]:
 b1=a+r;Cs=[(F(1,2)-b1)/2%1,(F(1,2)-b1)/2%1+F(1,2)]
 targets=[(F(1,2)-c-2*a)%1 for c in Cs]
 assert (targets[1]-targets[0])%1==F(1,2)
 good=[x for x in targets if 0<(x-F(1,2)-v)%1<F(1,2)]
 if not good:assert any((x-F(1,2)-v)%1 in (0,F(1,2)) for x in targets);exceptions+=1
 else:assert len(good)==1;inverse+=1
# Exact Q(sqrt17) arithmetic for sharper prefactor.
class Q17:
 def __init__(self,a=0,b=0):self.a=F(a);self.b=F(b)
 def __add__(self,o):
    if not isinstance(o,Q17):o=Q17(o)
    return Q17(self.a+o.a,self.b+o.b)
 __radd__=__add__
 def __neg__(self):return Q17(-self.a,-self.b)
 def __sub__(self,o):return self+-o
 def __mul__(self,o):
    if not isinstance(o,Q17):o=Q17(o)
    return Q17(self.a*o.a+17*self.b*o.b,self.a*o.b+self.b*o.a)
 __rmul__=__mul__
 def __truediv__(self,o):
    if not isinstance(o,Q17):o=Q17(o)
    d=o.a*o.a-17*o.b*o.b;assert d
    return self*Q17(o.a/d,-o.b/d)
 def __eq__(self,o):
    if not isinstance(o,Q17):o=Q17(o)
    return (self.a,self.b)==(o.a,o.b)
 def pos(self):
    a,b=self.a,self.b
    if a>=0 and b>=0:return a>0 or b>0
    if a<=0 and b<=0:return False
    return a*a>17*b*b if a>0 else 17*b*b>a*a
 def __pow__(self,n):
    v=Q17(1)
    for _ in range(n):v=v*self
    return v
s=Q17(0,1);R=(s+1)/8;T=(Q17(1)-s)/8
A=(s+5)/(s*2);B0=(s-5)/(s*2);CR=(s+5)/(s*(s-3));CT=(Q17(5)-s)/(s*(s+3))
assert CR+CT==2 and (Q17(2)-CR).pos() and CT.pos() and (Q17(1)-CT).pos()
assert (T+F(1,2)).pos() and (-T).pos() and (R-F(5,8)).pos() and (Q17(F(13,20))-R).pos()
q0,q1=F(1),F(3,4);v=F(1);rec=0
for n in range(160):
 assert A*R**n+B0*T**n==q0
 assert CR*R**n+CT*T**n-Q17(F(1,2)**n)==v
 assert (CR*R**n-v).pos()
 v=v/2+q0/4;q0,q1=q1,(q0+q1)/4;rec+=1
out={'primary_manifest':pins['Dot-C07-VariableHighShiftSixthBarrier-2026-12-26'],'manifest_members_receipt':members,'continuous_open_box_two_step_cases':runs,'exact_arrangement_cells':cell_count,'disconnected_section_pullbacks':sections,'inverse_actual_root_checks':inverse,'inverse_endpoint_cases':exceptions,'sharper_prefactor_recurrence_checks':rec,'scope':'constant low, variable high full inverse fibers, fixed shift 1/6; no global or attainment'}
print(json.dumps(out,indent=2))
