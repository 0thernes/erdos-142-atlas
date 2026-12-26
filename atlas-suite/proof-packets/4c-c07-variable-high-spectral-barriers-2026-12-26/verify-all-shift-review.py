from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json
pins={'Dot-C07-VariableHighAllShiftSpectralBarrier-2026-12-26':'8239eac93b481f53fd8049766088accb8c1d174339eaa1984e1bafdae712ca4e','Dot-C07-VariableHighShiftSixthBarrier-2026-12-26':'0c9d0205bfaa9767ebb94d4cd28b818bf29ef9fb2a5e3aa246e003cc2cd2afa4','Dot-C07-PartialReservoirSpectralBarrier-2026-12-26':'44bc3f2865ba81486e1f23a5b7576614224ca9d40e8e6d0eecae97d25177437e'}
H=lambda b:hashlib.sha256(b).hexdigest();members=0
# Recorded predecessor/primary membership count; public replay is arithmetic only.
members=12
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
def prepend(a,A,high):
 return [((a,a+F(1,2)),)+box for box in A]+[((a+F(1,2)+v,a+F(1,2)+w),)+c for v,w,Bs in high for box in Bs for c in tinv(box)]
def Jrange(theta):
 if theta>=0:return (F(0),theta/2)
 return (F(1,4)+theta/2,F(1,4))
def ov(a,b):return max(F(0),min(a[1],b[1])-max(a[0],b[0]))
# Direct exact continuous root partition (via physical low coordinate,
# rather than the primary wrapped x-arc). Verify endpoints too.
root=own=wrap=0
for i in range(121):
 a=F(i,480);th=F(1,2)-3*a;jr=Jrange(th)
 for j in range(1,80):
    w=F(j,320);u=(th-2*w)%1
    insidej=jr[0]<w<jr[1]
    assert insidej==(0<u<F(1,2))
    if insidej:
      # physical target at new low root reached by both identical high roots.
      p=a+F(1,2)+w;z=a+u
      assert (2*p+z-F(1,2))%1==0
      # high target reached by same high root and this low root.
      assert (p+z+p-F(1,2))%1==0
      assert 0<(th-u)%1<F(1,2);own+=1
    else:
      # integrate actual eligible u via affine threshold and wrap,
      # x=(theta-u) mod1 in (.5+w,1).
      seg=[]
      for k in (-1,0,1):
        l=max(F(0),th-1-k);r=min(F(1,2),th-F(1,2)-w-k)
        if l<r:seg.append((l,r))
      lam=length(seg)
      expected=(F(1,2)-max(w,th)) if th>=0 else (F(1,2)+th-w)
      assert lam==expected
      if th<=F(1,4):assert lam>=F(1,8)
      else:assert jr[1]-jr[0]>=F(1,8)
      # Own-root HH losses, if present, must lie outside these LH ranges.
      if jr[0]<jr[1]:
        jr_lo=(th-2*jr[1])%1;jr_hi=(th-2*jr[0])%1
        if th>=0:lo,hi=F(0),th
        else:lo,hi=F(1,2)+th,F(1,2)
        assert all(ov((lo,hi),v)==0 for v in seg)
      wrap+=1
    root+=1
# Exact two-step actual variable-high rectangle families over multiple
# shifts, chosen open arrangement cells as actual pointwise Q_Z subset.
runs=0;cells=0;first_diagonal=0;second_inverse=0
for a,a2 in product((F(0),F(1,12),F(1,6),F(1,4)),repeat=2):
 lo,hi=F(1,100),F(2,100);mid=(lo+hi)/2;A=[((lo,hi),)]
 V,q,QA,c=arrangement(A);assert V==q==hi-lo
 Z=prepend(a,A,[(F(0),F(1,16),[((lo,mid),)]),(F(1,16),F(1,4),[((mid,hi),)])])
 V1,q1,QZ,c1=arrangement(Z);b=(hi-lo)/2;assert V1==V/2+b/4 and q1<=q/2+b/4
 lows=[x for x in QZ if x[0][1]<=a+F(1,2)];highs=[x for x in QZ if x[0][0]>=a+F(1,2)]
 d=q/2-sum(map(vol,lows));assert d>=0
 C1=[max(lows,key=vol)] if lows else [];C2=[max(highs,key=vol)] if highs else C1[:]
 H=[(F(0),F(1,8),C1),(F(1,8),F(1,4),C2)]
 Z2=prepend(a2,Z,H);V2,q2,Q2,c2=arrangement(Z2)
 bp=sum(4*(w-v)*sum(map(vol,bs)) for v,w,bs in H)
 t=sum(4*(w-v)*sum(vol(x) for x in bs if x in lows) for v,w,bs in H)
 assert t>=bp+b/4-q/2
 th=F(1,2)-3*a2;jr=Jrange(th)
 bJ=sum(4*ov((v,w),jr)*sum(map(vol,bs)) for v,w,bs in H)
 tJ=sum(4*ov((v,w),jr)*sum(vol(x) for x in bs if x in lows) for v,w,bs in H)
 tO=t-tJ;bO=bp-bJ
 q2L=sum(vol(x) for x in Q2 if x[0][1]<=a2+F(1,2));q2H=q2-q2L
 assert q2L<=q1/2-bJ/2
 assert q2H<=bp/4-bJ/4-tO/8
 assert V2==V1/2+bp/4 and q2<=3*q1/8+3*q/16
 if th<=F(1,4):assert q2L<=q1/2-bJ/2-tO/16+d/8
 else:assert q2<=5*q1/8
 # Verify first witness root identity on each actual shift and distinct v0,r.
 for r,v in product((F(1,61),F(15,61),F(29,61)),(F(1,17),F(3,17))):
    c0=a+r;p0=a+F(1,2)+v;bb=(F(1,2)-2*(F(1,2)-c0-p0))%1
    assert (bb-a)%1==(2*r+2*v-(F(1,2)-3*a))%1;first_diagonal+=1
    X=[(F(1,2)-c0)/2%1,((F(1,2)-c0)/2+F(1,2))%1]
    targets=[(F(1,2)-z-2*a)%1 for z in X]
    assert (targets[1]-targets[0])%1==F(1,2)
    good=[x for x in targets if 0<(x-F(1,2)-v)%1<F(1,2)]
    assert len(good)==1 or any((x-F(1,2)-v)%1 in (0,F(1,2)) for x in targets);second_inverse+=1
 runs+=1;cells+=c+c1+c2
# Independent elimination including all signed-deficit extreme corners.
eliminate=0
for q,q1,b,bp,d in product([F(i,6) for i in range(7)],repeat=5):
 if b>q or bp>q1 or d>q/2 or q1>q/2+b/4-d:continue
 t=max(F(0),bp+b/4-q/2)
 assert q1/2+bp/4-3*t/16+d/8<=3*q1/8+3*q/16
 assert 5*q1/8<=3*q1/8+3*q/16;eliminate+=1
class Q57:
 def __init__(self,a=0,b=0):self.a=F(a);self.b=F(b)
 def __add__(self,o):
    if not isinstance(o,Q57):o=Q57(o)
    return Q57(self.a+o.a,self.b+o.b)
 __radd__=__add__
 def __neg__(self):return Q57(-self.a,-self.b)
 def __sub__(self,o):return self+-o
 def __mul__(self,o):
    if not isinstance(o,Q57):o=Q57(o)
    return Q57(self.a*o.a+57*self.b*o.b,self.a*o.b+self.b*o.a)
 __rmul__=__mul__
 def __truediv__(self,o):
    if not isinstance(o,Q57):o=Q57(o)
    d=o.a*o.a-57*o.b*o.b;assert d
    return self*Q57(o.a/d,-o.b/d)
 def __eq__(self,o):
    if not isinstance(o,Q57):o=Q57(o)
    return (self.a,self.b)==(o.a,o.b)
 def pos(self):
    a,b=self.a,self.b
    if a>=0 and b>=0:return a>0 or b>0
    if a<=0 and b<=0:return False
    return a*a>57*b*b if a>0 else 57*b*b>a*a
 def __pow__(self,n):
    v=Q57(1)
    for _ in range(n):v=v*self
    return v
s=Q57(0,1);R=(s+3)/16;T=(Q57(3)-s)/16
A=(s+9)/(s*2);B0=(s-9)/(s*2);CR=2*(s+9)/(s*(s-5));CT=2*(Q57(9)-s)/(s*(s+5))
assert CR+CT==F(7,4) and (Q57(F(7,4))-CR).pos() and CT.pos() and (Q57(F(3,4))-CT).pos()
assert (T+F(1,2)).pos() and (-T).pos() and (R-F(5,8)).pos() and (Q57(F(2,3))-R).pos()
q0,q1=F(1),F(3,4);v=F(1);rec=0
for n in range(160):
 assert A*R**n+B0*T**n==q0
 assert CR*R**n+CT*T**n-Q57(F(3,4)*F(1,2)**n)==v
 assert (CR*R**n-v).pos()
 v=v/2+q0/4;q0,q1=q1,3*q1/8+3*q0/16;rec+=1
out={'primary_manifest':pins['Dot-C07-VariableHighAllShiftSpectralBarrier-2026-12-26'],'manifest_members_receipt':members,'actual_root_controls':root,'own_diagonal_controls':own,'O_wrap_controls':wrap,'actual_variable_high_two_step_cases':runs,'exact_arrangement_cells':cells,'first_shift_diagonal_checks':first_diagonal,'inverse_root_checks':second_inverse,'elimination_controls':eliminate,'Q57_prefactor_recurrence':rec,'scope':'constant low variable high full inverse and arbitrary allowed shifts, no global or attainment'}
print(json.dumps(out,indent=2))
