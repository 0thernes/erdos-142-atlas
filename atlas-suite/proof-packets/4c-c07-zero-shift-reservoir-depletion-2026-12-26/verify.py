from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json
p=Path(__file__).resolve().parent
seen=set()
for line in (p/'MANIFEST.sha256').read_text().splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and hashlib.sha256(q.read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
a=json.loads((p/'primary-receipt.json').read_bytes());r=json.loads((p/'independent-receipt.json').read_bytes());s=json.loads((p/'source-provenance.json').read_bytes())
assert r['primary']==s['primary'] and r['primary_replay']=='exact' and a['telescoping_controls']==24576
# Independent arbitrary rational torus witnesses, exact full preimage including both lifts.
T=lambda x:(F(1,2)-2*x)%1
witness=0
for n in (7,11,20,32):
 for k in range(n):
  b=F(k,n);z=(F(1,2)-b)/2%1
  for c in (z,(z+F(1,2))%1):
   assert T(c)==b and 2*c%1==(F(1,2)-b)%1
   y=(F(1,2)-c-b)%1;assert T(y)==b and (b+y)%1==(F(1,2)-c)%1;witness+=1
roots=0
for n in (9,13,24,37):
 for k in range(1,n):
  u=F(k,2*n);x=F(1,2)-u;v=F(k,4*n)
  assert 0<x/2<F(1,2) and 2*(x/2)==x and F(1,2)<F(1,2)+x/2<F(3,4) and 2*(F(1,2)+x/2)%1==x
  assert 0<F(1,2)-2*v<F(1,2) and F(1,2)<F(1,2)+v<F(3,4) and F(1,2)-2*v+F(1,2)+v==1-v
  roots+=2
# Independent exact interval-set calculation for the shifted and zero-shift variants A=B=(0,1/6).
# Endpoints are null; use midpoint elementary cells for exact measures of these finite unions.
A=[(F(0),F(1,6))];C=[(F(1,6),F(1,4)),(F(2,3),F(3,4))]
def wrap(l,r):
 return [(max(F(0),l-k),min(F(1),r-k)) for k in range(l.__floor__(),r.__floor__()+1) if max(F(0),l-k)<min(F(1),r-k)]
def ss(A,B):return [v for (a,b),(c,d)in product(A,B) for v in wrap(a+c,b+d)]
def contains(S,x):return any(a<x<b for a,b in S)
rectchecks=0
areas=[]
for shift in (F(0),F(1,4)):
 L=wrap(shift,shift+F(1,2));H=wrap(shift+F(1,2),shift+F(3,4));X=[L,H];Y=[A,C]
 SR=[(ss(X[i],X[j]),ss(Y[i],Y[j]))for i,j in ((0,0),(0,1),(1,1))]
 # all input and reflected sum interval breakpoints lie on /12 grid
 assert all((12*a).denominator==1 and (12*b).denominator==1 for l in X+Y+[w for r in SR for w in r] for a,b in l)
 hole=F(0)
 for i,j in product(range(12),repeat=2):
  x,y=F(2*i+1,24),F(2*j+1,24);xx,yy=(F(1,2)-x)%1,(F(1,2)-y)%1
  Z=any(contains(X[k],x)and contains(Y[k],y)for k in (0,1));S=any(contains(a,xx)and contains(b,yy)for a,b in SR)
  if Z and not S:hole+=F(1,144)
  rectchecks+=1
 areas.append(str(hole))
assert areas==['0','1/48']
# Exact telescope with inequality slack, rather than saturation of recurrence.
rec=0
for fractions in product((F(0),F(1,3),F(1,2),F(1)),repeat=6):
 V,q=F(7,24),F(1,288);V0,q0=V,q;total=F(0)
 for n,frac in enumerate(fractions,1):
  b=q*frac;total+=2**(n-1)*b;V=V/2+b/4;q=(q-b)/4 # intentionally allow slack in q inequality
  assert 2**n*V==V0+total/2 and 2**n*q+total<=q0 and V0<=2**n*V<=V0+q0/2;rec+=1
# Product seed factor approaches 3/4 from below; exact positive mass controls.
for n in range(1,41):
 V,c=F(2,5),F(1,15);b=V**n-(V-c)**n;ratio=(V**n/2+b/4)/V**n;assert ratio==F(3,4)-(1-c/V)**n/4 and F(1,2)<ratio<F(3,4)
assert witness==r['suffix_lift_controls'] and roots==r['strict_root_controls'] and rectchecks==r['exact_rectangle_cells'] and rec==r['slack_telescope_controls']
assert areas==[r['zero_shift_hole'],r['shift_quarter_hole']]
tex=json.loads((p/'tex-compile-receipt.json').read_bytes());assert tex['exit']==0 and tex['tex_warnings']==0 and tex['paper_tex_sha256']==hashlib.sha256((p/'paper.tex').read_bytes()).hexdigest()
print('PASS exact reservoir controls, shifted counterexample q=1/48, and fixed-seed telescope; no global conclusion')
