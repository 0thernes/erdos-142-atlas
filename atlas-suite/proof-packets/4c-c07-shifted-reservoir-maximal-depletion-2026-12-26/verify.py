from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter,defaultdict
from itertools import product
import hashlib,json
p=Path(__file__).resolve().parent
seen=set()
for line in (p/'MANIFEST.sha256').read_text().splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and hashlib.sha256(q.read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
load=lambda n:json.loads((p/n).read_bytes());orig=load('IDD-primary.json');review=load('IDD-review.json');depl=load('depletion-review.json');ren=load('renewal-review.json');prov=load('source-provenance.json');assert review['pins']['Dot-C07-ShiftedReservoirIDD-2026-12-26']==prov['IDD_primary'] and depl['pins']['Dot-C07-MaximalReservoirAllShiftDepletion-2026-12-26']==prov['depletion_primary'] and ren['primary']==prov['renewal_primary']
assert orig['scope']=='exact finite IDD volume diagnostics; no asymptotic cycle' and depl['uniform_two_step_cap']=='3/16' and depl['uniform_scaled_volume_bound']=='V0+5q0'
# Alternate immutable nested interval tuples. Empty and singleton zero-dimensional leaf.
EMPTY=();FULL=1
# Cached structural hash; representation remains immutable nested tuples.
class Node:
 def __init__(self,parts):self.parts=parts;self.h=hash(parts)
 def __hash__(self):return self.h
 def __eq__(self,o):return self is o or isinstance(o,Node) and self.h==o.h and self.parts==o.parts
 def __iter__(self):return iter(self.parts)
 def __bool__(self):return True
intern={}
def canonical(parts):
 if not parts:return EMPTY
 key=tuple(parts);n=intern.get(key)
 if n is None:n=Node(key);intern[key]=n
 return n
# Each operation uses endpoint sweeps with active contributions (not midpoint querying).
def combine(parts):
 out=[]
 for a,b,c in parts:
  if not c or a>=b:continue
  if out and out[-1][1]==a and out[-1][2]==c:out[-1]=(out[-1][0],b,c)
  else:
   assert not out or out[-1][1]<=a;out.append((a,b,c))
 return canonical(out)
def wrap(l,h):
 if h-l>=1:return [(F(0),F(1))]
 return [(max(F(0),l-k),min(F(1),h-k))for k in range(l.__floor__(),h.__floor__()+1) if max(F(0),l-k)<min(F(1),h-k)]
@lru_cache(None)
def overlay(A,B,diff=False):
 if not A:return EMPTY if diff else B
 if not B:return A
 if A==B:return EMPTY if diff else A
 if A==FULL or B==FULL:assert A==B==FULL
 events=defaultdict(list)
 for i,E in enumerate((A,B)):
  for a,b,c in E:events[a].append((i,1,c));events[b].append((i,-1,c))
 state=[EMPTY,EMPTY];out=[];xs=sorted(events)
 for x,y in zip(xs,xs[1:]):
  # close old intervals before opening new ones at equal coordinate
  for i,s,c in sorted(events[x],key=lambda z:z[1]):
   if s<0:assert state[i]==c;state[i]=EMPTY
   else:assert not state[i];state[i]=c
  out.append((x,y,overlay(state[0],state[1],diff)))
 return combine(out)
def sweep(parts):
 events=defaultdict(list)
 for a,b,c in parts:
  if c and a<b:events[a].append((1,c));events[b].append((-1,c))
 active=Counter();out=[];xs=sorted(events)
 for x,y in zip(xs,xs[1:]):
  for s,c in events[x]:
   active[c]+=s
   if not active[c]:del active[c]
  assert all(v>0 for v in active.values());z=EMPTY
  for c in active:z=overlay(z,c)
  out.append((x,y,z))
 return combine(out)
@lru_cache(None)
def reflect(A):
 if A in (EMPTY,FULL):return A
 return sweep((x,y,reflect(c)) for a,b,c in A for x,y in wrap(F(1,2)-b,F(1,2)-a))
@lru_cache(None)
def pre(A):
 if A in (EMPTY,FULL):return A
 return sweep((x,y,pre(c)) for a,b,c in A for k in (0,1)for x,y in wrap((F(1,2)-b+k)/2,(F(1,2)-a+k)/2))
@lru_cache(None)
def msum(A,B):
 if not A or not B:return EMPTY
 if A==B==FULL:return FULL
 return sweep((x,y,msum(c,e))for a,b,c in A for u,v,e in B for x,y in wrap(a+u,b+v))
@lru_cache(None)
def volume(A):
 if A==EMPTY:return F(0)
 if A==FULL:return F(1)
 return sum((b-a)*volume(c)for a,b,c in A)
@lru_cache(None)
def hole(A):return overlay(A,reflect(msum(A,A)),True)
L=(F(1,6),F(2,3));R=(F(2,3),F(11,12))
def prepend(A,B):return combine([(*L,A),(*R,pre(B))])
A=combine([(F(0),F(1,100),FULL),(F(99,100),F(1),FULL)]);stages=[];transitionchecks=0
for i,row in enumerate(orig['stages']):
 B=hole(A);assert volume(A)==F(row['volume']) and volume(B)==F(row['reusable'])
 stages.append({'stage':i,'volume':str(volume(A)),'reusable':str(volume(B))});print(stages[-1],flush=True)
 if i==6:break
 C=pre(B);E=overlay(B,reflect(msum(A,C)),True);Fpart=overlay(C,reflect(msum(A,A)),True)
 new=prepend(A,B);expected=combine([(*L,E),(*R,Fpart)]);actual=hole(new)
 assert actual==expected and volume(actual)==volume(E)/2+volume(Fpart)/4;transitionchecks+=1
 A=new
# Exact immediate optimization using independent analytic weight table,
# exhaustive feasible aggregate (D,E,F,DcapE) rational choices on small grid.
M=F(1,8);opt=0
for d,e,f,k in product(range(5),repeat=4):
 if k>min(d,e):continue
 ds,es,fs,ks=(M*x for x in (d,e,f,k));values=[(ks+ds)/4,(ks+es)/4,es/2+fs/4,(ds+es)/4]
 assert max(values)==max(values[2:]);opt+=1
 if d==0:assert values[2]>=max(values)
# Elementary alternate operation checks against a discrete rational coordinate
# arrangement using 2D synthetic boxes. Exact open-cell support, not lattice group sums.
def boxes(A):
 if A==FULL:return [()]
 return [((a,b),)+x for a,b,c in A for x in boxes(c)]
def membership(A,pt):
 if not pt:return A==FULL
 return any(a<pt[0]<b and membership(c,pt[1:]) for a,b,c in A) if A not in (EMPTY,FULL) else False
def torusboxsum(P,R):return list(product(*[wrap(a+c,b+d)for(a,b),(c,d)in zip(P,R)]))
X=combine([(F(0),F(1,3),combine([(F(1,5),F(2,5),FULL)])),(F(1,2),F(3,4),combine([(F(3,5),F(4,5),FULL)]))]);Y=reflect(X);Z=msum(X,Y);explicit=[box for a,b in product(boxes(X),boxes(Y))for box in torusboxsum(a,b)]
axes=[sorted({F(0),F(1)}|{x for box in explicit+boxes(Z)for x in box[k]})for k in (0,1)];checks=0
for pt in product(*[[(a+b)/2 for a,b in zip(ax,ax[1:])]for ax in axes]):
 truth=any(all(a<x<b for(a,b),x in zip(box,pt))for box in explicit);assert membership(Z,pt)==truth;checks+=1
# Alternate exact root interval lengths from intersection of direct affine preimages.
def length_inter(A,B):return max(F(0),min(A[1],B[1])-max(A[0],B[0]))
def phih(t):return ((min(t,F(1,2)-t)/2 if t>=0 else -t/2),length_inter((F(0),F(1,4)),(t,t+F(1,4))))
rootchecks=0
for i in range(-150,301):
 t=F(i,600);I=(t,F(1,2)) if t>=0 else (F(0),F(1,2)+t);phi,h=phih(t);ell=I[1]-I[0]
 # Exact direct failure interval in d=2r-t coordinate; halves of lengths.
 D=(2*I[0]-t,2*I[1]-t);failure=(F(1,2),F(1,2)+t) if t>=0 else (F(1,2)+t,F(1,2))
 assert length_inter(D,failure)/2==phi
 # Exceptional inverse lift is exactly (t+r)%1>1/2; preimage shifted intervals.
 exc=sum(length_inter(I,(F(1,2)+k-t,1+k-t))for k in (-1,0,1));assert exc==2*phi
 assert ell+h<=F(3,4) and phi<=F(1,8) and h<=F(1,4) and max(3*h/4,3*phi/4+h/4)<=F(3,16)
 rootchecks+=4
# Exact two-step physical finite open-box measure class via alternate IDD.
def prepend_a(A,B,a):return combine([(a,a+F(1,2),A),(a+F(1,2),a+F(3,4),pre(B))])
def E_F(A,B):
 C=pre(B);return overlay(B,reflect(msum(A,C)),True),overlay(C,reflect(msum(A,A)),True)
seeds=[combine([(F(0),F(1,100),FULL),(F(99,100),F(1),FULL)]),combine([(F(0),F(1,6),FULL)]),combine([(F(1,20),F(1,10),FULL),(F(2,5),F(9,20),FULL)]),combine([(F(0),F(1),FULL)])]
shifts=[F(i,24)for i in range(7)];twostep=0;one=0;ratios=[]
for A in seeds:
 B=hole(A);q=volume(B);e,f=map(volume,E_F(A,B))
 for a in shifts:
  Z=prepend_a(A,B,a);B1=hole(Z);q1=volume(B1);t=F(1,2)-3*a;phi,h=phih(t);ell=(F(1,2)-t if t>=0 else F(1,2)+t)
  assert q1==ell*e+h*f and q1<=F(3,4)*q
  Ep,Fp=map(volume,E_F(Z,B1));assert Ep<=phi*e+h*(q-e) and Fp<=phi*e+h*f;one+=1
  for a2 in shifts:
   Z2=prepend_a(Z,B1,a2);q2=volume(hole(Z2));assert q2<=Ep/2+Fp/4<=F(3,16)*q;twostep+=1
   if q:ratios.append(q2/q)
for n in range(100):
 finite=sum(2**i*(F(3,16)**(i//2))*(F(3,4)if i%2 else 1) for i in range(n))/2
 assert finite<=5
assert stages==review['alternate_stages'] and transitionchecks==review['shape_transition_checks'] and opt==review['immediate_max_controls'] and checks==review['synthetic_2D_sum_cells']
assert rootchecks==depl['alternate_root_geometry_checks'] and one==depl['actual_first_shift_cases'] and twostep==depl['actual_two_shift_cases'] and str(max(ratios))==depl['max_observed_q2_q']
tex=load('tex-compile-receipt.json');assert tex['exit']==0 and tex['tex_warnings']==0 and tex['paper_tex_sha256']==hashlib.sha256((p/'paper.tex').read_bytes()).hexdigest()
print('PASS independent seven-stage IDD, six shape transitions,',twostep,'physical two-shift control cases; maximal-only theorem, no general 4c')
