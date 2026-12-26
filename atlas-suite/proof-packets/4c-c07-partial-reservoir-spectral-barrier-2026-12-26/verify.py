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
a=json.loads((p/'primary-receipt.json').read_bytes());r=json.loads((p/'review-receipt.json').read_bytes());s=json.loads((p/'source-provenance.json').read_bytes())
assert r['pins']['Dot-C07-PartialReservoirSpectralBarrier-2026-12-26']==s['primary'] and r['primary_replay']=='exact'
assert a['uniform_volume_prefactor']==r['uniform_prefactor']==4 and a['spectral_root']==r['spectral_root']=='(1+sqrt(17))/8'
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
# Independent exact disconnected-section coverage: union all affine preimages
# of d=2r-t whose half-circle (d,d+1/2) hits S. Not just extremal prefix/suffix.
def union_length(parts):
 out=[]
 for a,b in sorted(parts):
  if a>=b:continue
  if out and a<=out[-1][1]:out[-1]=(out[-1][0],max(b,out[-1][1]))
  else:out.append((a,b))
 return sum(b-a for a,b in out)
section=0;minratio=F(1)
for k in range(-5,11):
 t=F(k,20);I=(t,F(1,2)) if t>=0 else (F(0),F(1,2)+t)
 cells=[(F(i,20),F(i+1,20)) for i in range(10) if I[0]<=F(i,20)<F(i+1,20)<=I[1]]
 for bits in range(1,1<<len(cells)):
  S=[c for i,c in enumerate(cells) if bits>>i&1];beta=F(len(S),20)
  cover=[]
  for a,b in S:
   for j in range(-2,3):
    cover.append((max(I[0],(a-F(1,2)+j+t)/2),min(I[1],(b+j+t)/2)))
  mass=union_length(cover);assert mass>=beta/2;minratio=min(minratio,mass/beta);section+=1
# Independent actual partial B and B' physical open-box tests via alternate IDD.
def prepend_a(A,B,a):return combine([(a,a+F(1,2),A),(a+F(1,2),a+F(3,4),pre(B))])
def inter(A,B):return overlay(A,overlay(A,B,True),True)
def trim(A,lo,hi):
 if not A:return EMPTY
 return combine((max(a,lo),min(b,hi),c)for a,b,c in A)
def choices(A):return (EMPTY,A,trim(A,F(0),F(1,2)),trim(A,F(1,5),F(4,5)))
seeds=[combine([(F(0),F(1,100),FULL),(F(99,100),F(1),FULL)]),combine([(F(0),F(1,6),FULL)]),combine([(F(1,20),F(1,10),FULL),(F(2,5),F(9,20),FULL)])]
shifts=(F(0),F(1,6),F(1,4));two=0;diag=0;maxratio=F(0)
for A in seeds:
 QA=hole(A);q=volume(QA)
 for B in choices(QA):
  b=volume(B)
  for a in shifts:
   Z=prepend_a(A,B,a);QZ=hole(Z);q1=volume(QZ);assert q1<=q/2+b/4
   for Bp in choices(QZ):
    bp=volume(Bp);tb=volume(inter(Bp,combine([(a,a+F(1,2),B)])))
    Ep=volume(overlay(QZ,reflect(msum(Z,pre(Bp))),True));Fp=volume(overlay(pre(Bp),reflect(msum(Z,Z)),True))
    assert 0<=tb<=bp and tb>=bp+b/4-q/2 and Ep<=q1-tb/2 and Fp<=bp-tb/2;diag+=1
    for a2 in shifts:
     Z2=prepend_a(Z,Bp,a2);q2=volume(hole(Z2));assert q2<=q1/2+bp/4 and q2<=q1/2+bp/4-3*tb/8 and q2<=(q1+q)/4;two+=1
     if q:maxratio=max(maxratio,q2/q)
# Rational root bracket and loss threshold.
poly=lambda x:4*x*x-x-1
assert poly(F(5,8))<0<poly(F(13,20)) and F(13,20)**2<F(1,2)
# Operator countercontrol: high root active only at relative v<1/100.
A=seeds[0];B=hole(A);Z=combine([(F(0),F(1,2),A),(F(1,2),F(51,100),pre(B))]);outside=volume(hole(Z));assert outside>=F(1,200)
assert section==r['alternate_full_section_controls'] and str(minratio)==r['smallest_section_cover_ratio'] and diag==r['actual_partial_diagonal_cases'] and two==r['actual_partial_two_shift_cases'] and str(maxratio)==r['max_observed_q2_q'] and outside==F(r['variable_high_root_example_hole'])==F(6,625)
tex=json.loads((p/'tex-compile-receipt.json').read_bytes());assert tex['exit']==0 and tex['tex_warnings']==0 and tex['paper_tex_sha256']==hashlib.sha256((p/'paper.tex').read_bytes()).hexdigest()
print('PASS',section,'exact section controls,',diag,'actual partial diagonal cases,',two,'two-shift cases; fixed-child architecture only')
