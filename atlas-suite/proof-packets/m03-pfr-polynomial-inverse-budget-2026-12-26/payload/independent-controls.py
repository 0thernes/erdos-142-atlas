from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
import json,math,hashlib,subprocess,sys,urllib.request
P=Path(__file__).resolve().parent
pins=json.loads((P/'source-pins.json').read_bytes())
old=json.loads(subprocess.check_output([sys.executable,'-B',str(P/'primary-controls.py'),'--compare',str(P/'primary-receipt.json')]))
members=6;pre=13  # historical authenticated receipt counts, not local inputs
# Test every minimizer X, every C subset of a distinct grid, and each induction increment.
p=5
def add(a,b):return tuple((x+y)%p for x,y in zip(a,b))
def neg(a):return tuple(-x%p for x in a)
def sumset(A,B):return {add(a,b)for a in A for b in B}
def subs(S,empty=False):
 s=tuple(S)
 for n in range(0 if empty else 1,len(s)+1):
  for z in combinations(s,n):yield set(z)
D=list(product(range(3),range(2)));E=[(0,0),(1,1),(2,3),(3,2),(4,4)]
sumchecks=0;induction=0;minimizers=0
for B in subs(D):
 nb={neg(b)for b in B};K=F(len(sumset(B,nb)),len(B))
 rows=[(F(len(sumset(X,nb)),len(X)),X)for X in subs(B)];r=min(x for x,_ in rows)
 for f,X in rows:
  if f!=r:continue
  minimizers+=1
  for C in subs(E,True):
   assert len(sumset(sumset(X,nb),C))<=r*len(sumset(X,C));sumchecks+=1
   for c in set(E)-C:
    XC=sumset(X,C);X0={x for x in X if add(x,c)in XC}
    oldsum=sumset(sumset(X,nb),C)
    assert sumset(sumset(X0,nb),{c})<=oldsum
    delta=len(sumset(sumset(X,nb),C|{c}))-len(oldsum)
    assert delta<=r*(len(X)-len(X0));induction+=1
  assert len(sumset(B,B))<=len(sumset(sumset(X,nb),nb))<=r*r*len(X)<=K*K*len(B)
# Exhaustive partial graphs (6 options per first coordinate, -1 absent) with every small J.
V=list(product(range(5),repeat=2));Jlist=[{(0,0)}]+[{(i,i*m%5)for i in range(5)}for m in range(5)]+[{(0,i)for i in range(5)}]
gchecks=0;actual_affine=0
for ys in product(range(-1,5),repeat=5):
 B={(x,y)for x,y in enumerate(ys)if y>=0}
 if not B:continue
 for J in Jlist:
  if len(J)>len(B):continue
  cosets={}
  for u in B:
   w=min(sumset({u},J));cosets.setdefault(w,set()).add(u)
  t=len(cosets);w,H0=max(cosets.items(),key=lambda kv:len(kv[1]))
  pi={x for x,y in J};vertical={y for x,y in J if x==0}
  assert len(H0)*t>=len(B) and len(pi)*len(vertical)==len(J) and len(vertical)<=t
  # For nonzero pi in this 1D source the line is graph y=m*x; otherwise section0.
  slope=next((y for x,y in J if x==1),0)
  groups={}
  for x,y in H0:
   z=(y-w[1]-slope*(x-w[0]))%5;groups.setdefault(z,[]).append((x,y))
  z,G0=max(groups.items(),key=lambda kv:len(kv[1]));intercept=(w[1]-slope*w[0]+z)%5
  assert all(y==(slope*x+intercept)%5 for x,y in G0) and len(G0)*t*t>=len(B)
  actual_affine+=len(G0);gchecks+=1
# A vertical subgroup of size 5 may occur even for a genuine graph, so coset extraction is not a graph assumption.
B={(x,x*x%5)for x in range(5)};J={(0,y)for y in range(5)}
assert len(B)==len(J) and len({min(sumset({x},J))for x in B})==5 and len({y for x,y in J if x==0})==5
arith=0
for M,c in product(range(1,17),(1,2,3,7)):
 K0=32*M**5;K=4194304*K0**10;t=(2*K*K)**c;L=16*M*K0*t*t
 assert K==2**72*M**50 and L==2**(9+290*c)*M**(6+200*c) and 8*M**3*L**3==2**(30+870*c)*M**(21+600*c)
 arith+=1
for a,d,c in product((F(1),F(1,2),F(3,7),F(1,8)),range(4),(1,2)):
 nu=F(1,5**d);r=21+600*c;Ac=2**(30+870*c);X=144**8*a**-20*nu**-12;M=math.ceil(X)
 assert M<=2*X
 val=a*a*min(F(1),F(26,25)*nu)*Ac*M**r/10;m=math.floor(val)+1
 assert m<=1+F(13,125)*Ac*(2*144**8)**r*a**-(20*r-2)*nu**-(12*r-1)
 arith+=1
out={'status':'PASS','primary_members':members,'prior_members':pre,'source_blobs':len(pins['source_pins']),'literature_sha256':pins['literature']['sha256'],'primary_replay':old,'minimizer_controls':minimizers,'petridis_all_C_controls':sumchecks,'actual_induction_controls':induction,'all_partial_graph_cover_controls':gchecks,'actual_affine_agreement_points_total':actual_affine,'loss_and_budget_controls':arith,'scope':'written source-specific PFR substitution, c existential, fixed-d polynomial inverse-density sufficient complexity, exponential baseline-depth dependence, no full density theorem/Lean'}
if '--compare'in sys.argv:assert out==json.loads((P/'independent-receipt.json').read_bytes())
print(json.dumps(out,indent=2))
