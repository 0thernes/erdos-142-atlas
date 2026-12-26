from pathlib import Path
from itertools import product
from fractions import Fraction as F
import hashlib,json,subprocess,sys,math,random
P=Path(__file__).resolve().parent
old=json.loads((P/'terminal-primary-receipt.json').read_bytes())
pins={'sources':[1,2,3]}
members=5
assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify-terminal-primary.py')]))==old
# Explicit axis-only monomial pivot: evaluate degree-r polynomials at 0, then each axis1..r.
p=7;axis=0
for r,t in product(range(1,4),range(1,6)):
 # Inverse evaluation on each axis: polynomial with zero constant and vanishing r nonzero points is zero.
 for a in product(range(p),repeat=r):
  if all(sum(a[k-1]*math.comb(r,k)*z**k for k in range(1,r+1))%p==0 for z in range(1,r+1)):assert not any(a)
  axis+=1
# Alternate exact anchored check of all cubic polynomials of one variable,
# using values rather than coefficient expansion; all y,h and five role permutations.
anchor=0;nonzero=0
for a in product(range(7),repeat=4):
 vals=[sum(c*x**k for k,c in enumerate(a))%7 for x in range(7)]
 for y,h in product(range(7),repeat=2):
  flag=len({vals[(y+i*h)%7]for i in range(5)})==1
  if h:assert flag==(a[1:]==(0,0,0));nonzero+=1
  else:assert flag
  for role in range(1,5):
   assert (len({vals[(y+i*h)%7]for i in range(-role,5-role)})==1)==flag
   anchor+=1
# Exact bias restriction independently enumerate all symmetric 2x2 polars and all lines.
V=list(product(range(7),repeat=2));dirs=[(0,1)]+[(1,i)for i in range(7)];rank=0;sat=0
for a,b,c in product(range(7),repeat=3):
 vker=sum((a*x+b*y)%7==0 and (b*x+c*y)%7==0 for x,y in V)
 B=F(vker,49)
 for u,v in dirs:
  restricted=1 if (a*u*u+2*b*u*v+c*v*v)%7==0 else F(1,7)
  assert restricted<=49*B
  sat+=restricted==49*B;rank+=1
# Direct terminal role subtraction using exact source epsilon and all rational beta<=24/125 grid.
e=F(1,7**5);b=F(24,125);q=F(17,2500)
reserve=q*q-4*b*e/(1-e);assert reserve==F(9489,17506250000)>0
margin=1-e-5*(1+e)*(b+q)-(1-5*b)*(1+e)/7
assert margin==F(2452,14706125)>0
terminal=0
for den in range(1,201):
 for num in range(den+1):
  beta=F(num,den)
  if beta>b:continue
  for h in range(1,6):
   x=1-e-5*(1+e)*(beta+q)-(1-5*beta)*(1+e)*F(1,7**h)
   assert x>=margin and q*q>4*beta*e/(1-e);terminal+=1
# Exactly verify diagonal bookkeeping on finite random subsets of actual 2D scalar/mixed atoms.
rng=random.Random(26);diag=0
for typ in range(3):
 f=lambda x:((x[0]**3+2*x[1]**3)%7,) if typ==0 else ((x[0]**2+x[1]**2)%7,) if typ==1 else (x[0],(x[0]*x[1]+x[1]**3)%7)
 vals={x:f(x)for x in V}
 for target in set(vals.values()):
  W={x for x in V if vals[x]==target};pairs=[(x,h)for x in W for h in V if all(tuple((a+i*b)%7 for a,b in zip(x,h))in W for i in range(5))]
  for _ in range(4):
   B={x for x in W if rng.randrange(3)==0}
   for role in range(5):
    allbad=sum(tuple((a+role*b)%7 for a,b in zip(x,h))in B for x,h in pairs)
    properbad=sum(h!=(0,0) and tuple((a+role*b)%7 for a,b in zip(x,h))in B for x,h in pairs)
    assert allbad-properbad==len(B);diag+=1
   properA=sum(h!=(0,0) and all(tuple((a+i*b)%7 for a,b in zip(x,h))not in B for i in range(5))for x,h in pairs)
   allbase=len(pairs)
   allbad=sum(sum(tuple((a+i*b)%7 for a,b in zip(x,h))in B for x,h in pairs)for i in range(5))
   assert properA>=allbase-allbad-len(W)+5*len(B)
out={'status':'PASS','primary_members':members,'source_blobs':len(pins['sources']),'primary_replay':old,'axis_polynomial_pivots':axis,'alternate_anchored_role_controls':anchor,'nonzero_direction_controls':nonzero,'quadratic_restriction_controls':rank,'restriction_equality_cases':sat,'proper_terminal_margin':str(margin),'squared_reserve':str(reserve),'terminal_threshold':'101/125','terminal_grid_controls':terminal,'actual_diagonal_subtraction_controls':diag,'scope':'primary mathematical PASS; proper-density threshold sharpened under identical joint-rank and dimension assumptions, no low-density increment, full Lean, integer or global r5'}
if '--compare'in sys.argv:assert out==json.loads((P/'terminal-review-receipt.json').read_bytes())
print(json.dumps(out,indent=2))
