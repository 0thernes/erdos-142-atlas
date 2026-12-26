from pathlib import Path
from fractions import Fraction as F
from itertools import product,permutations
from functools import cmp_to_key
from collections import Counter
import math,json,hashlib,subprocess,sys,random
P=Path(__file__).resolve().parent
pins=json.loads((P/'source-pins.json').read_bytes())
prov=json.loads((P/'source-receipts.json').read_bytes())
members=len(prov['primary']['members']);prev=sum(q['members']for q in pins['predecessor_receipts'])
# Alternate exact sqrt5 representation for squared Fourier magnitudes.
def sign(u):
 x,y=u
 if x==0:return (y>0)-(y<0)
 if y==0:return (x>0)-(x<0)
 if x>0 and y>0:return 1
 if x<0 and y<0:return -1
 c=x*x-5*y*y
 return ((c>0)-(c<0))*((x>0)-(x<0))
def add(u,v):return (u[0]+v[0],u[1]+v[1])
def sub(u,v):return (u[0]-v[0],u[1]-v[1])
def mul(u,v):return (u[0]*v[0]+5*u[1]*v[1],u[0]*v[1]+u[1]*v[0])
def cmp(u,v):return sign(sub(u,v))
def norm(hist):
 c=[sum(hist[i]*hist[(i+j)%5]for i in range(5))for j in range(3)]
 return (2*c[0]-c[1]-c[2],c[1]-c[2]) # twice unnormalized squared modulus
def physical_u2(A,N):
 C=Counter(tuple((x+y)%5 for x,y in zip(a,b)) for a,b in product(A,repeat=2))
 return F(sum(v*v for v in C.values()),N**3)
rng=random.Random(1205);fourier=0;top=0;sum_checks=0
for n,As in [(1,[{(i,)for i in range(5)if mask>>i&1}for mask in range(1,32)]),(2,[{x for x in product(range(5),repeat=2)if rng.randrange(4)<2}for _ in range(100)])]:
 V=list(product(range(5),repeat=n));N=len(V);nz=V[1:]
 for B in As:
  if not B:continue
  rho=F(len(B),N);values=[]
  for v in nz:
   hist=[0]*5
   for x in B:hist[sum(a*b for a,b in zip(v,x))%5]+=1
   values.append(norm(hist))
  values.sort(key=cmp_to_key(cmp),reverse=True)
  zz=(4*len(B)**4,0)
  for v in values:zz=add(zz,mul(v,v))
  U2=physical_u2(B,N);assert zz==(4*N**4*U2,0);sum_checks+=1
  for s in (1,2,3,4,5,24,30):
   cap=(max(F(sum(sum(a*b for a,b in zip(v,x))%5==k for x in B),N//5)for v in nz for k in range(5)) if s==1 else F(1))
   # n=1 and s>=1 singleton fibers all valid; max formula equals1.
   eta=cap/rho-1;z=(0,0)
   for v in values[:s]:z=add(z,v)
   assert sign(sub((2*N**2*eta*rho*rho,0),z))>=0;top+=1
   assert U2<=(1+eta**2)*rho**4+eta*rho**3/s;fourier+=1
# All slot orderings on independent exact signed test functions over F5.
def norm4(f):return sum(f[x]*f[(x+a)%5]*f[(x+b)%5]*f[(x+a+b)%5]for x,a,b in product(range(5),repeat=3))/5**3
def norm8(f):return sum(math.prod(f[(x+sum(o*z for o,z in zip(bits,(a,b,c))))%5]for bits in product(range(2),repeat=3))for x,a,b,c in product(range(5),repeat=4))/5**4
allslot=0
for _ in range(48):
 fs=[[F(rng.randrange(-4,5),4)for _ in range(5)]for _ in range(4)]
 m2=[sum(x*x for x in f)/5 for f in fs];u2sq=[norm4([x*x for x in f])for f in fs];u3=[norm8(f)for f in fs]
 for roles in permutations(range(4)):
  g,a,b,c=roles
  # assign functions to four slots in fixed positional order; arbitrary roles of c etc.
  v=sum(math.prod(fs[j][(x+i*d)%5]for i,j in enumerate(roles))for x,d in product(range(5),repeat=2))/25
  for a,b,c in permutations(roles[1:]):
   assert v**8<=m2[a]**4*m2[b]**4*u2sq[c]*u3[g]
   allslot+=1
# Exact constants, both primary and separately refined three-plus-one.
assert F(11,10)*F(26,24)==F(143,120)<F(6,5)
assert 1+F(1,5)**2+F(1,5)==F(31,25)
assert F(21,20)**8>F(31,25)
assert F(11,10)**2*F(9,8)<F(6,5)**2 and F(6,5)**2*F(26,25)**3<F(13,10)**2
assert F(339,625)-F(65,1728)==F(545167,1080000)>F(1,2)
rank=0
for d,s,R,m in product(range(1,11),range(1,21),(1,3,8,15),(1,20,200)):
 C=min(R,(R-1)//2+2);t=max(s,m*C);base=max(6*d+4+2*s,R+2*t)
 assert base-2*s>=6*d+4 and base-2*t>=R;rank+=1
out={'status':'PASS','primary_members':members,'predecessor_members':prev,'source_blobs':len(pins['files']),'primary':json.loads((P/'primary-receipt.json').read_bytes()),'physical_u2_fourier_equals':sum_checks,'alternate_exact_top_energy':top,'alternate_tail_controls':fourier,'actual_arbitrary_slot_CS_controls':allslot,'rank_budget_controls':rank,'primary_margin':'545167/1080000','scope':'analytic finite field adaptive half count with explicit extra affine tests and huge existing inverse loss, no polylog/global/Lean'}
if '--compare'in sys.argv:assert out==json.loads((P/'independent-receipt.json').read_bytes())
print(json.dumps(out,indent=2))
