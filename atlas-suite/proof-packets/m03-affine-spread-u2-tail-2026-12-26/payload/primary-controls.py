from fractions import Fraction as F
from functools import cmp_to_key
from itertools import product
from collections import Counter
from pathlib import Path
import hashlib,json,random
def need(c,msg):
 if not c:raise ValueError(msg)
P=Path(__file__).resolve().parent
pins=json.loads((P/'source-pins.json').read_bytes())
prior_adaptive_manifest=pins['predecessor_receipts'][0]['manifest_sha256']
need(F(11,10)*F(26,24)==F(143,120)<=F(6,5),'slice density cap')
need(F(31,25)<=F(21,20)**8,'Fourier tail coefficient')
need(F(11,10)**2*F(9,8)<=F(6,5)**2,'all-f coefficient')
need(F(6,5)**2*F(26,25)**3<=F(13,10)**2,'relative prefactor')
need(F(4)*F(11,10)/44==F(1,10),'absolute error')
need(F(4)*F(13,10)/144/F(24,25)==F(65,1728),'relative error')
need(F(339,625)-F(65,1728)==F(545167,1080000)>F(1,2),'final margin')
# Exact Z[phi] ordered arithmetic for squared Fourier amplitudes.
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):return a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1]
def nonneg(a):
 x,y=2*a[0]+a[1],a[1]
 if x>=0 and y>=0:return True
 if x<0 and y<=0:return False
 if y>0:return 5*y*y>=x*x
 return x*x>=5*y*y
def cmp(a,b):
 d=sub(a,b)
 if d==(0,0):return 0
 return 1 if nonneg(d) else -1
def norm(hist):
 C=[sum(hist[i]*hist[(i+j)%5]for i in range(5))for j in range(3)]
 return C[0]-C[1],C[1]-C[2]
rng=random.Random(2013142);controls=0;projections=0
V=list(product(range(5),repeat=2));N=len(V);nz=[x for x in V if any(x)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))%5
for z in range(70):
 A={x for x in V if rng.randrange(4)<2}
 if not A:continue
 rho=F(len(A),N)
 vals=[]
 for v in nz:
  hist=[0]*5
  for x in A:hist[dot(v,x)]+=1
  vals.append((v,norm(hist)))
 vals.sort(key=cmp_to_key(lambda a,b:-cmp(a[1],b[1])))
 for s in (1,2,5,24,25,30):
  # Exact worst affine density for n=2: all line fibers if s=1; singleton if s>=2.
  if s==1:
   peak=max(F(sum(x in A and dot(v,x)==k for x in V),5)for v in nz for k in range(5))
  else:peak=F(1)
  eta=peak/rho-1
  top=vals[:s];zsum=(0,0)
  for v,a in top:zsum=add(zsum,a)
  need(nonneg(sub((eta*rho**2*N**2,0),zsum)),'top energy')
  # Explicit span projection partition and equality by orthogonality.
  classes={}
  for x in V:
   key=tuple(dot(v,x)for v,a in top);counts=classes.get(key,[0,0]);counts[0]+=int(x in A);counts[1]+=1;classes[key]=counts
  energy=sum((F(a*a,b*N)for a,b in classes.values()),F(0));need(energy<=(1+eta)*rho**2,'projection cap')
  projections+=1
  total=(len(A)**4,0)
  for v,a in vals:total=add(total,mul(a,a))
  bound=(1+eta*eta)*rho**4+eta*rho**3/s
  need(nonneg(sub((bound*N**4,0),total)),'U2 tail')
  controls+=1
# Explicit additional affine budget and rank-retention, exact ceiling comparisons.
budget=0
for d in range(1,11):
 nu=F(1,5**d)
 for alpha in (F(1,5),F(2,7),F(1)):
  z=F(25,24)/(alpha*nu);s=(z.numerator+z.denominator-1)//z.denominator
  need(F(s-1)<z<=s,'affine ceil')
  for R in (1,3,8):
   C=min(R,(R-1)//2+2)
   for m in (1,10,100):
    b=max(6*d+4+2*s,R+2*max(s,m*C))
    need(b-2*s>=max(6*d+4,R) and b-2*m*C>=R,'both rank budgets')
    budget+=1
print(json.dumps({'prior_adaptive_manifest':prior_adaptive_manifest,'exact_fourier_tail_controls':controls,'projection_energy_controls':projections,'relative_rank_budget_controls':budget,'exact_margin':'545167/1080000','scope':'affine-spread tail and improved alpha^-20 inverse argument, explicit added affine budget; no polylog/global claim'},sort_keys=True))
