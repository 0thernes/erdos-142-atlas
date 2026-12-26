from pathlib import Path
from fractions import Fraction as F
from itertools import product,permutations
import hashlib,json,subprocess,random
P=Path(__file__).resolve().parent
pins={'M03Effective/F5Vec.lean':'e689a9404cf28cf3914b967f258de641ed6991fef888064f8eebcbc612140d3d','M03Effective/DarbouxSymplecticTwirl.lean':'6eef4db68878e61372542c2eab6522b1eb5f7b04988d32fc8c8c55309b1f5c18','M03Effective/BSGAndRuzsaFreiman.lean':'103747d01d265b816c1a7c61656f745fe39e84b9ac3d36e562cba7252adaf28f'}
def need(c,msg):
 if not c:raise ValueError(msg)

# Gaussian integer complex operations, never floating.
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cj(a):return(a[0],-a[1])
def sq(a):return a[0]*a[0]+a[1]*a[1]
def prodz(*args):
 r=(1,0)
 for a in args:r=mul(r,a)
 return r
def zsum(xs):
 r=(0,0)
 for x in xs:r=add(r,x)
 return r
rng=random.Random(159142)
cs=0
# Direct raw inequalities in scalar F5 for every permutation, signed/complex/repeated test functions.
for case in range(12):
 W={x for x in range(5)if rng.randrange(3)!=0}
 if not W:W={0}
 g=[rng.choice([(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)])for x in range(5)]
 abc=[[rng.choice([(0,0),(1,0),(-1,0),(0,1),(0,-1)]) if x in W else (0,0) for x in range(5)]for j in range(3)]
 if case%3==0:abc[1]=abc[0];abc[2]=abc[0]
 a,b,c=abc;A=sum(map(sq,a));B=sum(map(sq,b))
 for slots in permutations(range(4)):
  jg,ja,jb,jc=slots
  # y=(u-x)/(ja-jg), form k = (1-r)x+r u
  rb=(jb-jg)*pow((ja-jg)%5,-1,5)%5;rc=(jc-jg)*pow((ja-jg)%5,-1,5)%5
  bx,bu=(1-rb)%5,rb;cx,cu=(1-rc)%5,rc
  gamma=cu*pow(bu,-1,5)%5;delta=(cx-gamma*bx)%5
  need(all(v for v in (bx,bu,cx,cu,gamma,delta)),'independent forms')
  S=zsum(prodz(g[x],a[u],b[(bx*x+bu*u)%5],c[(cx*x+cu*u)%5])for x,u in product(range(5),repeat=2))
  def Gh(h,x):return mul(g[x],cj(g[(x+h)%5]))
  def Bh(h,w):return mul(b[w],cj(b[(w+bx*h)%5]))
  def Ch(h,z):return mul(c[z],cj(c[(z+cx*h)%5]))
  I=zsum(prodz(Bh(h,w),Gh(h,x),Ch(h,(gamma*w+delta*x)%5))for h,w,x in product(range(5),repeat=3))
  I0=sum(sq(zsum(prodz(g[x],b[(bx*x+bu*u)%5],c[(cx*x+cu*u)%5])for x in range(5)))for u in range(5))
  need(I==(I0,0),'first expansion')
  J=zsum(prodz(Ch(h,z),cj(Ch(h,(z+delta*k)%5)),Gh(h,x),cj(Gh(h,(x+k)%5)))for h,k,z,x in product(range(5),repeat=4))
  J0=sum(sq(zsum(prodz(Gh(h,x),Ch(h,(gamma*w+delta*x)%5))for x in range(5)))for h,w in product(range(5),repeat=2))
  need(J==(J0,0),'second expansion')
  C=sum(sq(Ch(h,z))*sq(Ch(h,(z+delta*k)%5))for h,k,z in product(range(5),repeat=3))
  K=sum(sq(zsum(mul(Gh(h,x),cj(Gh(h,(x+k)%5)))for x in range(5)))for h,k in product(range(5),repeat=2))
  need(sq(S)<=A*I0 and I0**2<=B**2*J0 and J0**2<=5*C*K,'three exact CS')
  need(sq(S)**4<=5*A**4*B**4*C*K,'support-sensitive GVN')
  CW=sum(int(all(y in W for y in [z,(z+h)%5,(z+k)%5,(z+h+k)%5]))for z,h,k in product(range(5),repeat=3))
  need(C<=CW and A<=len(W)and B<=len(W),'support factor')
  cs+=1
# Sharp coefficient sanity W=V, same constant slot.
need(25**8==5*5**4*5**4*125*625,'constant equality')
# Exact scalar bounds and inverse rational arguments.
need(F(26,25)**4+F(26,25)/625<=F(27,25)**4,'U2 bound')
need(F(26,25)**2*F(27,25)<=F(11,10)**2,'support coefficient')
need(4*F(11,10)/10<=F(12,25),'direct half')
need(4*F(11,10)/30<=F(4,25),'profile one-sixth')
density_controls=0
for a in (F(0),F(1,10),F(1,4),F(1,2),F(1)):
 alpha=a*a
 need(alpha+alpha**2+a**5+alpha**3<=4*alpha,'density mass factors');density_controls+=1
count=0
for d0 in range(11):
 for alpha in (F(1,5),F(2,3),F(1),F(9,10)):
  nu=F(1,5**d0);inv=F(10**8,1)/(alpha**24*nu**12);M=(inv.numerator+inv.denominator-1)//inv.denominator
  need(F(M-1)<inv<=M,'ceiling')
  need(inv<F(25**8,1)/(alpha**32*nu**24),'old vs new')
  count+=1
codim=0
for R0 in range(1,101):
 cr=min(R0,(R0-1)//2+2)
 for k in range(R0):
  c=min(k+1,k//2+2)
  need(c<=cr,'rank budget')
  if k>=1:need(k-max(0,(k-1)//2)+1==k//2+2,'Witt budget')
  need(R0+2*cr-2*c>=R0,'base rank retention')
  codim+=1
escape=0
for r in range(1,101):
 m=2*r+6;R=6*r+24;C=min(R,(R-1)//2+2);need(m+4<=C,'graph escape');escape+=1
 for k in range(1,11):
  m=2*r+k+3;R=2*m*k+2*r+8*k+6;C=min(R,(R-1)//2+2);need(m*k+4*k<=C,'tensor escape');escape+=1
# Exact rank-drop controls for random symmetric matrices and coordinate slices.
def rank(a):
 a=[list(r)for r in a];m=len(a);n=len(a[0])if a else 0;k=0
 for j in range(n):
  i=next((i for i in range(k,m)if a[i][j]%5),None)
  if i is None:continue
  a[i],a[k]=a[k],a[i];a[k]=[x*pow(a[k][j]%5,-1,5)%5 for x in a[k]]
  for i in range(k+1,m):
   c=a[i][j]%5
   a[i]=[(x-c*y)%5 for x,y in zip(a[i],a[k])]
  k+=1
 return k
ranktests=0
for n in range(1,8):
 for z in range(30):
  X=[[rng.randrange(5)for j in range(n)]for i in range(n)]
  X=[[(X[i][j]+X[j][i])%5 for j in range(n)]for i in range(n)]
  for c in range(n+1):
   A=[row[:n-c]for row in X[:n-c]]
   need(rank(X)-2*c<=rank(A),'rank drop')
   ranktests+=1
need(all((x*x+2*y*y)%5!=0 for x,y in product(range(5),repeat=2)if x or y),'anisotropic plane')
# One-sided masses: exact positive gap cap, centering, no two-sided hypothesis.
mass=0
for weights in product(range(1,4),repeat=5):
 mu=sum(weights);eps=F(1,7)
 for z in range(5):
  ds=[eps*w for w in weights];ds[z]-=eps*mu
  need(sum(ds)==0 and all(x<=eps*w for x,w in zip(ds,weights)),'one-sided')
  need(sum(abs(x)for x in ds)<=2*eps*mu,'L1')
  mass+=1
print(json.dumps({'source_pins_recorded_not_rechecked':pins,'source_commit':'1a96242e3076355162e8c8a36a5cefbeb871a871','complex_permuted_CS_controls':cs,'constant_equality':True,'density_mass_controls':density_controls,'inverse_ceiling_controls':count,'mixed_rank_budget_controls':codim,'rank_drop_controls':ranktests,'hidden_graph_escape_controls':escape,'one_sided_mass_controls':mass,'scope':'support-sensitive residual; strengthened rank-adaptive spread tiny epsilon, no polylog or global claim'},sort_keys=True))
