from fractions import Fraction as F
from itertools import product
import random,json
def need(c,msg):
 if not c:raise ValueError(msg)
need(F(211,199)<F(11,10) and F(131,134)>F(9,10),'two sided')
need(F(3,400)/F(201,200)==F(1,134),'correlation fraction')
need(F(201,2000)**2/10<F(1,134),'strict residual')
need(F(79,80)**4-F(1,10)>F(201,200)**4/2,'actual AP halfcount')
need(5**32>20000*64**3 and 5*64**3>66**3,'dimension induction')
need(1600*4<5**32,'AP probability')
# Integer dimension check for parameter samples; no logs needed.
nchecks=0
for r in (1,2,5,10,100,1000):
 for a in (F(1,10),F(1,25),F(1,99),F(1,1000),F(1,10**6)):
  b=0
  while 5**b*a**8<1:b+=1
  need(5**b*a**8>=1 and (b==0 or 5**(b-1)*a**8<1),'ceil b')
  n=max(64,2*(12*r+b))
  need(n%2==0 and r*24<=n,'dimension')
  need(F(5**(n-12*r))*a*a>=5**(n//2),'Hoeffding exponent')
  need(5**n*a**8>=5**(n//2),'variance exponent')
  need(5**(n//2)>20000*n**3,'union comparison')
  need(F(8**0+2*r+2*r*n*n+2)<n**3,'log polynomial bound')
  nchecks+=1
relative=0
for d,r in product((1,2,5,10),(1,4,25)):
 for a in (F(1,10),F(1,99),F(1,10**5)):
  b=0
  while 5**b*a**8<1:b+=1
  H=3*d+2;n=max(64,2*H*d+2,2*(8*d+12*r+b));nu=F(5)**(-d)
  need(n%2==0 and F(5**(n-8*d-12*r))*a*a>=5**(n//2),'relative union bound')
  need(5**n*a**8*nu**6>=5**(n//2),'relative variance bound')
  relative+=1
# Exact polynomial support controls: random affine/quadratic equation cells, all nonempty sizes satisfy lemma.
rng=random.Random(5903);cells=0;empty=0
for n in (1,2,3,4):
 V=list(product(range(5),repeat=n))
 for s,k in product(range(3),repeat=2):
  for rep in range(20):
   affine=[[rng.randrange(5)for _ in range(n+1)]for j in range(s+k)]
   quad=[[rng.randrange(5)for _ in range(n*(n+1)//2)]for j in range(k)]
   def ok(x):
    for j,row in enumerate(affine):
     v=row[0]+sum(u*t for u,t in zip(row[1:],x))
     if j>=s:
      v+=sum(u*x[i]*x[l]for u,(i,l) in zip(quad[j-s],[(i,l)for i in range(n)for l in range(i,n)]))
     if v%5:return False
    return True
   C=sum(ok(x)for x in V)
   if C:need(F(C,len(V))>=F(5)**(-4*s-8*k),'support fraction');cells+=1
   else:empty+=1
# Exact phase average uses coefficients of 1 and zeta^other: mean sum roots relation.
h=[F(1)]+[-F(1,4)]*4
need(sum(h)==0 and (h[0]-h[1])/5==F(1,4),'phase')
# Ordered AP overlap direct small field controls.
overlap=0
for n in (1,2):
 V=list(product(range(5),repeat=n));N=len(V)
 APS=[frozenset(tuple((u+j*v)%5 for u,v in zip(x,y))for j in range(4))for x,y in product(V,repeat=2)]
 need(all(len(S)in (1,4)for S in APS),'distinct nonzero difference')
 for S in APS:
  need(sum(bool(S&T)for T in APS)<=16*N,'overlap')
  overlap+=1
print(json.dumps({'dimension_controls':nchecks,'relative_dimension_controls':relative,'nonempty_cell_support_controls':cells,'empty_cells_ignored':empty,'ordered_AP_overlap_controls':overlap,'phase_exact':True,'strict_half_count':True,'scope':'probabilistic all-rank constant spread defeats tiny direct residual; actual half count simultaneously holds, adaptive refinement not excluded'},sort_keys=True))
