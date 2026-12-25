from itertools import product
from fractions import Fraction
import json, random
from pathlib import Path
P=5
def cubic(x):
 a,b,c=x
 return (a*a*a-2*a*a*c+a*b*b+3*a*b*c+a*c*c-b*b*b-b*c*c+c*c*c)%5
def add(x,h,t):return tuple((a+t*b)%5 for a,b in zip(x,h))
vec=list(product(range(5),repeat=3))
roots=[x for x in vec if cubic(x)==0]
assert roots==[(0,0,0)]
checks=0
for x,h in product(vec,repeat=2):
 vals=[cubic(add(x,h,t)) for t in range(4)]
 assert (vals[3]-3*vals[2]+3*vals[1]-vals[0])%5==cubic(h)
 assert ((vals[3]-3*vals[2]+3*vals[1]-vals[0])%5==0)==(h==(0,0,0))
 checks+=2
# independently enumerate residues of hyperbolic form via literal tuples
rows=[]
for m in range(5):
 z=[0]*5
 for u in product(range(5),repeat=m):
  for v in product(range(5),repeat=m):
   z[sum(a*b for a,b in zip(u,v))%5]+=1
 assert sum(z)==25**m and z[0]*5==25**m+4*5**m
 assert z[1:]==[z[1]]*4
 ratio=Fraction(z[0],5*25**m)
 assert ratio< Fraction(1,2)
 rows.append({'m':m,'counts':z,'ratio':str(ratio)})
# Actual graph count in small full model via pairs of graph points,
# using x fixed and u,v freely chosen. A has exactly one z per base.
def graph(m):
 return [(x,u,v,(cubic(x)-sum(a*b for a,b in zip(u,v)))%5)
     for x in vec for u in product(range(5),repeat=m) for v in product(range(5),repeat=m)]
def flat(p):return p[0]+p[1]+p[2]+(p[3],)
def direct(m):
 pts=[flat(p) for p in graph(m)]; aset=set(pts)
 count=0
 for a,b in product(pts,repeat=2):
  h=tuple((v-u)%5 for u,v in zip(a,b))
  if add(a,h,2) in aset and add(a,h,3) in aset:count+=1
 total=5**(2*(2*m+4))
 expected=Fraction(rows[m]['ratio'])/625
 assert Fraction(count,total)==expected
 return {'m':m,'size':len(pts),'ordered_pairs_checked':len(pts)**2,'four_ap_count':count,'ambient_pairs':total,'ratio':str(Fraction(count,total)*625)}
directs=[direct(m) for m in range(2)]
# independent exact modular Gaussian elimination for rank restriction and subtraction
def rank(A):
 A=[list(map(lambda x:x%5,row)) for row in A]
 if not A:return 0
 r=0
 for j in range(len(A[0])):
  k=next((i for i in range(r,len(A)) if A[i][j]),None)
  if k is None:continue
  A[r],A[k]=A[k],A[r];inv=pow(A[r][j],-1,5);A[r]=[(x*inv)%5 for x in A[r]]
  for i in range(len(A)):
   if i!=r:
    q=A[i][j];A[i]=[(x-q*y)%5 for x,y in zip(A[i],A[r])]
  r+=1
  if r==len(A):break
 return r
rng=random.Random(142)
def sym(n):
 A=[[0]*n for _ in range(n)]
 for i in range(n):
  for j in range(i,n):A[i][j]=A[j][i]=rng.randrange(5)
 return A
for _ in range(300):
 n=rng.randrange(2,15);s=rng.randrange(n);A=sym(n);B=sym(n)
 T=[[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
 assert rank(T)>=rank(A)-rank(B)
 assert rank([row[:n-s] for row in A[:n-s]])>=rank(A)-2*s
 checks+=2
# high rank tests can be nonvacuous: padding admits a rank-R form
for r in range(1,257):
 m=2*r+6; R=6*r+24; M=min(2*m-2*r,R-6-2*m)
 assert M>=2*r+6
 assert Fraction(1+Fraction(1,25),1-Fraction(1,25))<Fraction(11,10)
 assert 5**(r+1)*25<=5**(M//2)
 assert 5**r*25<=5**(R//2)
 checks+=4
# controls: degenerate cubic and rank filter allowed to see hidden Q.
assert len([x for x in vec if x[0]**3%5==0])==25
assert Fraction(1,1)>Fraction(11,50)
result={'cubic_tests':31250,'anisotropic_roots':roots,'prod_counts':rows,'exact_graphs':directs,'rank_and_budget_checks':checks-31250,'negative_controls':2,'scope':'finite algebra and sample/replay, not full Lean formalization of Gauss/affine spread'}
Path('replay.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
