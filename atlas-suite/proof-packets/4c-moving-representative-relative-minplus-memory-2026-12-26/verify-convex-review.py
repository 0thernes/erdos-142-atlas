from fractions import Fraction as Q
from itertools import product
from random import Random
from pathlib import Path
import json,hashlib
# Alternate convex quadratics plus supporting line; signed memory B
# with two components and nonnegative corrected cone.
alpha=(Q(1,4),Q(1,5));k=(Q(2),Q(3));C=((Q(0),Q(1,6)),(Q(1,8),Q(0)))
B=tuple(tuple(C[i][j]-k[i]*alpha[j]for j in range(2))for i in range(2))
assert min(v for x in B for v in x)<0 and all(v>=0 for x in C for v in x)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
fun=lambda r:(k[0]*(Q(1,6)-r)+(r-Q(1,7))**2,k[1]*(Q(1,6)-r)+2*(r-Q(2,7))**2)
rng=Random(7962);n=0;neg=0
# Actual individual states may have signed h; only sum h lies in cone.
for i in range(10000):
 h1=tuple(Q(rng.randrange(-10,11),25)for j in range(2));h2=tuple(Q(rng.randrange(-10,11),25)for j in range(2));H=tuple(Q(rng.randrange(5),40)for j in range(2))
 h3=tuple(H[j]-h1[j]-h2[j]for j in range(2));hs=[h1,h2,h3]
 x1,x2=[Q(rng.randrange(-8,9),20)for j in range(2)];xs=[x1,x2,-x1-x2]
 # lower endpoint arbitrary excess beyond affine; nonlinear state policy allowed.
 ps=[Q(1,10)*x+dot(alpha,h)+abs(x)/100 for x,h in zip(xs,hs)]
 s=sum(ps);assert s>=dot(alpha,H)>=0
 r1,r2=[Q(rng.randrange(1,24),60)for _ in range(2)];r3=Q(1,2)-s-r1-r2
 if not 0<r3<Q(1,2):continue
 rs=[r1,r2,r3];ws=[p+r for p,r in zip(ps,rs)]
 assert sum(ws)==Q(1,2)
 child=[sum(dot(B[j],h)+fun(r)[j]for h,r in zip(hs,rs))for j in range(2)]
 assert all(child[j]>=dot(C[j],H)>=0 for j in range(2))
 n+=1
for r,s in product([Q(i,72)for i in range(1,36)],repeat=2):
 y=(1+r+s)/2
 if y>=Q(3,4):continue
 for j in range(2):assert fun(r)[j]+fun(s)[j]-2*fun(y-Q(1,2))[j]>=0
 neg+=1
# Corrected cone sign genuinely needed for this induction in the affine supporting-line model.
h=Q(1,4);a=Q(1,3);b=-a-Q(1,20)
assert b*h+(Q(1,2)-(Q(1,2)-a*h))<0
print(json.dumps({'status':'PASS','mixed_signed_individual_state_controls':n,'exact_convex_quadratic_Jensen_controls':neg,'corrected_matrix_negative_control':True,'scope':'Actual relative heads, nonnegative corrected matrix sufficient; no necessity, numerical gain or Lean.'},indent=2))