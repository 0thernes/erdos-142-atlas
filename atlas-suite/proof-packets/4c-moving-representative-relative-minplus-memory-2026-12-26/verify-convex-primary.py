from fractions import Fraction as F
from itertools import product
import json
# two-component nonlinear relative memory, signed B with corrected matrix nonnegative
k=[F(1),F(2)];a=[F(1,3),F(1,4)]
B=[[-F(1,3),-F(1,4)],[-F(2,3),F(1,10)]]
C=[[B[i][j]+k[i]*a[j] for j in range(2)] for i in range(2)]
assert min(v for row in C for v in row)>=0 and min(v for row in B for v in row)<0
def fun(r): return [k[0]*(F(1,6)-r)+max(F(0),r-F(1,4)), k[1]*(F(1,6)-r)+2*max(F(0),F(1,5)-r)]
# negative actual low-low-high relative controls
n=0
for x,z in product([F(i,120) for i in range(1,60)],repeat=2):
 y=(1+x+z)/2
 if y>=F(3,4):continue
 assert all(b+c>=2*d for b,c,d in zip(fun(x),fun(z),fun(y-F(1,2))))
 n+=1
# positive-target lower supporting line and signed matrix controls
cnt=0
for hs in product(range(0,9),repeat=2):
 h=[F(v,24) for v in hs];p=sum(x*y for x,y in zip(a,h))
 for r1,r2 in product([F(i,60) for i in range(1,30)],repeat=2):
  r3=F(1,2)-p-r1-r2
  if not 0<r3<F(1,2):continue
  vals=[sum(B[i][j]*h[j] for j in range(2))+sum(fun(r)[i] for r in [r1,r2,r3]) for i in range(2)]
  assert min(vals)>=0;cnt+=1
# negative mutation removing corrected-cone condition: affine support and p=alpha*h
h=F(1,4); alpha=F(1,3); badB=-alpha-F(1,10)
rs=F(1,2)-alpha*h
assert badB*h+F(1,2)-rs<0
print(json.dumps({'negative_relative_jensen_controls':n,'positive_signed_matrix_controls':cnt,'negative_matrix_mutation':True,'scope':'relative convex Borel memory, corrected cone matrix'},sort_keys=True))
