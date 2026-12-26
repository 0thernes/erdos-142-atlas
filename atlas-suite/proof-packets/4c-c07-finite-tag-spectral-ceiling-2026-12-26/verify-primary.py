from fractions import Fraction as F
from itertools import product
import json
assert F(249,25)**2>97
assert (7+F(249,25))/32==F(53,100)
assert F(53,100)<F(580518528116805469013,10**21)
n=0
for K in [F(2)+F(i,40) for i in range(41)]:
 for y in [F(i,40) for i in range(41)]:
  assert y/2+min(1,K-2*y)<=(K+3)/4
  n+=1
 y=(K-1)/2;assert y/2+min(1,K-2*y)==(K+3)/4
graphs=0;checks=0
for q in (1,2,3):
 for L in product(range(q),repeat=q):
  for H in product(range(q),repeat=q):
   R={(L[t],H[t]) for t in range(q)}
   while True:
    R2=R|{(L[a],L[b]) for a,b in R}
    if R2==R:break
    R=R2
   direct=set()
   for t in range(q):
    a,b=L[t],H[t]
    for j in range(q*q+1):
     direct.add((a,b));a,b=L[a],L[b]
   assert R==direct
   assert all((L[a],L[b]) in R for a,b in R)
   graphs+=1;checks+=len(R)
p=[F(1,10),-F(1,20)];u=[-v for v in p]
assert p[1]<0 and u[1]>0
for i,j in [(0,1),(1,0)]:
 assert 2*p[i]+p[j]>=0 and 2*u[i]+u[j]<=0
K=F(5,2); y=F(0)
assert y/2+K-2*y>(K+3)/4
print(json.dumps({'exact_bracket_controls':n,'tag_graphs':graphs,'reachable_pairs':checks,'signed_offset_control':True,'uncapped_mutation_fails':True,'bound':'(7+sqrt(97))/32 < .53','scope':'finite deterministic constant-profile tags, nonnegative U-p and relation endpoint compatibility'},sort_keys=True))
