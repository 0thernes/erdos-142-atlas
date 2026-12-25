from pathlib import Path
from itertools import product,combinations_with_replacement
from fractions import Fraction as F
import json
p=Path(__file__).parent;data=json.loads((p/'result.json').read_text())
checks=0;quarter=0
for row in data:
 q=row['q'];A={i:0 for i in row['L']};A.update({i:1 for i in row['H']})
 assert len(A)==row['selected'] and len(row['L'])+len(row['H'])==len(A)
 for i,j,k in product(A,repeat=3):
  if max(i+j+q,2*k)<min(i+j+q+2,2*k+2):
   assert (A[i],A[j],A[k])==(0,0,1);checks+=1
 if q%4==0:
  for t in range(q//4):
   inds=[t+k*q//4 for k in range(4)]
   assert sum(x in A for x in inds)<=3;quarter+=1
  assert len(A)*4<=3*q
# Exact relation transforms over rational tails with random integer parent windings.
relations=0
for X,Y,Z in product([F(i,12) for i in range(12)],repeat=3):
 if (X+Z-2*Y)%1:continue
 assert (X+Z+(F(1,2)-2*Y))%1==F(1,2)
 assert (-(F(1,2)-2*X)+2*Z+2*(F(1,2)-2*Y))%1==F(1,2)
 relations+=1
out={'status':'PASS','open_root_triples':checks,'quarter_orbits':quarter,'tail_relation_controls':relations,'scope':'analytic exact root sign-purity gate only'}
(p/'verify-result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
