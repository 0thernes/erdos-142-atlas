from fractions import Fraction as F
from pathlib import Path
from itertools import product
import json
R=json.loads(Path('circle-witnesses.json').read_text())
expected=set()
for W1,W2,L in [(F(7,20),F(7,20),F(1,2)),(F(3,8),F(3,8),F(9,20)),(F(2,5),F(2,5),F(17,40))]:
 for gap in (F(1,20),F(1,10),F(1,5)):
  a=W1+gap
  if a+W2>1:continue
  for s1,s2,b in product((F(0),F(1,4),F(1,2)),(F(-2),F(-1),F(-1,2),F(0),F(1,2),F(1),F(2)),(F(k,8) for k in range(8))):
   expected.add(((F(0),W1,s1,F(0),L),(a,a+W2,s2,b,L)))
seen=set();min_length=F(1);count=0
for rec in R:
 S=tuple(tuple(F(v) for v in B) for B in rec['bands'])
 assert S in expected and S not in seen;seen.add(S)
 m=rec['m'];gamma=F(rec['gamma'])
 lengths=[]
 for a,b,s,t,L in S:
  d=F(m)-s
  if not d:
   length=b-a if 0<(gamma-t)%1<L else F(0)
  else:
   # Event intervals computed from actual range, not fixed k scan.
   p,q=sorted((d*a+gamma-t,d*b+gamma-t))
   lo=p.numerator//p.denominator-1;hi=q.numerator//q.denominator+2
   inside=F(0)
   for k in range(lo,hi):
    overlap=max(F(0),min(q,F(k)+L)-max(p,F(k)))
    inside+=overlap
   length=inside/abs(d)
  lengths.append(length)
 total=sum(lengths)
 assert total==F(rec['length']) and total>F(1,2)
 min_length=min(min_length,total);count+=1
assert seen==expected and count==1512
Path('verified.json').write_text(json.dumps({'count':count,'minimum_witness_length':str(min_length)},indent=2)+'\n')
print('INDEPENDENT EXACT REPLAY PASS',count,min_length)
