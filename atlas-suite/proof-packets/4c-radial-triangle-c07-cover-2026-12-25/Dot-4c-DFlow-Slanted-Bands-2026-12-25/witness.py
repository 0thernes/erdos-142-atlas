from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json,random
def circle_max(bands):
 # Exact 1D piecewise-linear length at all breakpoints in gamma.
 best=F(0);wit=None
 for m in range(-4,5):
  events={F(0),F(1)}
  for a,b,s,t,L in bands:
   d=F(m)-s
   for w,k in product((a,b),(F(0),L)):
    events.add((t+k-d*w)%1)
  ee=sorted(events)
  events|={(a+b)/2 for a,b in zip(ee,ee[1:])}
  for gamma in events:
   total=F(0)
   for a,b,s,t,L in bands:
    d=F(m)-s
    if d==0:
     if 0<(gamma-t)%1<L:total+=b-a
    else:
     for k in range(-10,11):
      ll=(t+k-gamma)/d;hh=(t+k+L-gamma)/d
      lo,hi=min(ll,hh),max(ll,hh)
      total+=max(F(0),min(b,hi)-max(a,lo))
   if total>best:best=total;wit=(m,gamma,total)
   if best>F(1,2):return wit
 return wit
rng=random.Random(142);shapes=[]
for root1,root2,L in [(F(7,20),F(7,20),F(1,2)),(F(3,8),F(3,8),F(9,20)),(F(2,5),F(2,5),F(17,40))]:
 for gap in (F(1,20),F(1,10),F(1,5)):
  a2=root1+gap
  if a2+root2>1:continue
  for s1,s2,shift in product((F(0),F(1,4),F(1,2)),(F(-2),F(-1),F(-1,2),F(0),F(1,2),F(1),F(2)),(F(k,8) for k in range(8))):
   shapes.append(((F(0),root1,s1,F(0),L),(a2,a2+root2,s2,shift,L)))
rng.shuffle(shapes);
W=[]
for S in shapes:
 wit=circle_max(S)
 assert wit is not None and wit[2]>F(1,2)
 W.append({'bands':[[str(v) for v in b] for b in S],'m':wit[0],'gamma':str(wit[1]),'length':str(wit[2])})
Path('circle-witnesses.json').write_text(json.dumps(W,indent=2)+'\n')
print('EXACT CIRCLE REJECTION WITNESSES',len(W),'minimum',min(F(w['length']) for w in W))
