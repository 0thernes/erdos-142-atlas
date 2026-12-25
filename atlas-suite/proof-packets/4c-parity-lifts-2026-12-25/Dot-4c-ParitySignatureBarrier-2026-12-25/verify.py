from itertools import product
from json import dumps
from pathlib import Path
P=Path(__file__).parent
# Every prescribed digit parity triple consistent with carry parity.
T={}
for a,b,c,ci,co in product(range(2),range(2),range(2),(0,1),(0,1)):
 d=5*co-ci
 if (a+c-d)%2: continue
 w=next((x,y,z) for x,y,z in product(range(5),repeat=3) if (x%2,y%2,z%2)==(a,b,c) and x+z-2*y==d)
 T[a,b,c,ci,co]=w
assert len(T)==16
# Lift from B=5 by x += B-5 iff outgoing carry 1.
def witness(B,s,t,u):
 ci=0; X=[];Y=[];Z=[];C=[0]
 for a,b,c in zip(s,u,t):
  co=(ci+a+c)%2
  x,y,z=T[a,b,c,ci,co];x+=(B-5)*co
  assert all(0<=v<B for v in (x,y,z)) and (x%2,y%2,z%2)==(a,b,c)
  assert x+z-2*y==B*co-ci
  X.append(x);Y.append(y);Z.append(z);C.append(co);ci=co
 def num(w):return sum(v*B**i for i,v in enumerate(w))
 x,y,z=map(num,(X,Y,Z));assert x+z-2*y==B**len(s)*ci
 assert s==t or x!=z
 return C,x,y,z
trials=integer=cyclic=0
for B in (5,7,9,15,101):
 for n in range(1,5):
  sig=list(product(range(2),repeat=n))
  for s,t,u in product(sig,repeat=3):
   if s==t:continue
   C,x,y,z=witness(B,s,t,u);trials+=1
   assert any(C[1:]);cyclic+=1
   if sum(s)%2==sum(t)%2:
    assert C[-1]==0 and x+z==2*y and len({x,y,z})==3;integer+=1
   else:assert C[-1]==1
print(dumps({'local_witnesses':len(T),'trials':trials,'integer_nonzero_carry':integer,'cyclic_nonzero_carry':cyclic,'table':[{'parities_and_state':k,'digits':v} for k,v in sorted(T.items())]},indent=2))
