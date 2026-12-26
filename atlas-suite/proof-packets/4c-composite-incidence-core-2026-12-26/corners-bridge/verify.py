from itertools import product
from random import Random
import json
rng=Random(20261226)
def block(B,S,A,U,a=None):
 a=next(x for x in S if x+B//2 in S) if a is None else a
 b=a+B//2
 u0=U^A^(a%2)
 u=next(x for x in S if x%2==u0 and x+1 in S);v=u+1
 X,Y,Z,W=(b,u,a,v),(a,v,b,u),(b,v,a,u),(a,u,b,v)
 V=(Z,Y,X,W)
 rank=lambda A,U:2*int(U==u%2)+int(A==a%2)
 r=(rank(A,U),rank(A^1,U),rank(A,U^1))
 words=tuple(V[j] for j in r)
 assert tuple((w[0]%2,w[1]%2) for w in words)==((A,U),(A^1,U),(A,U^1))
 assert r[0]+r[2]==2*r[1] and r[0]!=r[2]
 assert len({tuple(sorted(w)) for w in words})==1
 vals=[sum(x*B**i for i,x in enumerate(w)) for w in words]
 assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
 return words
cases=0;multi=0
for B in (6,10,18,34,66,130):
 for _ in range(80):
    S=set(rng.sample(range(B),rng.randrange(B//2+2,B+1)))
    for A,U in product((0,1),repeat=2):block(B,S,A,U);cases+=1
    h=rng.randrange(1,40)
    F=[[],[],[]]
    for j in range(h):
      D=rng.randrange(2) if j else 1
      if D:
        T=block(B,S,rng.randrange(2),rng.randrange(2))
      else:
        w=tuple(rng.choice(tuple(S)) for _ in range(4));T=(w,w,w)
      for w,z in zip(F,T):w.extend(z)
    vals=[sum(x*B**i for i,x in enumerate(w)) for w in F]
    assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
    assert len({tuple(sorted(w)) for w in F})==1
    multi+=1
print(json.dumps({'local_corner_actual_APs':cases,'signed_multiblock_corner_APs':multi,'status':'PASS'},indent=2))
