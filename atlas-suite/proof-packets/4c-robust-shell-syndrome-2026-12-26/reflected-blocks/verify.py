from pathlib import Path
from math import isqrt
import random,json
P=Path(__file__).parent;rng=random.Random(20261226)
def four(t):
 R=isqrt(t);s={}
 for a in range(R+1):
  for b in range(a,R+1):
   v=a*a+b*b
   if v>t:break
   s[v]=(a,b)
 for v,ab in s.items():
  if t-v in s:return ab+s[t-v]
 raise AssertionError(t)
def val(w,B):return sum(x*B**i for i,x in enumerate(w))
def Q(w):return sum(x*x for x in w)
def valid(w,B):
 prev=0
 for x in w:
  lo=B//4 if prev%2 else 0
  assert lo<=x<lo+3*B//4;prev=x
 return prev%2==0
tests=[]
for M in (4096,4097,8192,8193):
 B=4*M;m=8;H=M//(4*m)
 for j in range(20):
  g=[rng.randint(1,H)for _ in range(m-4)];g+=list(four((-sum(x*x for x in g))%M))
  y=[2*rng.randint((3*M-2*H)//2,(3*M-H)//2)for _ in range(m)]
  # Keep y+2H below3M; this test interval too near edge if g max:
  y=[min(v,2*((3*M-1-2*H)//2))for v in y]
  perm=list(range(m));rng.shuffle(perm);gg=[g[i]for i in perm];yy=[y[i]for i in perm]
  S=sum(x*x for x in g);D=2*S//M;a=2*rng.randint(M//8,M//4-1);b=a+B//2;d=2*rng.randint((M+1)//2,M)
  X=[a+D,b,b+1,d]+[v+2*x for v,x in zip(y,g)]+[v-2*x for v,x in zip(yy,gg)]
  Y=[b+D,a,b+1,d]+y+yy
  Z=[a+D,b+1,b,d]+[v-2*x for v,x in zip(y,g)]+[v+2*x for v,x in zip(yy,gg)]
  assert sum(X)==sum(Y)==sum(Z) and Q(X)==Q(Y)==Q(Z)
  assert all(valid(w,B)for w in (X,Y,Z)) and val(X,B)+val(Z,B)==2*val(Y,B)
  # Same-length common prefix and suffix; prefix even original, odd reflected, suffix even both.
  pe=2*((M+1)//2);po=pe+1;s=pe
  plus=[[pe]+w+[s]for w in(X,Y,Z)]
  minus=[[po]+[B-1-v for v in w]+[s]for w in(X,Y,Z)]
  for arr in (plus,minus):
   assert all(valid(w,B)for w in arr);assert Q(arr[0])==Q(arr[1])==Q(arr[2]);assert val(arr[0],B)+val(arr[2],B)==2*val(arr[1],B);assert len({val(w,B)for w in arr})==3
  # Arbitrary position-specific linear coefficients: vectors of endpoint differences negate.
  for i1 in (0,2):assert all(a-b==-(c-d)for a,b,c,d in zip(plus[i1],plus[1],minus[i1],minus[1]))
  tests.append(dict(B=B,plus_score=Q(plus[1]),minus_score=Q(minus[1]),length=len(plus[1])))
(P/'result.json').write_text(json.dumps(dict(status='PASS',tests=tests,scope='reflected paired block identity and carry/linear-checksum signs, not selected-fiber conclusion'),indent=2));print('PASS',len(tests))
