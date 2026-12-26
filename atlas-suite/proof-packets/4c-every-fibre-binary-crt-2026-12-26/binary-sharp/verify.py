from itertools import product
from random import Random
import json
rng=Random(20261226)
def insert(basis,x,mask=0):
    while x:
      p=x.bit_length()-1
      if p not in basis:basis[p]=(x,mask);return None
      v,m=basis[p];x^=v;mask^=m
    return mask
def construct(d,e,k):
    m=len(d);b={}
    for i,x in enumerate(d):insert(b,x,1<<i)
    E=[]
    for i,x in enumerate(e):
      old=len(b);insert(b,x,1<<(m+i))
      if len(b)>old:E.append(i)
    rank=len(b)
    if m<=2*rank:return 0
    reserve=[i for i in range(m) if i not in E]
    p={};D=0
    for i in reserve:
      r=insert(p,(d[i]<<k)|e[i],1<<i)
      if r is not None:D=r;break
    assert D
    for arr in (d,e):
      v=0
      for i in range(m):
        if D>>i&1:v^=arr[i]
      assert v==0
    targets=[0]
    for v,mask in b.values():targets += [x^v for x in targets]
    n=0
    for target in targets:
      x=target;coeff=0
      while x:
        v,mask=b[x.bit_length()-1];x^=v;coeff^=mask
      ranks=[[],[],[]]
      for i in range(m):
        a=(coeff>>i)&1;c=(coeff>>(m+i))&1
        if D>>i&1:
          assert not c
          r=(2,1,0) if not a else (1,2,3) # ranks X,Y,Z or Y,X,W
        else:
          s=(2 if a else 1) if not c else (3 if a else 0)
          r=(s,s,s)
        for seq,j in zip(ranks,r):seq.append(j)
      vals=[sum(x*16**i for i,x in enumerate(S)) for S in ranks]
      assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
      for S in ranks:
        z=0
        for i,s in enumerate(S):z^=(e[i],0,d[i],d[i]^e[i])[s]
        assert z==target
      n+=1
    return n
cases=0;targets=0;sharp=0
for k in range(1,9):
  for _ in range(40):
    m=2*k+1
    d=[rng.randrange(1<<k) for _ in range(m)]
    e=[rng.randrange(1<<k) for _ in range(m)]
    targets+=construct(d,e,k);cases+=1
for k in range(1,4):
  d=[1<<i for i in range(k)]+[0]*k;e=[1<<i for i in range(k)]*2
  m=2*k
  # Ordered block APs: four constants plus two proper local triples with both endpoint orders.
  triples=[(i,i,i) for i in range(4)]+[(0,1,2),(2,1,0),(1,2,3),(3,2,1)]
  for seq in product(triples,repeat=m):
    if all(a==b==c for a,b,c in seq):continue
    vals=[0,0,0]
    for i,T in enumerate(seq):
      f=(e[i],0,d[i],d[i]^e[i])
      for j,r in enumerate(T):vals[j]^=f[r]
    assert len(set(vals))!=1
    sharp+=1
print(json.dumps({'random_systems':cases,'all_target_APs':targets,'sharp_coordinatewise_APs_rejected':sharp,'status':'PASS'},indent=2))
