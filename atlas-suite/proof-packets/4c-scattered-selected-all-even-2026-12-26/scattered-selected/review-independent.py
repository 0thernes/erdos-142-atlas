from random import Random
from math import gcd
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json
rng=Random(20261226)
# Independent minimum-subset residue DP (not prefix deletion).
residue=0
for g in range(1,41):
 for _ in range(15):
    a=[rng.randrange(g) for i in range(rng.randrange(1,70))]
    target=sum(a)%g;D={0:()}
    for i,x in enumerate(a):
      nxt=D.copy()
      for v,w in D.items():
        q=(v+x)%g; new=w+(i,)
        if q not in nxt or len(new)<len(nxt[q]):nxt[q]=new
      D=nxt
    pick=D[target]
    assert len(pick)<=g-1 and sum(a[i]for i in pick)%g==target
    residue+=1
# Persistent unit group finite version: compute character-order divisibility directly
# for two possibly unequal parity laws, not gcd enumeration.
subgroups=0
for q in range(1,43):
 for _ in range(9):
    A=[{rng.randrange(q) for j in range(rng.randrange(1,q+1))}for k in (0,1)]
    U={t for t in range(q) if all(len({(x*t)%q for x in s})==1 for s in A)}
    assert 0 in U and len(U)==gcd(q,*(x-y for s in A for x in s for y in s))
    assert all((a-b)%q in U for a in U for b in U)
    subgroups+=1
# Exact weighted arithmetic inequality, including one genuinely sparse parity class.
minor=0
for a,b in product(range(1,31),repeat=2):
 if a+b<=30:continue
 x=F(a,30);y=F(b,30);alpha=(x+y)/2;eps=F(1,1000)
 weighted=(x*min(1,(1-x+eps)/x)+y*min(1,(1-y+eps)/y))/(x+y)
 assert weighted<=(1-alpha+eps)/alpha;minor+=1
# Separate finite scattered DP using set-based norm states and explicit predecessor table.
success=0;miss=0
for _ in range(40):
 B=16;n=24;m=rng.randrange(B);S=set(rng.sample(range(B),rng.randrange(B//2+1,B)))
 a=next(x for x in S if x+B//2 in S);b=a+B//2
 u=next(x for x in S if x+1 in S);v=u+1
 X,Y,Z,W=(b,u,a,v),(a,v,b,u),(b,v,a,u),(a,u,b,v)
 # Force two good blocks, and sample a genuine feasible Q from actual original pattern.
 original=[*Y,*X]+[rng.choice(sorted(S)) for _ in range(n-8)]
 p=[x%2 for x in original];Q=sum((x-m)**2 for x in original)
 # Nonlinear parity score range2, use a collision among 4 orientations.
 G=lambda w:sum((i+2)*w[i]*w[(i+3)%n] for i in range(n))%2
 seen={}
 for masks in range(4):
    w=p[:]
    for i in range(2):
      if masks>>i&1:w[4*i+1],w[4*i+3]=w[4*i+3],w[4*i+1]
    key=G(w)
    if key in seen:q=seen[key];p=w;break
    seen[key]=w
 rows=[[],[],[]];A=0;J=[]
 for j in range(n//4):
    if p[4*j:4*j+4]==q[4*j:4*j+4]:
      for row in rows:row.extend([None]*4)
      continue
    J.extend(range(4*j,4*j+4))
    C=(X,Y,Z) if [d%2 for d in Y]==p[4*j:4*j+4] else (Y,X,W)
    A+=sum((d-m)**2 for d in C[0])
    for row,w in zip(rows,C):row.extend(w)
 tail=[i for i in range(n) if i not in J];Qp=Q-A
 states={0:()}
 for i in tail:
    states={v+(x-m)**2:w+(x,) for v,w in states.items() for x in S if x%2==p[i] and v+(x-m)**2<=Qp}
 if Qp not in states:miss+=1;continue
 for i,x in zip(tail,states[Qp]):
    for row in rows:row[i]=x
 vals=[sum(x*B**i for i,x in enumerate(row)) for row in rows]
 assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
 assert all(set(row)<=S and sum((x-m)**2 for x in row)==Q and G([x%2 for x in row])==G(p)for row in rows)
 success+=1
print(json.dumps(dict(minimal_exception_subsets=residue,persistent_finite_unit_groups=subgroups,weighted_minor_bounds=minor,
                      scattered_DP_actual_APs=success,finite_DP_misses=miss,status='PASS finite controls only')))
