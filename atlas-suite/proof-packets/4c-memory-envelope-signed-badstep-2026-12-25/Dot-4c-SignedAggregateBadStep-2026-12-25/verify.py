from fractions import Fraction as F
from random import Random
from collections import Counter
from pathlib import Path
import json
rng=Random(142);checks=Counter()
for _ in range(400):
 p=(F(rng.randrange(-3,8),8),F(rng.randrange(1,8),4))
 q=(F(rng.randrange(-8,3),8),F(rng.randrange(-8,-1),4))
 Dp=sum(p);Dq=sum(q)
 if not(Dp>0>Dq):continue
 r=F(rng.randrange(1,8),8);R=(Dp-Dq)/2
 j=2*max(1,(-(-(4*R/r).numerator//(4*R/r).denominator)+1)//2)
 # choose any even j meeting condition; round exact
 while j<4*R/r:j+=2
 j+=2*rng.randrange(0,8);m=j//2
 n=int(m*(-Dq)/(Dp-Dq)+F(1,2));assert 0<=n<=m
 w=n*Dp+(m-n)*Dq;assert abs(w)<=R
 centers=[p,p[::-1]]*n+[q,q[::-1]]*(m-n)
 shifted=[(x-w/j,y-w/j) for x,y in centers]
 assert sum(x for x,y in shifted)==sum(y for x,y in shifted)==0
 assert all(max(abs(x-a),abs(y-b))<=r/4 for (x,y),(a,b) in zip(shifted,centers))
 eta=r/F(rng.randrange(1,12))
 first=[]
 for x,y in shifted[:-1]:
  dx=F(rng.randrange(-8,9),8)*r/(8*j);dy=F(rng.randrange(-8,9),8)*r/(8*j)
  first.append((x+dx,y+dy))
 target=(-sum(x for x,y in first),-sum(y for x,y in first))
 assert max(abs(target[t]-shifted[-1][t]) for t in [0,1])<r/8
 assert all(abs(target[t]-centers[-1][t])+eta/4<=r for t in [0,1])
 # choose endpoints of last square, exact aggregate increments
 last=(target[0]+eta/4,target[1]-eta/4)
 A=sum(x for x,y in first)+last[0];B=sum(y for x,y in first)+last[1]
 assert max(abs(A),abs(B))<=eta/4
 width=max(F(0),A,B)-min(F(0),A,B)
 assert 1-width/eta>=F(1,2)
 checks['balancing_and_containment']+=1;checks['offset_length']+=1
for N in range(4,300):
 n=sum(N-2*r for r in range(1,(N-1)//2+1));assert n==(N-1)**2//4 and 8*n>=N*N
 checks['AP_count']+=1
out={'status':'PASS','checks':dict(checks),'scope':'analytic integrated probability theorem; exact rational geometry controls only'}
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
