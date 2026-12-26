from random import Random
from math import isqrt
from fractions import Fraction as F
import json
rng=Random(20261226)
def four(r):
    sums={}
    for a in range(isqrt(r)+1):
      for b in range(a,isqrt(r-a*a)+1):sums[a*a+b*b]=(a,b)
    for s,p in sums.items():
      if r-s in sums:return p+sums[r-s]
    raise AssertionError
B=8192;n=96;count=0;swap_count=0
for L,U in ((0,B//2),(1,B//2+1),(B//2-1,B-1),(B//2-2,B-1),(9,B-17)):
    s=U-L+1;assert s>B//2
    a=L;b=a+B//2;u=L;v=L+1
    X,Y,Z,W=(b,u,a,v),(a,v,b,u),(b,v,a,u),(a,u,b,v)
    for m in (L,(L+U)//2,U):
      D=max(m-L,U-m);assert 4*D>=B
      for t in (1,2):
        p=[rng.randrange(2) for i in range(n)]
        p[:4]=[x%2 for x in Y];p[4:8]=[x%2 for x in X]
        q=p[:];q[1],q[3]=q[3],q[1];q[5],q[7]=q[7],q[5]
        rows=[list(x+y) for x,y in zip((X,Y,Z),(Y,X,W))]
        assert rows[0]!=rows[2]
        A=sum((x-m)**2 for x in rows[1]);Q=n*D*D*t//3;Q-=(Q-sum(x!=m%2 for x in p))%4
        Qp=Q-A;tail=p[8:];res=[i for i,x in enumerate(tail) if x==m%2][:4];assert len(res)==4
        free=[i for i in range(len(tail)) if i not in res]
        root=isqrt(Qp//len(free));amp=[0]*len(tail);assert root<=D
        for i in free:amp[i]=root-((root-(tail[i]^ (m%2)))%2)
        R=Qp-sum(a*a for a in amp);assert R>=0 and R%4==0
        for i,a in zip(res,four(R//4)):amp[i]=2*a;assert amp[i]<=D
        sign=1 if U-m>=m-L else -1; suffix=[m+sign*a for a in amp]
        rows=[r+suffix for r in rows];assert all(len(r)==n and min(r)>=L and max(r)<=U for r in rows)
        assert all(sum((x-m)**2 for x in r)==Q for r in rows)
        assert [[x%2 for x in r]for r in rows]==[q,p,p]
        V=[sum(x*B**i for i,x in enumerate(r))for r in rows]
        assert V[0]+V[2]==2*V[1] and V[0]!=V[2]
        count+=1;swap_count+=1
# Exhaust exact uniform mean/gap and parity imbalance across small superhalf intervals.
mchecks=0
for B0 in (4,8,12,16,20):
 for L in range(B0//2):
  for U in range(L+B0//2,B0):
   s=U-L+1;mid=F(L+U,2)
   for m in range(L,U+1):
    mean=F(sum((x-m)**2 for x in range(L,U+1)),s);D=max(m-L,U-m)
    assert mean==F(s*s-1,12)+(mid-m)**2
    assert D*D-mean>=F((s-1)*(s-2),6)
    mchecks+=1
print(json.dumps(dict(selected_extreme_center_APs=count,both_midpoint_orientations=swap_count,mean_gap_checks=mchecks,status='PASS')))
