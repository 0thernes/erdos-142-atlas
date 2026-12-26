from random import Random
from itertools import product
from math import isqrt
import json
rng=Random(20261226)
AP=[(x,y,z)for x,y,z in product(range(4),repeat=3) if x+z==2*y]
def four(r):
    pairs={}
    for a in range(isqrt(r)+1):
        for b in range(a,isqrt(r-a*a)+1):pairs[a*a+b*b]=(a,b)
    for x,v in pairs.items():
        if r-x in pairs:return v+pairs[r-x]
    raise AssertionError
def H(bits,coef):
    acc=0
    for a,b in zip(bits,coef):
        if a:acc^=b
    return acc
cases=checks=0
for B in (4098,8194):
 for L,U in ((0,B//2),(B//2-1,B-1),(7,B-11)):
  for m in (L,(L+U)//2,U):
    n=96;k=2;a=L;b=a+B//2;u=L;v=L+1
    X,Y,Z,W=(b,u,a,v),(a,v,b,u),(b,v,a,u),(a,u,b,v)
    R=(Z,Y,X,W);P=[[x%2 for x in row] for row in R]
    assert len(set(map(tuple,P)))==4 and all(w[0]!=w[2] and w[1]!=w[3] and sum(w)==2 for w in P)
    # Five separated good blocks with arbitrary target pattern, not chosen score afterwards.
    J=(0,2,4,7,10);p=[rng.randrange(2)for _ in range(n)]
    for j in J:p[4*j:4*j+4]=rng.choice(P)
    co=[rng.randrange(1<<k) for i in range(n)]
    target=0;scores=[]
    for j in J:
        cols=co[4*j:4*j+4];target^=H(p[4*j:4*j+4],cols)
        scores.append([H(row,cols)for row in P])
    for C in product(AP,repeat=len(J)):
        if all(x==y==z for x,y,z in C):continue
        h=[0,0,0]
        for row,(x,y,z) in zip(scores,C):h[0]^=row[x];h[1]^=row[y];h[2]^=row[z]
        checks+=1
        if h==[target]*3:break
    else:raise AssertionError
    rows=[[None]*n for _ in range(3)];A=0;frozen=set()
    for j,(x,y,z) in zip(J,C):
        Zs=[R[e]for e in (x,y,z)]
        A+=sum((w-m)**2 for w in Zs[1])
        for i in range(4):
            frozen.add(4*j+i)
            for row,w in zip(rows,Zs):row[4*j+i]=w[i]
    D=max(m-L,U-m);Q=n*D*D//2;Q-=(Q-sum(x!=m%2 for x in p))%4
    tail=[i for i in range(n) if i not in frozen];res=[i for i in tail if p[i]==m%2][:4];assert len(res)==4
    free=[i for i in tail if i not in res];Qp=Q-A;root=isqrt(Qp//len(free))
    amp={i:root-((root-(p[i]^ (m%2)))%2) for i in free}
    rem=Qp-sum(x*x for x in amp.values());assert rem>=0 and rem%4==0
    amp.update({i:2*x for i,x in zip(res,four(rem//4))})
    sign=1 if U-m>=m-L else -1;assert all(0<=x<=D for x in amp.values())
    for i,x in amp.items():
        for row in rows:row[i]=m+sign*x
    assert all(min(w)>=L and max(w)<=U and sum((x-m)**2 for x in w)==Q and H([x%2 for x in w],co)==H(p,co)for w in rows)
    values=[sum(x*B**i for i,x in enumerate(w))for w in rows]
    assert values[0]+values[2]==2*values[1] and values[0]!=values[2]
    cases+=1
print(json.dumps(dict(actual_prescribed_hash_selected_APs=cases,rank_tuple_AP_checks=checks,
                      separated_reserve_blocks=5,status='PASS')))
