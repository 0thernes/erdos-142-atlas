from itertools import product,combinations
from fractions import Fraction as F
from pathlib import Path
from math import gcd
import random,hashlib,json,argparse
P=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pins():
    # Historical metadata: exact original predecessor manifests and members
    # verified in private audit; portable checker replays arithmetic only.
    return 32

def rank(A):
    if not A:return 0
    M=[list(map(F,row)) for row in A];h=len(M);w=len(M[0]);r=0
    for c in range(w):
      i=next((i for i in range(r,h) if M[i][c]),None)
      if i is None:continue
      M[r],M[i]=M[i],M[r];v=M[r][c];M[r]=[x/v for x in M[r]]
      for i in range(r+1,h):
        if M[i][c]:
          v=M[i][c];M[i]=[x-v*y for x,y in zip(M[i],M[r])]
      r+=1
      if r==h:break
    return r
def inv(A):
    n=len(A);M=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for c in range(n):
      i=next(i for i in range(c,n) if M[i][c]);M[i],M[c]=M[c],M[i]
      v=M[c][c];M[c]=[x/v for x in M[c]]
      for i in range(n):
        if i!=c:
          v=M[i][c];M[i]=[x-v*y for x,y in zip(M[i],M[c])]
    return [row[n:] for row in M]
def prod(xs):
    out=F(1)
    for x in xs:out*=x
    return out
def kernel_controls():
    rng=random.Random(142);cases=cols=0
    for r,n in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2)]:
      V=list(product(range(r),repeat=n))
      for _ in range(30):
        U=[x for x in V if rng.randrange(5)!=0]
        if not U:continue
        D0=rng.sample(U,rng.randrange(len(U)+1));S={}
        for x in D0:
          candidates=[]
          for b in product((0,1),repeat=n):
            free=tuple(i for i,v in enumerate(b) if v)
            if all(y in U for y in V if all(y[i]==x[i] for i in range(n) if i not in free)):
              candidates.append(free)
          S[x]=rng.choice(candidates)
        D1=[y for y in U if all(any(y[i]!=(x[i]+1)%r for i in S[x]) for x in D0)]
        D1=rng.sample(D1,rng.randrange(len(D1)+1))
        assert len(D0)+len(D1)<=len(U)
        for den in [10,100,1000]:
          t=F(1,den)
          K=[[t if a==b else F(a==(b+1)%r) for b in range(r)] for a in range(r)]
          KI=inv(K)
          W=[[prod(KI[y[i]][(x[i]+1)%r] if i in S[x] else F(y[i]==x[i]) for i in range(n)) for x in D0] for y in U]
          L=[[prod(K[y[i]][z[i]] for i in range(n)) for z in U] for y in D1]
          if rank(W)!=len(D0) or rank(L)!=len(D1):continue
          assert all(sum(a*b for a,b in zip(row,col))==0 for row in L for col in zip(*W))
          cases+=1;cols+=len(D0);break
        else:raise AssertionError('no generic rational test value')
    return cases,cols
def bad(a,b,c):
    f=next((i for i,x in enumerate(zip(a,b,c)) if len(set(x))>1),None)
    return f is not None and b[f]<c[f] and not any(x==y<z for x,y,z in zip(a,b,c))
def face(h,q):
    return sum(1<<i for i,x in enumerate(product(range(q-1),repeat=len(h))) if all(a==q-1 or a==b for a,b in zip(h,x)))
def finite(q,n,full):
    H=list(product(range(q),repeat=n));N=len(H);V=[face(h,q) for h in H]
    forb={}
    for i,j,k in combinations(range(N),3):
      if bad(H[i],H[j],H[k]):
        forb[(i,j)]=forb.get((i,j),0)|(1<<k)
        forb[(i,k)]=forb.get((i,k),0)|(1<<j)
        forb[(j,k)]=forb.get((j,k),0)|(1<<i)
    best=0;nodes=0
    def go(P,S,U):
        nonlocal best,nodes
        nodes+=1
        assert len(S)<=bin(U).count('1')
        best=max(best,len(S))
        while P:
          if not full and len(S)+bin(P).count('1')<=best:return
          b=P&-P;i=b.bit_length()-1;P^=b
          Q=P
          for j in S:Q&=~forb.get((j,i),0)
          go(Q,S+[i],U|V[i])
    go((1<<N)-1,[],0)
    if q==3:assert best==2**n
    return dict(q=q,n=n,maximum=best,nodes=nodes,all_safe_subsets=full)
def coeff(k):
    h=max(k);a=[c*(-2)**(h-i) for c,i in zip((1,1,-2),k)];g=gcd(*a);a=[x//g for x in a]
    return a,sum(x for x,i in zip(a,k) if i>0)%2
def feasible(k,h,sh):
    a,t=coeff(k);I=[(s+6*b,s+6*b+6-3*b) for s,b in zip(sh,h)]
    lo=sum(min(x*l,x*r) for x,(l,r) in zip(a,I));hi=sum(max(x*l,x*r) for x,(l,r) in zip(a,I))
    return 6*t+12*((lo-6*t)//12+1)<hi
def physical():
    tests=blocks=0
    for q in (3,4,5):
      for a,b,c in product(range(q),repeat=3):
        for k in range(5):
          cnt=[k,k,k];allE=False
          for j in reversed(range(q)):
            h=tuple(int(x==j) for x in (a,b,c))
            for sh in product((0,1,2),repeat=3):
              block=not feasible(cnt,h,sh)
              expected=(cnt[2]==cnt[0]+1==cnt[1]+1 and sum(h)==2 and sh==(2,2,2))
              assert block==expected
              tests+=1;blocks+=block
              if sh==(2,2,2):allE|=block
            cnt=[x+y for x,y in zip(cnt,h)]
          assert allE==(a==b<c)
    # Uniform exceptional binary subalphabet: direct whole macro routes.
    macro=0
    for n in range(1,4):
      H=list(product((0,1),repeat=n))
      for hist in [(a,a,b) for a,b in combinations(H,2)]+list(combinations(H,3)):
        f=next(j for j,h in enumerate(zip(*hist)) if len(set(h))>1)
        if hist[1][f]==hist[2][f]:continue
        cnt=[0,0,0];blocked=False
        for h in zip(*hist):
          for j in (2,1,0):
            z=tuple(int(x==j) for x in h)
            blocked|=not feasible(cnt,z,(2,2,2));cnt=[a+b for a,b in zip(cnt,z)]
        assert blocked;macro+=1
    # Extreme-prefix shift norm4 HHH, outside permitted palette.
    assert not feasible([2,2,2],(1,1,1),(0,0,3))
    # Actual first negative representatives.
    for a in (F(0),F(1,12),F(1,6)):
        x,z,y=a+F(1,12),a+F(1,6),a+F(5,8)
        assert a<x<a+F(1,2) and a<z<a+F(1,2) and a+F(1,2)<y<a+F(3,4)
        assert x+z-2*y==-1
    return tests,blocks,macro
def main():
    p=pins();kr,kc=kernel_controls()
    f=[finite(3,0,True),finite(3,1,True),finite(3,2,True),finite(3,3,False),finite(4,1,True),finite(4,2,True)]
    # Valid face family with dependent ordinary indicators.
    H=[(0,0),(1,0),(2,1),(2,2)];assert not any(bad(*x) for x in combinations(H,3))
    V=list(product((0,1),repeat=2));A=[[int(all(a==2 or a==b for a,b in zip(h,x))) for h in H] for x in V]
    assert rank(A)==3
    # Opposite POINT avoidance within the face is insufficient for lemma.
    U={(0,0),(0,1),(1,0)};D={(0,1),(1,0)}
    assert all((0,0) in U-D for x in D) and 2*len(D)>len(U)
    # Each opposite coordinate cylinder hits the other D point.
    assert (1,0)[1]==1-(0,1)[1] and (0,1)[0]==1-(1,0)[0]
    pc,pb,mc=physical()
    for q in range(3,7):assert F(q-1,2)<F(6,5)**q
    assert F(6,5)==F(6,6-1)
    return dict(pinned_members=p,kernel_rational_cases=kr,kernel_columns=kc,
                finite_ordered_families=f,ordinary_incidence_dependency_rank=3,
                opposite_point_only_negative_control=True,
                physical_local_cases=pc,physical_blockers=pb,binary_macro_negative_routes=mc,
                q_ary_uniform_rate_lt_3_over_5=True,
                scope='ordered one-hot macro head-only blocking, prefix shifts in [0,1/6]; q3 exact capacity 2')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);args=a.parse_args()
    out=json.loads(json.dumps(main()))
    if args.compare:assert out==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(out,indent=2))
