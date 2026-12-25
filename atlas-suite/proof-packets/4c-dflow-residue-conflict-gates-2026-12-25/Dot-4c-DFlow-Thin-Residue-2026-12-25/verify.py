from itertools import product
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json,random
rng=random.Random(142)
r={'actual_congruence_checks':0,'transform_bijections':0,'pair_cover_checks':0,'actual_AP_witnesses':0,'q2_sharp_fixtures':0}
for q in range(2,9):
  for L in (4,5):
    for rem in range(q):
      B=q*L+rem
      fib=[list(range(a,B,q)) for a in range(q)]
      for a,b,d in product(range(q),repeat=3):
        residual={x+z-2*y for x,y,z in product(fib[a],fib[b],fib[d])}
        for c,cp in product((-1,0,1),repeat=2):
          assert ((B*cp-c) in residual)==((c+a+d-2*b-rem*cp)%q==0)
          r['actual_congruence_checks']+=1
def psi(W,q,R):
    out=[0]*(len(W)+1)
    for i in reversed(range(len(W))):out[i]=(W[i]+R[i]*out[i+1])%q
    return tuple(out[:-1])
def inv(V,q,R):
    return tuple((v-R[i]*(V[i+1] if i+1<len(V) else 0))%q for i,v in enumerate(V))
def val(W,B):
    return sum(w*prod(B[:i]) for i,w in enumerate(W))
for q in range(2,8):
  for n in range(1,5):
    for R in [tuple(0 for _ in range(n)),tuple(rng.randrange(q) for _ in range(n)),tuple(q-1 for _ in range(n))]:
      for W in product(range(q),repeat=n):
        assert inv(psi(W,q,R),q,R)==W
        r['transform_bijections']+=1
for q in range(2,25):
    edges=[(0,1,F(1))] if q==2 else [(a,(a+1)%q,F(1,2)) for a in range(q)]
    assert len({frozenset((a,b)) for a,b,w in edges})==len(edges)
    assert sum(w for a,b,w in edges)==F(q,2)
    for a,b in product(range(q),repeat=2):
        assert sum(w*v for x,y,w in edges for t,u,v in edges if a in (x,y) and b in (t,u))==1
        r['pair_cover_checks']+=1
for q in range(2,10):
  for n in range(2,8):
    for rep in range(20):
      R=[rng.randrange(q) for _ in range(n)]
      B=[q*rng.randrange(4,8)+v for v in R]
      U=[rng.randrange(q) for _ in range(n)];V=list(U)
      # Ensure nonzero transformed interior difference.
      pos=rng.randrange(1,n);V[pos]=(V[pos]+rng.choice((-1,1)))%q
      for i in range(1,n):
        if i!=pos and rng.randrange(2):V[i]=(V[i]+rng.choice((-1,1)))%q
      W=inv(U,q,R);Z=inv(V,q,R)
      cs=[0]
      for i in range(1,n):
        d=(U[i]-V[i])%q
        cs.append(0 if d==0 else 1 if d==1 else -1)
      cs.append(0)
      assert any(cs) and cs[0]==cs[-1]==0
      xx=[];yy=[];zz=[]
      for i in range(n):
        a,b,d=W[i],W[i],Z[i]
        assert (cs[i]+a+d-2*b-R[i]*cs[i+1])%q==0
        target=B[i]*cs[i+1]-cs[i]
        tri=next((x,y,z) for x,y,z in product(range(a,B[i],q),range(b,B[i],q),range(d,B[i],q)) if x+z-2*y==target)
        x,y,z=tri;xx.append(x);yy.append(y);zz.append(z)
      a,b,c=[val(w,B) for w in (xx,yy,zz)]
      assert a+c==2*b and a!=c
      r['actual_AP_witnesses']+=1
# q=2 sharp two parity words with different Psi_0, even/odd radices.
# Exhaust all ordinary APs at small base/n, independently test carries.
for B in [(8,8),(8,9),(9,8),(9,9),(8,8,8),(9,8,9)]:
    n=len(B);q=2;R=[b%2 for b in B]
    W=(0,)*n
    V=inv((1,)+(0,)*(n-1),q,R)
    assert psi(W,q,R)[0]!=psi(V,q,R)[0]
    words={val(w,B):w for w in product(*(range(b) for b in B)) if tuple(d%2 for d in w) in (W,V)}
    vals=sorted(words)
    for a in vals:
        for c in vals:
            if a>=c or (a+c)%2:continue
            b=(a+c)//2
            if b not in words:continue
            assert all(x+z==2*y for x,y,z in zip(words[a],words[b],words[c]))
    assert len(words)>=2*prod(b//2 for b in B)
    if all(b%2==0 for b in B):assert len(words)==2**(1-n)*prod(B)
    r['q2_sharp_fixtures']+=1
Path('verified.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
print(json.dumps(r,indent=2))
print('EXACT REPLAY PASS')
