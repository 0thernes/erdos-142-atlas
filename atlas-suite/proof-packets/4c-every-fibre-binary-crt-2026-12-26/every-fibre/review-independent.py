from random import Random
from itertools import product
import json
rng=Random(20261226)
cases=targets=0
for mod in (5,6,7,8,9):
 for _ in range(8):
    m=mod+9;de=[(rng.randrange(mod),rng.randrange(mod)) for i in range(m)]
    vals=[(e,0,d,(d-e)%mod) for d,e in de] # ranks Z Y X W
    essential=[];reserve=[];A={0:()}
    for i,C in enumerate(vals):
        nxt={(a+c)%mod:seq+((i,j),) for a,seq in A.items() for j,c in enumerate(C)}
        if len(nxt)==len(A):
            assert set(nxt)==set(A);reserve.append(i)
        else:
            essential.append(i);A=nxt
    T=set(A);assert len(essential)<=len(T)-1
    assert 2**len(reserve)>len(T)**2
    for i in reserve:
        assert all({(a+c)%mod for a in T}==T for c in vals[i])
    # Find equal endpoint score shift directly from {positive-only subset} sums.
    seen={}
    for z in range(1<<len(reserve)):
        a=sum(de[i][0] for j,i in enumerate(reserve) if z>>j&1)%mod
        b=sum(de[i][1] for j,i in enumerate(reserve) if z>>j&1)%mod
        if (a,b) in seen:
            p=seen[a,b];eps={i:(z>>j&1)-(p>>j&1) for j,i in enumerate(reserve)};break
        seen[a,b]=z
    assert any(eps.values())
    # Every target achieved with a common choice of all essential blocks.
    for t in T:
        rows=[[1]*m for _ in range(3)]
        for i,sign in eps.items():
            for row,j in zip(rows,{1:(2,1,0),-1:(1,2,3),0:(1,1,1)}[sign]):row[i]=j
        s=sum(vals[i][j] for i,j in enumerate(rows[1]))%mod
        assert all(sum(vals[i][j] for i,j in enumerate(r))%mod==s for r in rows)
        for i,j in A[(t-s)%mod]:
            for row in rows:row[i]=j
        assert all(sum(vals[i][j] for i,j in enumerate(r))%mod==t for r in rows)
        V=[sum(j*16**i for i,j in enumerate(row)) for row in rows]
        assert V[0]+V[2]==2*V[1] and V[0]!=V[2]
        targets+=1
    cases+=1
print(json.dumps(dict(composite_and_prime_cyclic_systems=cases,every_attainable_target_APs=targets,status='PASS')))
