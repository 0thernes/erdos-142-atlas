from itertools import product
from functools import reduce
from operator import xor
from random import Random
import json
rng=Random(20261226)
RANK_AP=[(x,y,z) for x,y,z in product(range(4),repeat=3) if x+z==2*y]
assert len(RANK_AP)==8
def image(vs):
    T={0}
    for d,e in vs:T={t^s for t in T for s in (0,d,e,d^e)}
    return T
def bad_fibres(vs):
    # ranks Z,Y,X,W; compare actual additive scores on all coordinatewise AP triples.
    choices=[(e,0,d,d^e) for d,e in vs]
    hits=set()
    for R in product(RANK_AP,repeat=len(vs)):
        if all(x==y==z for x,y,z in R):continue
        a=b=c=0
        for col,(x,y,z) in zip(choices,R):a^=col[x];b^=col[y];c^=col[z]
        if a==b==c:hits.add(a)
    return hits
cases=targets=0
for vs in product(list(product(range(2),repeat=2)),repeat=3):
    T=image(vs);assert bad_fibres(vs)==T
    cases+=1;targets+=len(T)
for _ in range(12):
    vs=[(rng.randrange(4),rng.randrange(4)) for i in range(5)]
    T=image(vs);assert bad_fibres(vs)==T
    cases+=1;targets+=len(T)
sharp=0
for t in range(1,4):
    vs=[(1<<i,1<<i) for i in range(t)]+[(0,1<<i) for i in range(t)]
    assert len(image(vs))==1<<t and not bad_fibres(vs)
    sharp+=1
# Exact realization even if pairs share symbols, all ordered rank states.
for B in (2,4,6,8):
    a=0;b=B//2;u=0;v=1
    Z=(b,v,a,u);Y=(a,v,b,u);X=(b,u,a,v);W=(a,u,b,v)
    for d,e in product(range(8),repeat=2):
        f0={b:e}; f1={u:d^e}
        F=lambda w:f0.get(w[0],0)^f1.get(w[1],0)
        assert list(map(F,(Z,Y,X,W)))==[e,0,d,d^e]
# Exhaustively ordinary rank-to-digit AP equivalence in radix 16 for length 3,
# including possible negative carry starting from zero.
V=[sum(x*16**i for i,x in enumerate(w)) for w in product(range(4),repeat=3)]
for x,y,z in product(V,repeat=3):
    if x+z==2*y:assert all((x//16**i)%16+(z//16**i)%16==2*((y//16**i)%16) for i in range(3))
print(json.dumps(dict(every_fibre_systems=cases,reachable_targets=targets,sharp_systems=sharp,
                      explicit_digit_score_realizations=4*64,rank_AP_equivalence_triples=len(V)**3,status='PASS')))
