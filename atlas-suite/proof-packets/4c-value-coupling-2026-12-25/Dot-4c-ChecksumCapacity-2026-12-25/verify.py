from pathlib import Path
from itertools import product
import json, random
P=Path(__file__).parent
def subset_sums(weights,q):
    s=[0]
    for w in weights:s=s+[(x+w)%q for x in s]
    return s
small=[]
for k in range(1,5):
    checked=0
    for q in range(1,2**k):
        for w in product(range(q),repeat=k):
            checked+=1
            sums=subset_sums(w,q)
            assert len(set(sums))<len(sums)
    binary=[2**j for j in range(k)]
    assert len(set(subset_sums(binary,2**k)))==2**k
    small.append({'k':k,'all_below_bound_weight_tuples':checked,'sharp_modulus':2**k})
# weights for n=k+1 digit blocks; c0=cn=0
rng=random.Random(142)
tel=0
for n in range(2,19):
  for _ in range(100):
    B=rng.randrange(3,10000000); weights=[rng.randrange(-1000,1000) for _ in range(n)]
    c=[0]+[rng.randrange(-1,2) for _ in range(n-1)]+[0]
    delta=[B*c[i+1]-c[i] for i in range(n)]
    lhs=sum(w*d for w,d in zip(weights,delta))
    rhs=sum((B*weights[j-1]-weights[j])*c[j] for j in range(1,n))
    assert lhs==rhs
    tel+=1
B=15**6;k=5;n=k+1;q=17
w=[j*j+3*j+1 for j in range(n)]
coeff=[(B*w[j-1]-w[j])%q for j in range(1,n)]
seen={};collision=None
for mask in range(2**k):
    s=sum(coeff[j] for j in range(k) if (mask>>j)&1)%q
    if s in seen:collision=(seen[s],mask,s);break
    seen[s]=mask
a,b,s=collision
c=[0]+[((a>>j)&1)-((b>>j)&1) for j in range(k)]+[0]
delta=[B*c[i+1]-c[i] for i in range(n)]
assert any(c) and sum(wi*di for wi,di in zip(w,delta))%q==0
# every delta of this size is attainable in the *unrestricted* block alphabet.
def realization(d):
    if d>=0:
        x=min(d,B-1);z=d-x;y=0
    else:
        d=-d;x=0 if d%2==0 else 1;z=0;y=(d+x)//2
    assert 0<=x<B and 0<=y<B and 0<=z<B and x+z-2*y==(d if y==0 else -d)
    return x,y,z
blocks=[realization(d) for d in delta]
X,Y,Z=[sum(coord*(B**i) for i,coord in enumerate(t)) for t in zip(*blocks)]
assert X+Z==2*Y and X!=Y
scores=[sum(wi*xi for wi,xi in zip(w,t))%q for t in zip(*blocks)]
assert (scores[0]+scores[2]-2*scores[1])%q==0
out={'small_exhaustion':small,'telescoping_checks':tel,'explicit_abstract_carry_relation':{'radix':B,'q':q,'weights':w,'coefficients_mod_q':coeff,'colliding_binary_masks':[a,b],'subset_residue':s,'carries':c,'deltas':delta,'unrestricted_actual_blocks':blocks,'integer_AP':[X,Y,Z],'score_residues':scores,'warning':'only checksum AP relation established, not individual equal score or reachability in restricted alphabet'},'scope':'arbitrary abstract signed carry vectors and one additive checksum group; actual reachable sets can be much smaller'}
(P/'result.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps(out))
