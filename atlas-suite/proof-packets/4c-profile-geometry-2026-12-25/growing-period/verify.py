from collections import Counter
from math import gcd, prod
from pathlib import Path
import itertools, json, random
W=("200121010201","201012102001","201210200101")
PRIMES=(13,17,19,23,29,31,37,41,43,47)
P=prod(PRIMES)
def profile(w,p):
    return Counter((i%p,w[i:i+3]) for i in range(len(w)-2))
def verify(p,n):
    L=next(q for q in PRIMES if p%q)
    assert gcd(p,L)==1 and n>=p*L
    block=tuple("0"*(L-12)+w for w in W)
    out=tuple(w*p+"0"*(n-p*L) for w in block)
    a,b,c=map(lambda w:int(w,3),out)
    assert a<b<c and a+c==2*b
    assert len(set(map(len,out)))==1 and len(out[0])==n
    assert len(set(w[:2] for w in out))==len(set(w[-2:] for w in out))==1
    assert all("11" not in w and "22" not in w for w in out)
    assert profile(out[0],p)==profile(out[1],p)==profile(out[2],p)
    return n
# Exact direct integer/profile checks, plus separate residue permutation checks.
edges=0; cases=0
for p in range(1,257):
    L=next(q for q in PRIMES if p%q)
    assert sorted(j*L%p for j in range(p))==list(range(p))
    for gap in (0,1,2,17):
        edges+=verify(p,p*L+gap); cases+=1
# For every proper subset of the primes, use its product as an adversarial p.
# Large lengths are *not* materialized. This tests all missing-prime choices.
certs=[]
for mask in range((1<<len(PRIMES))-1):
    p=prod(q for i,q in enumerate(PRIMES) if (mask>>i)&1)
    L=next(q for q in PRIMES if p%q)
    assert 1<=p<P and 12<=L<=47 and gcd(p,L)==1
    certs.append((mask,p,L))
# Full product fails this particular finite prime cover, but not the lifting theorem.
assert all(P%q==0 for q in PRIMES)
# Reuse the same length for all three words but break one repetition: reject.
x,y,z=(w*13 for w in W)
assert int(x,3)+int(z,3)==2*int(y,3)
assert int(x,3)+int(z,3)!=2*int(y[:-1]+"0",3)
result={"primorial":P,"prime_set":PRIMES,"direct_cases":cases,"word_positions_per_channel":edges,"coprime_phase_permutations":256,"proper_subset_covers":len(certs),"negative_controls":2,"certificates":certs,"scope":"all-fiber profiles; no global 4c coefficient"}
Path(__file__).with_name("result.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print(json.dumps({k:v for k,v in result.items() if k!="certificates"}))
