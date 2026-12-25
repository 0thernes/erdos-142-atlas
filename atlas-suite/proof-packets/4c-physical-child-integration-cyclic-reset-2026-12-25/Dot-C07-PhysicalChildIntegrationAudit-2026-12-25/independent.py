from pathlib import Path
from fractions import Fraction as Q
from math import comb
import hashlib,json,collections
P=Path(__file__).parent
a=json.loads((P/'audit-receipt.json').read_text())
g=json.loads((P/'guard-dictionary.json').read_text())
ncoeff=0
for key,r in g.items():
    p={int(k):Q(v) for k,v in r['power'].items()}
    assert hashlib.sha256(repr(tuple(sorted((k,str(v)) for k,v in p.items()))).encode()).hexdigest()==key
    b=list(map(Q,r['bernstein']));n=len(b)-1
    assert n==max(p) and all(v*r['sign']>=0 for v in b) and any(v*r['sign']>0 for v in b)
    assert r['strict_on_closed']==all(v*r['sign']>0 for v in b)
    # inverse binomial expansion of Bernstein basis, independent of forward production
    for k in range(n+1):
        coeff=sum((b[j]*comb(n,j)*comb(n-j,k-j)*(-1)**(k-j) for j in range(k+1)),Q(0))
        assert coeff==p.get(k,Q(0))
        ncoeff+=1
tasks={(r['mode'],r['index'],r['class'],r['half']) for r in a['receipts']}
want={('marked',i,c,0) for i in range(24) for c in range(2 if i<7 else 1)}|{('pre',i,c,h) for i in range(47) for c in range(2) for h in range(2)}
assert tasks==want and len(a['receipts'])==a['total_tasks']==a['passed']==219 and not a['failures'] and len(g)==a['unique_guard_polynomials']
refs=collections.Counter();s=collections.Counter();c=collections.Counter()
for r in a['receipts']:
    s.update(r['stats']);c.update(r['checks'])
    assert len({k for k,v in r['guard_refs']})==len(r['guard_refs'])
    for k,v in r['guard_refs']:
        assert k in g and isinstance(v,int) and v>0
        refs[k]+=v
assert set(refs)==set(g)
assert all(sum(Q(w,90)*Q(i,4)**d for i,w in enumerate([7,32,12,32,7]))==Q(1,d+1) for d in range(6))
out={'passed':219,'unique_guard_polynomials':len(g),'inverse_bernstein_coefficients':ncoeff,'guard_reference_occurrences':sum(refs.values()),'stats':dict(s),'checks':dict(c),'boole_degree_checks':6,'scope':'independent exact dictionary arithmetic + chart coverage; source generation separate'}
(P/'independent-receipt.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print(json.dumps(out))
