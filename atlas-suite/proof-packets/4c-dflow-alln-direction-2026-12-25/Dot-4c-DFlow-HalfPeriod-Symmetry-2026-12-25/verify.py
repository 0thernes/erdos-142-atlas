from itertools import product
from pathlib import Path
from random import Random
import json
import numpy as np
rng=Random(142)
sign_controls=0; unique=0; approximate=0
for k in range(1,6):
    # Identity rows and correlated sums, row lattice spans Z^k.
    rows=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    rows += [tuple(int(i==j or i==(j+1)%k) for i in range(k)) for j in range(k)]
    H=list(product(range(2),repeat=k))
    signs={h:tuple((-1)**sum(a*b for a,b in zip(h,row)) for row in rows) for h in H}
    assert len(set(signs.values()))==2**k
    for _ in range(50):
        c=[rng.randrange(-100,101) for r in rows]
        values={h:sum(x*y for x,y in zip(c,signs[h])) for h in H}
        maxima=[h for h in H if values[h]==max(values.values())]
        for g in H:
            z=[x*y for x,y in zip(c,signs[g])]
            shifted={h:sum(x*y for x,y in zip(z,signs[h])) for h in H}
            assert all(shifted[h]==values[tuple(x^y for x,y in zip(h,g))] for h in H)
            sign_controls+=len(H)
            if len(maxima)==1:
                unique+=1
                assert max(shifted,key=shifted.get)==tuple(x^y for x,y in zip(maxima[0],g))
        # Exact combinatorial counterpart of robust correction:
        # raising each nonpositive coefficient by epsilon/2 corrects
        # every negative flipped sum of absolute size <=epsilon/2.
        eps=max(values.values())-values[(0,)*k]
        z=[2*x+(eps if x<=0 else 0) for x in c]
        vals={h:sum(x*y for x,y in zip(z,signs[h])) for h in H}
        assert vals[(0,)*k]==max(vals.values())
        approximate+=1
coverage=[];modular_checks=0
for p,k,den in [(1009,2,16),(100003,3,27),(100003,4,16)]:
    D=(p-1)//2;j=np.arange(1,D+1,dtype=np.int64)
    hits=[]
    for _ in range(12):
        a=np.array([rng.randrange(p) for i in range(k)],dtype=np.int64)
        R=j[:,None]*a[None,:]%p
        ok0=den*np.minimum(2*R,2*p-2*R)<=2*p
        ok1=den*np.abs(2*R-p)<=2*p
        count=0
        for h in product(range(2),repeat=k):
            mask=np.ones(D,dtype=bool)
            for i,v in enumerate(h):mask&=(ok1[:,i] if v else ok0[:,i])
            count+=bool(np.any(mask))
            modular_checks+=D
        hits.append(count)
    coverage.append(dict(p=p,k=k,D=D,eta=f'1/{den}',all_targets_hit=sum(v==2**k for v in hits),trials=len(hits),targets_hit=hits))
out=dict(status='PASS',exact_sign_action_controls=sign_controls,unique_max_shift_checks=unique,approximate_correction_checks=approximate,modular_box_position_checks=modular_checks,observed_coverage=coverage)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='observed_coverage'})
for row in coverage:print(row['p'],row['k'],row['all_targets_hit'],row['trials'])
