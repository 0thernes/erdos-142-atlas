from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
import json
p=Path(__file__).parent
rows=json.loads((p/'crossing-roots.json').read_text(encoding='utf-8'))
failed={x['i']:x for x in json.loads((p/'certificate.json').read_text(encoding='utf-8'))['failed_wider_chambers']}
assert len(rows)==10
checks={'linear_roots':0,'quadratic_isolators':0}
for row in rows:
    i=row['i']; f=failed[i]
    a={int(k):Q(v) for k,v in row['power'].items()}
    assert a=={int(k):Q(v) for k,v in f['failed_guard_power'].items()}
    assert max(a)==row['degree']
    left,right=Q(row['left']),Q(row['right'])
    assert (left,right)==(Q(f['left']),Q(f['right']))
    ev=lambda z:sum(v*z**k for k,v in a.items())
    t=lambda z:left+(right-left)*z
    if row['degree']==1:
        z=Q(row['exact_root_z'])
        assert 0<=z<=1 and ev(z)==0 and t(z)==Q(row['exact_root_t'])
        checks['linear_roots']+=1
    else:
        d=a[1]**2-4*a[2]*a[0]
        assert d==Q(row['discriminant']) and d>0
        assert not (isqrt(d.numerator)**2==d.numerator and isqrt(d.denominator)**2==d.denominator)
        lo,hi=map(Q,row['isolating_z'])
        assert 0<lo<hi<1 and ev(lo)*ev(hi)<0
        # derivative affine and positive at both endpoints => exactly one root.
        assert min(2*a[2]*lo+a[1],2*a[2]*hi+a[1])>0
        assert (t(lo),t(hi))==tuple(map(Q,row['isolating_t']))
        checks['quadratic_isolators']+=1
print(json.dumps(checks,sort_keys=True))
