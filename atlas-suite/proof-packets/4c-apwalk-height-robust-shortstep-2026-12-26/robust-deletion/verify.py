from pathlib import Path
from fractions import Fraction as F
import random,json
rng=random.Random(149)
checks=0;boundaries=0
for B in (128,256,384,512):
    H=3*B//4-2;J=3*B//4-1;low=list(range(0,H+1,2))
    for q,r in ((0,0),(B//128-1,B//128-1)):
        m=q+1;kappa=r+1;L=2*r+1
        bad=set(rng.sample(range(J+1),r))
        rows={y:set(low)-set(rng.sample(low,q)) for y in range(J+1) if y not in bad}
        def valid(v):
            y,x=divmod(v,B);return y in rows and x in rows[y]
        def F0(x):return (F(x)-F(H,2))**2
        for y in range(L,J-L+1):
            if y in bad:continue
            for x in rows[y]:
                v=B*y+x
                interior=4*m<=x<=H-4*m
                def choose():
                    if interior:
                        for d in range(2,4*m+1,2):
                            if valid(v-d) and valid(v+d):return d
                    else:
                        for k in range(2*r+1):
                            for j in range(2*q+1):
                                d=k*B+B//2+2*j
                                if valid(v-d) and valid(v+d):return d
                    raise AssertionError((B,q,r,y,x))
                d=choose();a,b=v-d,v+d
                assert valid(a) and valid(b) and a+b==2*v
                drift=(F0(a%B)+F0(b%B))/2-F0(x)
                assert drift<= (16*m*m if interior else -F(B*B,16))
                if not interior: assert max(abs(F(a%B)-F(H,2)),abs(F(b%B)-F(H,2)))<=F(3*B,16)+1
                assert d<= (4*m if interior else 2*kappa*B)
                checks+=1;boundaries+=not interior
        assert B*(F(3*B,8)-1-3*r)-H>=F(B*B,4)
        assert 9*kappa*kappa*B*B <= F(B**4,32)
out={'schema':'4c-apwalk-robust-deletion-v1','exact_transition_checks':checks,'boundary_checks':boundaries,'status':'PASS','note':'Four base values, two deletion regimes each; seeded arbitrary missing-value fixtures; no simulation.'}
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
