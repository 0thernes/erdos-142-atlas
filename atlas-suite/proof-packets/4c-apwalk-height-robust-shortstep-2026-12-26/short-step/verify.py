from fractions import Fraction as F
from pathlib import Path
import json
checks=0; short=0; long=0; cases=0
for N in range(12,61,4):
    for D in range(1,8):
        # Interval islands separated by gaps larger than D, so short AP
        # lies within one island. The actual alphabet may contain longer APs.
        width=max(2,D//2+1); gap=2*D+1; period=width+gap
        A=[x for x in range(N) if x%period<width]
        h={x:(x%period)**2 for x in A};H=max(h.values())
        g={x:int(3*(h[x]+F((H+1)*x*x,(D+1)**2))) for x in A}
        assert max(g.values())-min(g.values())<=3*H+F(3*(H+1)*(N-1)**2,(D+1)**2)+1
        cases+=1
        for y in A:
            for x in A:
                if x>=y:continue
                z=2*y-x
                if z not in h:continue
                diff=y-x
                if diff<=D:
                    assert h[x]+h[z]-2*h[y]>0
                    short+=1
                else:long+=1
                assert g[x]+g[z]-2*g[y]>0
                checks+=1
out={'schema':'4c-short-step-height-bridge-v1','finite_cases':cases,'exact_ap_checks':checks,'short':short,'long':long,'status':'PASS'}
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
