from fractions import Fraction as F
from pathlib import Path
import json
cnt=0; terminal=0; bounds=[]
for B in range(32,257,8):
    H=3*B//4-2;J=3*B//4-1;y0=J//2
    D0=F(B*B,8)-B
    assert D0>=F(B*B,16)
    def potential(x):return (F(x)-F(H,2))**2
    def decode(v):return divmod(v,B)
    def valid(v):
        y,x=decode(v);return 0<=y<=J and 0<=x<=H and x%2==0
    for y in range(1,J):
        for x in range(0,H+1,2):
            v=B*y+x;d=2 if 0<x<H else B//2
            a,b=v-d,v+d
            assert valid(a) and valid(b)
            assert a+b==2*v and F((a-v)**2+(b-v)**2,2)==d*d
            drift=(potential(decode(a)[1])+potential(decode(b)[1]))/2-potential(x)
            assert drift==(4 if d==2 else -D0)
            cnt+=1
    for x0 in range(0,H+1,2):
        for y in (0,J):
            for x in range(0,H+1,2):
                assert abs(B*y+x-(B*y0+x0))>=B*B//4
                terminal+=1
    low=F(B**4-9*B**2,320)
    assert low>=F(B**4,640)
    bounds.append({'B':B,'expected_lifetime_lower':str(low),'height_lower':str(low/2)})
out={'schema':'4c-adaptive-apwalk-height-v1','exact_local_transition_checks':cnt,'exact_boundary_displacement_checks':terminal,'bounds':bounds,'status':'PASS'}
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='bounds'})
