from fractions import Fraction as F
from itertools import product
import json
# Exact grid checks of mixed AP exclusions, including repeated endpoint.
N=120
I={a for a in range(N) if min(a,N-a)<10}
J={(a+40)%N for a in I}
checks=0
for colors in product((0,1),repeat=3):
    if len(set(colors))<2:continue
    X,Y,Z=[(I,J)[i] for i in colors]
    for x,y,z in product(X,Y,Z):
        assert (x+z-2*y)%N!=0;checks+=1
# Negative control: enlarge strict arcs by one grid step; a mixed AP exists.
I2={a for a in range(N) if min(a,N-a)<=10}
J2={(a+40)%N for a in I2}
assert any((x+z-2*y)%N==0 for x,y,z in product(I2,J2,I2))
# Exact finite support checks of character hole claim; arbitrary nonempty
# subsets of the arc cannot enlarge the containing Minkowski image.
A={a for a in range(N) if min(a,N-a)<6}
holes={}
for p,q in [(4,1),(2,-1),(1,1)]:
    S={(p*a+q*b)%N for a,b in product(A,A)}
    holes[f'{p},{q}']=N-len(S)
    assert F(N-len(S),N)>=1-F(abs(p)+abs(q),10)
print(json.dumps({'modulus':N,'mixed_AP_checks':checks,'negative_control':'caught','hole_grid_counts':holes},sort_keys=True))
