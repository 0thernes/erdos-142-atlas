from fractions import Fraction as Q
from itertools import product
import json
def rows(x,z,grad):
    y=(x+z)/2
    p,q,r=map(grad,(x,y,z))
    return ((p-q/2,-q/2),(-q/2,r-q/2))
def det(a,b):return a[0]*b[1]-a[1]*b[0]
n=0
for i,j in product(range(-10,11),repeat=2):
    x,z=Q(i,4),Q(j,4)
    R=rows(x,z,lambda t:2*t)
    assert det(*R)==-(x-z)**2
    n+=1
    if x*z*(x+z):
        R=rows(x,z,lambda t:-1/t)
        assert det(*R)==0
        n+=1
pairs=[((1,3),(1,5)),((-1,2),(-1,3))]
signs=[1,-1]
for pair,sgn in zip(pairs,signs):
    cols=[]
    for a,b in pair:
        x,z=Q(a),Q(b)
        y=(x+z)/2
        ratio=y*y/abs(x*z)
        assert (ratio-1)*sgn>0
        R=rows(x,z,lambda t:-1/t)
        assert det(*R)==0
        cols.extend(zip(*R))
    assert any(det(a,b)!=0 for a in cols for b in cols)
print(json.dumps(dict(rational_determinants=n,paired_sign_controls=len(pairs),status="PASS")))
