"""Exact polygon vertex/edge/interior stationarity check, independent of source min2."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,product
import json
from pathlib import Path
import verify as v
original=v.min2
@lru_cache(None)
def poly(M,i,j,k,T,mx,ox,my,oy,mz,oz):
    # x,z coordinates, y=(x+z-T)/2. 6 closed linear inequalities.
    L=[(1,0,i+1),(-1,0,-i),(0,1,k+1),(0,-1,-k),
       (1,1,2*j+T+2),(-1,-1,-2*j-T)]
    def inside(x,z):return all(a*x+b*z<=c for a,b,c in L)
    verts=set()
    for (a,b,c),(d,e,f) in combinations(L,2):
        det=a*e-b*d
        if det:
            x=F(c*e-b*f,det); z=F(a*f-c*d,det)
            if inside(x,z): verts.add((x,z))
    assert len(verts)>=3
    def q(x,z):
        return (mx*x-M*ox)**2+(mz*z-M*oz)**2-2*(my*(x+z-T)/2-M*oy)**2
    vals=[q(*p) for p in verts]
    # Each edge shares one bounding line, q restricted to affine segment is quadratic.
    for (x,z),(y,w) in combinations(verts,2):
        if not any(a*x+b*z==c and a*y+b*w==c for a,b,c in L):continue
        f0=q(x,z); f1=q(y,w); fm=q((x+y)/2,(z+w)/2)
        A=2*(f0+f1-2*fm);B=f1-f0-A
        if A>0:
            t=-B/(2*A)
            if 0<t<1:vals.append(f0+B*t+A*t*t)
    # Full quadratic can be indefinite; interior minimum must be stationary.
    # In singular case an interior stationary line exits at an edge with identical value.
    a=2*mx*mx-my*my;b=-my*my;e=2*mz*mz-my*my
    d=2*mx*M*ox-my*my*T-2*my*M*oy
    f=2*mz*M*oz-my*my*T-2*my*M*oy
    det=a*e-b*b
    if det:
        x=F(d*e-b*f,det);z=F(a*f-b*d,det)
        if inside(x,z):vals.append(q(x,z))
    result=min(vals)
    assert result==original(M,i,j,k,T,mx,ox,my,oy,mz,oz)
    return result
v.min2=poly
W=json.loads(Path('witnesses.json').read_text())
assert F(W['copied']['rho'])>0 and F(W['offset']['rho'])>0
for r, key in ((W['copied'],'T'),(W['offset'],'T'),(W['strict'],'t')):
    M=r['M']; T=r[key]
    assert any(T) and all((2*t)%M==0 for t in T)
R1=v.verify(W['copied'])
o=W['offset']; C=o['cells'];n=len(C)
R2=v.verify(o,[(C[i%n][0],C[i%n][1],i//n,F(o['potential'][i])) for i in o['S']])
# Strict shift, independent endpoint-cell pair residual candidate midpoint enumeration.
S=W['strict']; M=S['M'];T=S['t'];cells=set(map(tuple,S['selected']))
assert len(cells)==len(S['selected'])
def possible(a,b,t):
    return [c for c in range(M) if min((a+b-2*c-t)%M,(-a-b+2*c+t)%M)<2]
for x,z in product(cells,repeat=2):
    mid=set(product(possible(x[0],z[0],T[0]),possible(x[1],z[1],T[1])))
    assert not(mid&cells)
# Exact physical copy disjoint even when endpoints can coincide.
trans={tuple((a+t)%M for a,t in zip(x,T)) for x in cells}
assert cells.isdisjoint(trans)
assert R1['min_defect']==R2['min_defect']=='0'
print(json.dumps(dict(copied=R1,offset=R2,distinct_coordinate_polygons=poly.cache_info().misses,
                      strict_endpoint_pairs=len(cells)**2,strict_area=str(F(2*len(cells),M*M)),
                      status='PASS'),indent=2))
