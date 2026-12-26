from fractions import Fraction as F
from itertools import combinations,product
import json
from pathlib import Path
# Independent (x,z) polygon with y=(x+z-k)/2.
def minpoly(q,a,b,c,k,eta,center):
    lo=lambda i:(i+eta)/q; hi=lambda i:(i+1-eta)/q
    constraints=[(1,0,hi(a)),(-1,0,-lo(a)),(0,1,hi(c)),(0,-1,-lo(c)),
                 (1,1,2*hi(b)+k),(-1,-1,-2*lo(b)-k)]
    verts=set()
    for (a,b,c),(d,e,f) in combinations(constraints,2):
        det=a*e-b*d
        if det:
            x=(c*e-b*f)/det;z=(a*f-c*d)/det
            if all(A*x+B*z<=C for A,B,C in constraints):verts.add((x,z))
    if not verts:return None
    def v(x,z):
        y=(x+z-k)/2
        return (x-center)**2+(z-center)**2-2*(y-center)**2
    vals=[v(*p) for p in verts]
    for (x,z),(y,w) in combinations(verts,2):
        if not any(A*x+B*z==C and A*y+B*w==C for A,B,C in constraints):continue
        l=v(x,z);r=v(y,w);m=v((x+y)/2,(z+w)/2); A=2*(l+r-2*m);B=r-l-A
        if A>0:
            t=-B/(2*A)
            if 0<t<1:vals.append(l+B*t+A*t*t)
    # derivative sum = 2k !=0, so no interior stationary point.
    return min(vals)
rows=checks=0
for line in Path('search-results.jsonl').read_text().splitlines():
    r=json.loads(line);q=r['q'];eta=F(r['eta']);center=F(r['center']);S=set(r['mask']);assert len(S)==r['size']
    assert F(len(S),2*q)*(1-2*eta)==F(r['density'])
    best=None
    for a,b,c,k in product(range(q),range(q),range(q),(-1,1)):
        if a>c:continue
        if not any({2*a+p,2*b+y,2*c+z}<=S for p,z in ((0,1),(1,0)) for y in (0,1)):continue
        result=minpoly(q,a,b,c,k,eta,center)
        if result is None:continue
        assert result>0
        best=result if best is None else min(best,result)
        checks+=1
    assert best==(None if r['min_actual'] is None else F(r['min_actual']))
    rows+=1
print(json.dumps(dict(selected_masks=rows,exact_applicable_triples=checks,scope='q in data = grid size; residue alphabet size 2',status='PASS')))
