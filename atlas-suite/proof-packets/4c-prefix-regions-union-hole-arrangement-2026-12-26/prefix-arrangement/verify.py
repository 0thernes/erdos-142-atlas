from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent

def clip(P,a,b,c):
    # closed polygon intersect a*x+b*y<=c, exact boundary arithmetic
    Q=[]
    if not P:return Q
    for A,B in zip(P,P[1:]+P[:1]):
        va=a*A[0]+b*A[1]-c;vb=a*B[0]+b*B[1]-c
        if va<=0:Q.append(A)
        if va<0<vb or vb<0<va:
            t=va/(va-vb);Q.append(tuple(x+t*(y-x) for x,y in zip(A,B)))
    return Q

def hull(P):
    P=sorted(set(P))
    if len(P)<3:return []
    def cross(o,a,b):return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    def half(P):
        H=[]
        for p in P:
            while len(H)>=2 and cross(H[-2],H[-1],p)<=0:H.pop()
            H.append(p)
        return H
    H=half(P)[:-1]+half(P[::-1])[:-1]
    return H if len(H)>=3 else []

def area(P):
    return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(P,P[1:]+P[:1])))/2 if len(P)>=3 else F(0)

square=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
def polygon(ineq):
    P=square
    for a,b,c in ineq:P=clip(P,F(a),F(b),F(c))
    return hull(P)

# Each source prefix state: base/high count B0,B1,B2 or added E1.
regions=[]
for bit in (0,1):
    ineq=[(1,0,F(1,2)),(0,-1,-F(1,2)),(-1,1,F(2,3))]
    ineq.append((0,1,F(3,4)) if bit==0 else (0,-1,-F(3,4)))
    P=polygon(ineq);regions.append((f'B{bit}',P,ineq))
# High root transformed second V=.5-2z+j, j integer lift in 0,1,2.
for j in range(3):
    for mode in ('B1','B2','E1'):
        ineq=[(-1,0,-F(1,2)),(1,0,F(3,4))]
        if mode=='E1':
            ineq.extend([(0,2,F(1,4)+j),(0,-2,-j)])
        else:
            ineq.extend([(0,2,j),(0,-2,F(1,2)-j),(2,-2,F(5,3)-j)])
            ineq.append((0,-2,F(1,4)-j) if mode=='B1' else (0,2,j-F(1,4)))
        P=polygon(ineq)
        if area(P)>0:regions.append((mode,P,ineq))
counts=defaultdict(F)
for s,P,_ in regions:counts[s]+=area(P)
assert counts=={'B0':F(35,288),'B1':F(77,576),'B2':F(7,192),'E1':F(1,16)}
assert sum(v for k,v in counts.items() if k.startswith('B'))==F(7,24)
polys=[]
for i,(s,P,_) in enumerate(regions):
    for t,Q,_ in regions[i:]:
        S=hull([(a+c,b+d) for a,b in P for c,d in Q])
        for k,l in product((0,1),repeat=2):
            Z=[(x-k,y-l) for x,y in S]
            for row in [(-1,0,0),(1,0,1),(0,-1,0),(0,1,1)]:
                Z=clip(Z,*map(F,row))
            Z=hull(Z)
            if area(Z)>0:polys.append((tuple(sorted((s,t))),Z))
# Collect all critical x values (vertices and pair intersections of active
# affine edges). Then exact vertical interval ordering is fixed on slabs.
edges=[];xs={F(0),F(1)}
for i,(s,P) in enumerate(polys):
    for A,B in zip(P,P[1:]+P[:1]):
        xs.update([A[0],B[0]])
        if A[0]==B[0]:continue
        m=(B[1]-A[1])/(B[0]-A[0]);b=A[1]-m*A[0]
        edges.append((i,min(A[0],B[0]),max(A[0],B[0]),m,b))
unique=sorted(set((lo,hi,m,b) for _,lo,hi,m,b in edges))
for (lo,hi,m,b),(L,H,v,c) in combinations(unique,2):
    if m==v:continue
    x=(c-b)/(m-v)
    if max(lo,L)<x<min(hi,H):xs.add(x)
xs=sorted(xs);areas=defaultdict(F);cells=[]
# Independent feasibility test on original two source polygons: intersect P
# with target+integer-Q using Q's original linear inequalities and square.
def direct_classes(x,y):
    ans=set()
    for i,(s,P,_) in enumerate(regions):
        for t,Q,ineq in regions[i:]:
            for k,l in product((0,1),repeat=2):
                # q=(x+k,y+l)-p must satisfy all Q inequalities.
                V=P
                for a,b,c in list(ineq)+[(-1,0,0),(1,0,1),(0,-1,0),(0,1,1)]:
                    V=clip(V,-F(a),-F(b),F(c)-F(a)*(x+k)-F(b)*(y+l))
                    if not V:break
                if area(V)>0:ans.add(tuple(sorted((s,t))));break
    return tuple(sorted(ans))
checks=0
for lo,hi in zip(xs,xs[1:]):
    x=(lo+hi)/2;active=defaultdict(list)
    for i,A,B,m,b in edges:
        if A<x<B:active[i].append((m*x+b,m,b))
    ev=[]
    for i,E in active.items():
        assert len(E)==2
        E.sort()
        ev.append((*E[0],i,1));ev.append((*E[1],i,-1))
    ev.sort()
    assert ev[0][0]==0 and ev[-1][0]==1
    present=set();classes=defaultdict(int);old=None
    for val,m,b,i,sgn in ev:
        if old is not None:
            v0,m0,b0=old
            if val>v0:
                names=tuple(sorted(k for k,v in classes.items() if v>0))
                assert names
                A=(hi-lo)*((m-m0)*x+b-b0)
                assert A>0
                areas[names]+=A
                # Independent exact original-polytope intersection at interior target.
                assert names==direct_classes(x,(val+v0)/2),(x,(val+v0)/2,names)
                checks+=1
                cells.append((lo,hi,m0,b0,m,b,names,A))
        if sgn==1:present.add(i);classes[polys[i][0]]+=1
        else:present.remove(i);classes[polys[i][0]]-=1
        old=(val,m,b)
    assert not present and all(v==0 for v in classes.values())
assert sum(areas.values())==1
def mixed_base(names):
    return any(a.startswith('B') and b.startswith('B') and a!=b for a,b in names)
def same_base(names):
    return any(a.startswith('B') and a==b for a,b in names)
sigma=sum(v for k,v in areas.items() if not mixed_base(k))
assert sigma==F(53,576)
assert all(same_base(k) for k in areas if not mixed_base(k))
assert areas[(('B1','B1'),)]==F(1,144)
assert areas[(('B1','B1'),('B1','E1'))]==F(5,1152)
result={'source_region_areas':{k:str(v) for k,v in sorted(counts.items())},
        'source_polygons':len(regions),'positive_torus_sum_polygons':len(polys),
        'unique_edge_lines':len(unique),'x_slabs':len(xs)-1,'vertical_cells':len(cells),
        'independent_polygon_intersection_checks':checks,'no_mixed_base_area':str(sigma),
        'all_no_mixed_have_same_base':True,
        'partition':[{'classes':['+'.join(x) for x in k],'area':str(v)} for k,v in sorted(areas.items())]}
# Pinned sources contain exactly the state geometry and repair operator.
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-PhaseShear-DownwardRepair4-2026-12-26': '6cb70e72c2d1977921fb742e840c3396b7d38f5afca86804b3687bb4db0b5079', 'Dot-C07-WholeHoleSecondTriangle-2026-12-26': '5e89c49c2ee5823c8172087f2366200d4e6c61fc2f4804b756667a349890363d', 'Dot-C07-WholeHoleUnionInvariant-2026-12-26': '3d725a6a262e89e8cb3665fa1c5d5291ab825e77eb54039e06c98e30b97ee4e9'}
result['source_manifests']=pins
print(json.dumps(result,indent=2,sort_keys=True))
