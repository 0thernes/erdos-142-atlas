from fractions import Fraction as F
from itertools import product,permutations
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
laws={0:[((0,0,0),F(1,4)),((0,2,2),F(1,4)),((1,1,2),F(1,2))],
      1:[((0,0,1),F(1,2)),((1,2,2),F(1,2))],
      2:[((2,2,2),F(1,4)),((0,0,2),F(1,4)),((0,1,1),F(1,2))],
      3:[((0,1,2),F(1))]}
for r,law in laws.items():
 assert sum(w for _,w in law)==1
 for a,w in law:assert sum(a)%4==r
 for i in range(3):assert sum(a.count(i)*w for a,w in law)==1
# Exact fine lattice samplings test target and per-coordinate joint marginals,
# for arbitrary rational targets not necessarily on fine grid.
fine_controls=0
for s in [F(i,37) for i in range(37)]:
 Q=7; fine=[F(3*i+1,3*Q) for i in range(Q)]
 hist=[{} for _ in range(3)]
 for t1,t2 in product(fine,repeat=2):
    t3=(4*s-t1-t2)%1; ts=(t1,t2,t3)
    c=4*s-sum(ts); assert c.denominator==1
    for coarse,weight in laws[int(c)%4]:
      perms=set(permutations(coarse));w=weight/len(perms)/Q**2
      for i in perms:
        rs=tuple((a+b)/4 for a,b in zip(i,ts))
        assert (sum(rs)-s)%1==0
        for j in range(3):
            key=(i[j],ts[j])
            hist[j][key]=hist[j].get(key,F(0))+w
        fine_controls+=1
 for h in hist:
    assert len(h)==3*Q and set(h.values())=={F(1,3*Q)}
# Physical lift phase exact over signs and sheets.
lift=0
for k in range(5):
 N=2**k;m=(-2)**k;b=F(1-m,6);bp=F(1,2)-2*b
 for U,W in product((F(1,7),F(5,13),F(9,10)),repeat=2):
    V=(F(1,2)-U-W)%1
    q=U+W+V-F(1,2);assert q.denominator==1
    marginal=[0]*(2*N)
    for j,l in product(range(N),repeat=2):
      x=(U-b+j)/m%1;z=(W-b+l)/m%1
      for h in range(2*N):
        y=(V-bp+h)/(-2*m)%1
        actual=(x+z-2*y)%1==0
        pred=(int(q)+j+l+h)%N==0
        assert actual==pred
        marginal[h]+=actual;lift+=1
    assert set(marginal)=={N}
# Exact three-row scalar witness (relative first-coordinate profiles).
cap=F(7,24)
def f(u):return min(cap,F(5,24)+u/4)
def g(v):return min(cap,F(1,3)-v/2)
scalar=0
for i in range(1,72):
 for j in range(1,72-i):
    u,w=F(i,144),F(j,144);v=(u+w)/2
    assert f(u)+f(w)+g(v)<=F(3,4)
    scalar+=1
def integ(fun,pts): return sum((v-u)*(fun(v)+fun(u))/2 for u,v in zip(pts,pts[1:]))
assert integ(f,[F(0),F(1,3),F(1,2)])+integ(g,[F(0),F(1,12),F(1,4)])==F(19,96)
r=F(580518528116805469012,10**21)
assert r**3<F(19,96) and F(19,96)**2<F(1,8)
# Archived exact predecessor fingerprints (validated privately).
# Portable replay does not open absent predecessor files.
pins={'Dot-C07-PhysicalSheetCrossFiber-2026-12-26': '281d42e8e6c35762b4fc4544ca0fff954a4ba7b15285940c252ff5d95f2f82a9', 'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1', 'Dot-C07-TwoRowCorrelatedCap-2026-12-26': '2aa42226b3e4f57e48ae133f6b0c48532f4f5691ed4d49fef0b4b424198a79df'}
print(json.dumps({'coarse_laws':4,'exact_fine_coupling_outcomes':fine_controls,'physical_lift_phase_controls':lift,'scalar_controls':scalar,'three_row_cap':'19/96','source_manifests':pins},indent=2,sort_keys=True))
