from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json,math

def require(x,msg):
    if not x:raise ValueError(msg)
def I(x):return (F(x),F(x))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):return min(x*y for x in a for y in b),max(x*y for x in a for y in b)
def scale(a,b):return mul(a,I(b))
def minI(a,b):return min(a[0],b[0]),min(a[1],b[1])
def maxI(a,b):return max(a[0],b[0]),max(a[1],b[1])
def sq(a):return (F(0) if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2),max(a[0]**2,a[1]**2))
def write_json(obj):
    Path(__file__).with_name('results.json').write_bytes((json.dumps(obj,indent=2)+'\n').encode())
a=F(24576,4*9068); B=F(24576,2*10342); g=B-2*a; T=F(216)*B/24576
require((a,B,g,T)==(F(1536,2267),F(6144,5171),F(-1956864,11722657),F(54,5171)),'source constants')
y0=(F(1,3),F(1,3),F(5,12));h0=(F(-3,20),F(7,40))
def eval_box(row,high):
    w1,w2,c=row;x=sub(scale(w1,2),I(F(1,3)));u=scale(x,a)
    p=maxI(I(0),minI(sub(u,I(F(1,4))),scale(sub(I(T),scale(x,g)),F(1,2))))
    upper=minI(add(I(F(3,4)),p),add(I(F(1,2)),u)); seam=add(I(F(1,2)),p)
    w3=sub(I(F(3,2)),scale(c,2)) if high else c
    require(w1[0]>0 and w1[1]<F(1,2) and c[0]>=0 and c[1]<1,'chart raw coordinate')
    require(w2[0]>p[1] and w2[1]<upper[0] and ((w2[0]>seam[1]) if high else (w2[1]<seam[0])) and w3[0]>F(1,6) and w3[1]<F(1,2),'chart state inequalities')
    return add(add(sq(w1),sq(w2)),sq(w3))

def defect(Y,H):
    X=tuple(sub(y,t) for y,t in zip(Y,H));Z=tuple(add(y,t) for y,t in zip(Y,H))
    return sub(add(eval_box(X,False),eval_box(Z,True)),scale(eval_box(Y,False),2))
point=[defect(tuple(map(I,y0)),tuple(map(I,h0))+(I(t),)) for t in (F(1,10),F(7,40))]
require(point==[I(F(37,480)),I(F(-79,960))],'point defects')
ey=F(1,200);eh=F(1,1000)
Y=tuple((z-ey,z+ey) for z in y0); H12=tuple((z-eh,z+eh) for z in h0)
J=(F(1,10),F(7,40));allD=defect(Y,H12+(J,))
positive=defect(Y,H12+(I(J[0]),));negative=defect(Y,H12+(I(J[1]),))
require(positive[0]>F(1,50) and negative[1]<-F(1,50),'robust signs')
der=sub(add(scale(Y[2],6),scale(J,10)),I(6))
require(der[0]>-3 and der[1]<-1,'derivative bound')
mass_constant=(2*ey)**3*(2*eh)**2*F(2,3)
require(mass_constant==F(8,3*10**12),'small-ball coefficient')
# All source and retained cross-section widths are maxima/minima of listed affine lines.
lo,hi=F(-1,3),F(2,3)
def val(L,x):return L[0]*x+L[1]
P=[(F(0),F(0)),(a,F(-1,4)),(-g/2,T/2)]
def ext(L,c):return L[0],L[1]+c
lines=P+[ext(L,F(3,4)) for L in P]+[ext(L,F(1,2)) for L in P]+[(a,F(1,2))]
def integral(ell=None):
    Ls=lines[:]
    if ell is not None:Ls +=[ell,ext(ell,F(1,2))]
    cuts={lo,hi}
    for L,M in combinations(Ls,2):
        if L[0]!=M[0]:
            z=(M[1]-L[1])/(L[0]-M[0])
            if lo<z<hi:cuts.add(z)
    cut=sorted(cuts)
    out=F(0); rows=[]
    def width(z):
        u=a*z;p=max(0,min(u-F(1,4),(T-g*z)/2));U=min(F(3,4)+p,F(1,2)+u)
        if ell is not None:
            p0=max(p,val(ell,z));U=min(U,F(1,2)+p,F(1,2)+val(ell,z));p=p0
        return max(F(0),U-p)
    for x,y in zip(cut[0:],cut[1:]):
        w0,w1=width(x),width(y)
        # Independent exact midpoint linearity assertion on each rational cell.
        require(2*width((x+y)/2)==w0+w1,'affine cell')
        mass=(y-x)*(w0+w1)/12
        out+=mass
        rows.append(dict(left=str(x),right=str(y),left_width=str(w0),right_width=str(w1),volume=str(mass)))
    return out,rows
parent,pr=integral()
require(parent==F(64951463,668565504),'parent volume')
grid=[]
for slope in [F(i,100) for i in range(-10,81,2)]:
    for intercept in [F(i,1000) for i in range(-60,101,2)]:
        out,rows=integral((slope,intercept));grid.append((out,slope,intercept))
mu,l,b=max(grid)
require((mu,l,b)==(F(12358350540952086008017733,162455374423027378298880000),F(3,25),F(-2,125)),'finite grid winner')
fixed,rr=integral((l,b))
require(fixed==mu,'retained volume')
res=dict(source_constants=list(map(str,(a,B,g,T))),positive_defect=str(point[0][0]),negative_defect=str(point[1][0]),midpoint_box_radius=str(ey),step12_box_radius=str(eh),h3_interval=list(map(str,J)),positive_lower=str(positive[0]),negative_upper=str(negative[1]),derivative_interval=list(map(str,der)),unconditional_integral_small_ball_coefficient=str(mass_constant),parent_volume=str(parent),retained_volume=str(mu),retention=str(mu/parent),retained_affine_window=[str(l),str(b)],exact_grid_candidates=len(grid),parent_cells=pr,retained_cells=rr,scope='Exact rational witness and conservative measurable cover; tube/transfer and derivative proof in README; no new 4c bound or Lean claim')
write_json(res)
print('PASS',len(grid),'exact affine windows; robust chart box and signs; volume',mu)
