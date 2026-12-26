from fractions import Fraction as F
from itertools import product,combinations
import json
def clip(P,a,b,c):
    Q=[]
    if not P:return Q
    for A,B in zip(P,P[1:]+P[:1]):
        va=a*A[0]+b*A[1]-c;vb=a*B[0]+b*B[1]-c
        if va<=0:Q.append(A)
        if va*vb<0:
            t=va/(va-vb);Q.append(tuple(x+t*(y-x) for x,y in zip(A,B)))
    return Q
def hull(P):
    P=sorted(set(P))
    if len(P)<3:return []
    def cross(o,a,b):return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    def half(S):
        H=[]
        for x in S:
            while len(H)>1 and cross(H[-2],H[-1],x)<=0:H.pop()
            H.append(x)
        return H
    H=half(P)[:-1]+half(P[::-1])[:-1]
    return H if len(H)>=3 else []
def rectclip(P):
    for a,b,c in [(-1,0,0),(1,0,1),(0,-1,0),(0,1,1)]:P=clip(P,F(a),F(b),F(c))
    return hull(P)
def area(P):return abs(sum(a*d-b*c for (a,b),(c,d) in zip(P,P[1:]+P[:1])))/2 if len(P)>=3 else F(0)
def band(lo,hi,l,u,xoff=F(0)):
    return hull([(lo+xoff,l(lo)),(hi+xoff,l(hi)),(hi+xoff,u(hi)),(lo+xoff,u(lo))])
regions=[]
th=lambda u:F(2,3)-F(1,2)*u
f=lambda u:min(F(1,2),F(1,6)+u)
for lo,hi in [(F(0),F(1,3)),(F(1,3),F(1,2))]:
    regions.append(band(lo,hi,th,lambda u:th(u)+f(u)))
# Physical lifts of transformed bands; j=0/1 with distinct left-band lower bounds.
b,c,L,a=F(1,36),F(1,36),F(2,5),F(11,90)
R=F(1,2)-L
assert 0<b<F(1,12) and 0<c<=R and 0<=a<=F(1,4)
assert a>=L+c-F(1,3)+b and a<=L-F(1,6)-b and a<=L-F(1,4)-c
specs=[(F(0),b,lambda v,a=a,L=L,c=c:a+F(1,2)-L+c,lambda v,a=a,R=R:a+F(1,2)+R,0),(F(0),b,lambda v,a=a,L=L,c=c:a+F(1,2)-L-c,lambda v,a=a,R=R:a+F(1,2)+R,1)]
for lo,hi,alo,ahi in [(b,F(1,12),lambda v:F(1,4),lambda v:F(3,4)),(F(1,12),F(1,4),lambda v:F(1,6)+v,lambda v:F(5,6)-v)]:
    for j in (0,1):specs.append((lo,hi,alo,ahi,j))
for lo,hi,L,U,j in specs:
    Q=band(lo,hi,lambda v:(F(1,2)-U(v)+j)/2,lambda v:(F(1,2)-L(v)+j)/2,F(1,2))
    for shift in (0,1):
        R=rectclip([(x,y+shift) for x,y in Q])
        if area(R)>0:regions.append(R)
assert sum(map(area,regions))==F(7,24)
sums=[]
for i,P in enumerate(regions):
    for Q in regions[i:]:
        S=hull([(a+c,b+d) for a,b in P for c,d in Q])
        for k,l in product((0,1),repeat=2):
            R=rectclip([(x-k,y-l) for x,y in S])
            if area(R)>0:sums.append(R)
edges=[];xs={F(0),F(1)}
for i,P in enumerate(sums):
    for A,B in zip(P,P[1:]+P[:1]):
        xs.update((A[0],B[0]))
        if A[0]==B[0]:continue
        m=(B[1]-A[1])/(B[0]-A[0]);b=A[1]-m*A[0]
        edges.append((i,min(A[0],B[0]),max(A[0],B[0]),m,b))
unique=sorted(set((lo,hi,m,b) for _,lo,hi,m,b in edges))
for (lo,hi,m,b),(L,H,v,c) in combinations(unique,2):
    if m==v:continue
    x=(c-b)/(m-v)
    if max(lo,L)<x<min(hi,H):xs.add(x)
xs=sorted(xs)
def intervals(x):
    by={}
    for i,lo,hi,m,b in edges:
        if lo<x<hi:by.setdefault(i,[]).append(m*x+b)
    I=sorted((min(v),max(v)) for v in by.values())
    merged=[]
    for lo,hi in I:
        if not merged or lo>merged[-1][1]:merged.append([lo,hi])
        elif hi>merged[-1][1]:merged[-1][1]=hi
    return merged
gap=F(0);pieces=[]
for a,b in zip(xs,xs[1:]):
    x=(a+b)/2;U=intervals(x);missing=1-sum(hi-lo for lo,hi in U)
    if missing>0:
        gap+=missing*(b-a);pieces.append((str(a),str(b),str(missing)))

assert gap==F(49,10368)
# Compare exact affine complement at two rational points in every slab;
# include gap seam and every expected boundary/active edge crossing.
boundary_lines=[(F(1,2),F(43,72),F(1,2),-F(1,24)-F(1,4)),(F(1,2),F(43,72),-F(1,2),F(1,18)+F(1,4))]
more=set(xs)|{F(1,2),F(43,72),F(7,12)}
for lo,hi,m,d in boundary_lines:
    for Lh,Hh,v,t in unique:
        for shift in (-1,0,1):
            if m==v:continue
            x=(t-d-shift)/(m-v)
            if max(lo,Lh)<x<min(hi,Hh):more.add(x)
more=sorted(more)
def missing_intervals(x):
    I=intervals(x);out=[];z=F(0)
    for lo,hi in I:
        if lo>z:out.append((z,lo))
        z=hi
    if z<1:out.append((z,F(1)))
    return out
def expected(x):
    if not F(1,2)<x<F(43,72):return []
    r=x-F(1,2);lo=-F(1,24)+r/2;hi=F(1,18)-r/2
    if lo<0:return [(F(0),hi),(1+lo,F(1))]
    return [(lo,hi)]
shape=0
for a,b in zip(more,more[1:]):
    for x in ((2*a+b)/3,(a+2*b)/3):
        assert missing_intervals(x)==expected(x);shape+=1
# Physical transformed chart and exact interval orientation controls.
B=F(1,36);Q=F(1,12)
def high_charts(v):
    if not (0<v<F(1,4)) or v in (B,Q):return []
    if v<B:return [(0,0,F(1,4),F(28,45)),(1,0,F(7,36),F(28,45)),(0,1,F(28,45),F(13,18)),(1,1,F(28,45),F(13,18))]
    lo,hi=(F(1,4),F(3,4)) if v<Q else (F(1,6)+v,F(5,6)-v)
    return [(j,0,lo,hi) for j in (0,1)]
def overlap(A,B):return max(A[0],B[0])<min(A[1],B[1])
roots=[F(i,180) for i in range(1,90)]
highs=[v for v in roots if high_charts(v)]
first=second=0
for u,w in product(roots,repeat=2):
    v=(u+w)/2
    if not high_charts(v):continue
    L=(th(u)+th(w),th(u)+th(w)+f(u)+f(w))
    for j,h,a,b in high_charts(v):
        target=(F(1,2)-b,F(1,2)-a)
        for shift in range(-2,4):
            assert not overlap(L,(target[0]+shift,target[1]+shift));first+=1
for u,w in product(highs,repeat=2):
    v=(u+w)/2
    for (j,la,a,b),(h,lb,c,d),(l,lc,e,g) in product(high_charts(u),high_charts(v),high_charts(w)):
        if la==lb==lc or (j+l)%2!=1:continue
        assert not a+e-2*d < -1 < b+g-2*c
        second+=1
# Literal same-label negative carry.
u,v,w=F(1,100),F(7,200),F(3,50);x,y,z=F(1,5),F(73,100),F(13,50)
assert u+w==2*v and x+z-2*y==-1
assert all(any(j==jj and lab==0 and a<t<b for j,lab,a,b in high_charts(vv)) for vv,t,jj in [(u,x,1),(v,y,0),(w,z,0)])
lift=lambda U,j:(F(1,2)-U+j)/2%1
assert (lift(x,1)+lift(z,0)-2*lift(y,0))%1==0
for i in range(1,70):
    r=F(i,720)
    if r>=F(7,72):continue
    u=F(4,9)-r;lo=F(4,9)+r/2;hi=F(13,24)-r/2
    assert F(1,3)<u<F(1,2) and th(u)==lo<hi<th(u)+f(u)
V=F(7,24)**2+gap/16
assert V==F(14161,165888) and V-F(131,1536)==F(13,165888)
assert V<F(580518528116805469012,10**21)**4
print(json.dumps({'source_regions':len(regions),'sum_polygons':len(sums),'slabs':len(xs)-1,'whole_hole':str(gap),'shape_controls':shape,'hole_slabs':pieces,'source_volume':'7/24','first_gate_interval_controls':first,'second_gate_interval_controls':second,'same_label_negative_control':'caught','repaired_volume':str(V),'gain_over_prior':'13/165888'},sort_keys=True))
