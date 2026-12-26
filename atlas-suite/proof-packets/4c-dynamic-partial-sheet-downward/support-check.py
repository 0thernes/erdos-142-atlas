from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
import json,random
# Independent exact support functions for affine-band pair-sum slices: no Minkowski vertex hull or polygon clip.
# Each source band (xlo,xhi,lo slope/intercept,hi slope/intercept) in physical real reps; wrap only final sums.
B=[(F(0),F(1,3),-F(1,2),F(2,3),F(1,2),F(5,6)),(F(1,3),F(1,2),-F(1,2),F(2,3),-F(1,2),F(7,6)),(F(1,2),F(19,36),F(0),-F(1,9),F(0),F(1,8)),(F(1,2),F(19,36),F(0),F(7,18),F(0),F(47,72)),(F(19,36),F(7,12),F(0),-F(1,8),F(0),F(1,8)),(F(19,36),F(7,12),F(0),F(3,8),F(0),F(5,8)),(F(7,12),F(3,4),F(1,2),-F(5,12),-F(1,2),F(5,12)),(F(7,12),F(3,4),F(1,2),F(1,12),-F(1,2),F(11,12))]
val=lambda line,x:line[0]*x+line[1]
for a,b,m,c,n,d in B:assert val((m,c),(a+b)/2)<val((n,d),(a+b)/2)
V=sum((b-a)*(val((n,d),(a+b)/2)-val((m,c),(a+b)/2))for a,b,m,c,n,d in B);assert V==F(7,24)
# On each x slab, pair feasibility u range is [max(a,x+kâˆ’B_hi),min(b,x+kâˆ’B_lo)].
# Lower/upper extrema of affine integrands occur at one chosen bound (constant sign slopes).
lines=[]
for i,(a,b,m,c,n,d) in enumerate(B):
 for e,f,p,q,r,s in B[i:]:
  for k in (0,1):
   X={max(F(0),a+e-k),min(F(1),b+f-k),a+f-k,b+e-k};X=sorted(set(x for x in X if 0<=x<=1))
   for lo,hi in zip(X,X[1:]):
    x=(lo+hi)/2;L=max((F(0),a),(F(1),F(k)-f),key=lambda z:val(z,x));U=min((F(0),b),(F(1),F(k)-e),key=lambda z:val(z,x))
    if val(L,x)>=val(U,x):continue
    v=L if m>=p else U;z=U if n>=r else L
    low=(p+(m-p)*v[0],p*k+c+q+(m-p)*v[1]);high=(r+(n-r)*z[0],r*k+d+s+(n-r)*z[1]);assert val(low,x)<val(high,x)
    for j in (-1,0,1):
     lowj=(low[0],low[1]-j);highj=(high[0],high[1]-j)
     # Clip actual summed interval to fundamental y representative, exact breakpoints.
     Z={lo,hi}
     for line in (lowj,highj):
      if line[0]:
       for y in (0,1):
        t=(y-line[1])/line[0]
        if lo<t<hi:Z.add(t)
     Z=sorted(Z)
     for aa,bb in zip(Z,Z[1:]):
      xx=(aa+bb)/2;ll=max(lowj,(F(0),F(0)),key=lambda z:val(z,xx));hh=min(highj,(F(0),F(1)),key=lambda z:val(z,xx))
      if val(ll,xx)<val(hh,xx):lines.append((aa,bb,ll,hh))
# Every affine endpoint switch is included; exact union coverage test at two interior points each slab.
X={F(0),F(1),F(1,2),F(7,12),F(43,72)}
for a,b,l,h in lines:X.update((a,b))
for (a,b,l,h),(c,d,e,f) in combinations(lines,2):
 for u,v in product((l,h),(e,f)):
  if u[0]==v[0]:continue
  x=(v[1]-u[1])/(u[0]-v[0])
  if max(a,c)<x<min(b,d):X.add(x)
# Compare expected boundary lines with actual endpoints across slabs as well.
for a,b,l,h in lines:
 for u,v in product((l,h),[(F(1,2),-F(7,24)),(-F(1,2),F(11,36)),(F(1,2),F(17,24))]):
  if u[0]==v[0]:continue
  x=(v[1]-u[1])/(u[0]-v[0])
  if a<x<b:X.add(x)
X=sorted(X)
def missing(x):
 I=sorted((val(l,x),val(h,x))for a,b,l,h in lines if a<x<b);M=[];last=F(0)
 for l,h in I:
  if l>last:M.append((last,l))
  last=max(last,h)
 if last<1:M.append((last,F(1)))
 return M
def expected(x):
 if not F(1,2)<x<F(43,72):return []
 r=x-F(1,2);lo=-F(1,24)+r/2;hi=F(1,18)-r/2
 return [(F(0),hi),(1+lo,F(1))]if lo<0 else [(lo,hi)]
area=F(0);checks=0
for a,b in zip(X,X[1:]):
 for x in ((2*a+b)/3,(a+2*b)/3):assert missing(x)==expected(x);checks+=1
 x=(a+b)/2;area+=(b-a)*sum(h-l for l,h in missing(x))
assert area==F(49,10368)
# Independent rational physical gate intervals. Use targeted roots in every region and endpoint orientation.
rng=random.Random(321);th=lambda u:F(2,3)-u/2;f=lambda u:min(F(1,2),F(1,6)+u)
def charts(v):
 if not 0<v<F(1,4) or v in (F(1,36),F(1,12)):return []
 if v<F(1,36):return [(0,0,F(1,4),F(28,45)),(1,0,F(7,36),F(28,45)),(0,1,F(28,45),F(13,18)),(1,1,F(28,45),F(13,18))]
 a,b=(F(1,4),F(3,4))if v<F(1,12)else(F(1,6)+v,F(5,6)-v);return [(j,0,a,b)for j in range(2)]
first=0;second=0;classes=Counter();same=0
for _ in range(10000):
 u,w=[F(rng.randrange(1,3601),14400)for i in range(2)];v=(u+w)/2
 for _,_,a,b in charts(v):
  target=(F(1,2)-b,F(1,2)-a)
  for j in (-1,0,1,2,3):
   assert max(th(u)+th(w),target[0]+j)>=min(th(u)+th(w)+f(u)+f(w),target[1]+j);first+=1
 for (j,la,a,b),(h,lb,c,d),(l,lc,e,g) in product(charts(u),charts(v),charts(w)):
  if (j+l)%2!=1:continue
  if not a+e-2*d< -1 <b+g-2*c:continue
  assert la==lb==lc;classes[(u<F(1,36),v<F(1,36),w<F(1,36))]+=1;same+=1
 for (j,la,a,b),(h,lb,c,d),(l,lc,e,g) in product(charts(u),charts(v),charts(w)):
  if la==lb==lc or (j+l)%2!=1:continue
  assert not a+e-2*d< -1 <b+g-2*c;second+=1
# Direct actual physical gate negative control, exact transforms, root translate and C inclusion.
u,v,w=F(1,100),F(7,200),F(3,50);x,y,z=F(1,5),F(73,100),F(13,50)
assert u+w==2*v and x+z-2*y==-1
assert all(any(j==jj and lab==0 and a<t<b for j,lab,a,b in charts(vv)) for vv,t,jj in [(u,x,1),(v,y,0),(w,z,0)])
lift=lambda U,j:(F(1,2)-U+j)/2%1
A0,B0,C0=lift(x,1),lift(y,0),lift(z,0);assert (A0+C0-2*B0)%1==0
contain=0
for j in range(1,1000):
 r=F(7*j,72000);u=F(4,9)-r;lo=F(4,9)+r/2;hi=F(13,24)-r/2;assert F(1,3)<u<F(1,2) and th(u)==lo<hi<th(u)+f(u) and hi<F(3,4);assert (F(1,2)-(F(1,2)+r+2*F(5,27)))%1==F(17,27)-r;contain+=1
volume=V*V+area/16;assert volume==F(14161,165888) and volume-F(131,1536)==F(13,165888);assert volume<F(580518528116805469012,10**21)**4
print(json.dumps({'source_affine_bands':len(B),'physical_support_affine_slices':len(lines),'independent_slice_slabs':len(X)-1,'two_point_shape_controls':checks,'exact_hole':str(area),'first_negative_interval_controls':first,'second_differing_label_controls':second,'same_label_negative_interval_examples':same,'same_label_negative_patterns':{str(k):v for k,v in classes.items()},'literal_negative_physical_second_points':[str(A0),str(B0),str(C0)],'reflected_C_containment_controls':contain,'V4':str(volume),'gain':str(volume-F(131,1536))},indent=2))
