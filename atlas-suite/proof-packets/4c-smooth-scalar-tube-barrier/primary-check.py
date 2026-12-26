from fractions import Fraction as Q
from itertools import product
import random,json,math
rng=random.Random(142)
def score(x):return x[0]+sum(y*y for y in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(x,v,sgn=1):return tuple(a+sgn*b for a,b in zip(x,v))
def bucket(x,D,o):return (x-o)//D
def same(x,v,D,o):
 z=[score(add(x,v,i))for i in (-1,0,1)]
 return len({bucket(y,D,o)for y in z})==1
# Exact fixed-center quadratic tube, scaled rational box controls:
# first coordinate O(Delta), other coordinates O(sqrt(Delta)).
tube=0
for d,m in product(range(1,7),range(1,9)):
 D=Q(1,4**m);r=Q(1,2**m);x=(Q(0),)*d;o=-D/2
 for a in product((-1,0,1),repeat=d):
  v=(a[0]*D/16,)+tuple(t*r/(8*max(1,d-1))for t in a[1:])
  assert same(x,v,D,o);tube+=1
# Sharp upper constraints for strict quadratic scores on noncritical chart:
# every actual same-bin AP has |v|^2 < Delta and |grad dot v|<Delta/2.
upper=0;positive=0
for d in range(1,7):
 for _ in range(4000):
  m=rng.randrange(1,6);D=Q(1,4**m);r=Q(1,2**m)
  x=tuple(Q(rng.randrange(-8,9),64)for _ in range(d))
  v=tuple(Q(rng.randrange(-16,17),16)*r for _ in range(d))
  o=Q(rng.randrange(0,16),16)*D
  grad=tuple(2*z+(i==0)for i,z in enumerate(x))
  y=[score(add(x,v,i))for i in (-1,0,1)]
  assert y[0]+y[2]-2*y[1]==2*dot(v,v)
  assert y[2]-y[0]==2*dot(grad,v);upper+=1
  if same(x,v,D,o):
   assert dot(v,v)<D and abs(dot(grad,v))<D/2;positive+=1
# Explicit projected-step cone in D>=2 for this quadratic. Set x_2 to
# cancel directional derivative when x_1=0, then move x_1 by at most Delta
# to a middle-half bin point. Rational sampling uses exact monotonic score
# so no numerical root or tolerance. All sampled v in fixed cone uniformly
# small radius, each offset tested.
cone=0
for d,m in product(range(2,7),range(2,8)):
 D=Q(1,4**m);r=Q(1,2**m)
 for _ in range(80):
  v2=Q(rng.choice([-4,-3,-2,-1,1,2,3,4]),64*d)*r
  v1=Q(rng.randrange(-4,5),16)*v2
  v=(v1,v2)+tuple(Q(rng.randrange(-4,5),64*d)*r for _ in range(d-2))
  x2=-v1/(2*v2);x=(Q(0),x2)+tuple(Q(0)for _ in range(d-2))
  grad=tuple(2*z+(i==0)for i,z in enumerate(x));assert dot(grad,v)==0 and abs(x2)<=Q(1,8)
  for o in (Q(0),D/7,D/2,6*D/7):
   found=False
   for j in range(-16,17):
    xx=(D*j/16,)+x[1:]
    z=score(xx);frac=(z-o)/D-bucket(z,D,o)
    if Q(1,4)<=frac<=Q(3,4):
     assert same(xx,v,D,o);found=True;break
   assert found;cone+=1
# Random bin offset formula: exact lengths of partition segments in [0,Delta].
offsets=0
for _ in range(5000):
 D=Q(rng.randrange(1,13),7);y=[Q(rng.randrange(-50,51),17)for _ in range(3)]
 cuts=sorted({Q(0),D,*[(a%D)for a in y]})
 length=sum(b-a for a,b in zip(cuts,cuts[1:])if len({bucket(t,D,(a+b)/2)for t in y})==1)
 assert length/D==max(Q(0),1-(max(y)-min(y))/D)
 offsets+=1
# D=1 affine f(x)=x: same-bin step interval from some center has exactly
# |v|<Delta/2 (any interior bin), so ratio to sqrt(Delta) tends to zero.
one_dim=[]
for m in range(1,12):
 D=Q(1,4**m);one_dim.append(str(D/Q(1,2**m)))
 assert D< Q(1,2**m)
# Exact arithmetic comparison D vs D+1, with model D~sqrt(S), no empirical fit.
overhead=0
for n in range(2,1000):
 S=n*n;D=n
 assert Q(2*S,D)-Q(2*S,D+1)==Q(2*n,n+1)<2
 overhead+=1
print(json.dumps(dict(fixed_center_tube_controls=tube,quadratic_identity_upper_controls=upper,same_bin_positives=positive,projected_cone_controls=cone,random_offset_exact_controls=offsets,one_dimensional_projection_to_sqrt_ratios=one_dim,model_dimension_overhead_controls=overhead,scope='Analytic fixed score/regular local chart and first-moment certificates only, no global 4c claim.'),indent=2,sort_keys=True))
