from fractions import Fraction as Q
from itertools import product
import json,random
def binval(x,d,o): return (x-o)//d
def mid(x,d,o):return o+(binval(x,d,o)+Q(1,2))*d
# Actual selected fixed bin, not just equality to some common bin.
nflat=ncircle=0
for k,off in product(range(2,10),range(19)):
 d=Q(1,4**k);r=Q(1,2**k);o=d*off/19
 # Flat level and varying normal gradient, including midpoint on either side of level.
 t=mid(Q(0),d,o)
 for i,j in product(range(-7,8),range(-3,4)):
  w=Q(i,40);a=Q(j,48)*d
  vals=[(t+s*a)*(1+s*w)for s in (-1,0,1)]
  assert all(binval(v,d,o)==binval(Q(0),d,o)for v in vals)
  assert abs(t*w)<=abs(t)*abs(w)
  nflat+=1
 # Fixed circle arc, true tangent and rational normal correction with controlled squared error.
 target=mid(Q(1),d,o)
 for j in range(-9,10):
  z=Q(j,32);x=(1-z*z)/(1+z*z),2*z/(1+z*z);u=(-x[1],x[0])
  alpha=1+(target-1)/2
  for m in (-3,-1,1,3):
   vv=tuple(m*r*y/32 for y in u)
   vals=[sum((alpha*a+s*b)**2 for a,b in zip(x,vv))for s in (-1,0,1)]
   assert all(binval(v,d,o)==binval(Q(1),d,o)for v in vals)
   ncircle+=1
# Exact independent AP index count and bin-offset identity with boundary cases.
idx=0
for N in range(1,80):
 v=sum(1 for d in range(1,N)for i in range(1,N+1)if i+2*d<=N)
 assert v==(N-1)**2//4;idx+=1
rng=random.Random(1024);offsets=0
for i in range(5000):
 d=Q(rng.randrange(1,14),11);scores=[Q(rng.randrange(-40,41),17)for j in range(3)]
 cuts=sorted({Q(0),d,*[v%d for v in scores]})
 num=sum(b-a for a,b in zip(cuts,cuts[1:])if len({binval(v,d,(a+b)/2)for v in scores})==1)
 assert num/d==max(Q(0),1-(max(scores)-min(scores))/d)
 offsets+=1
# Counterexample to freely varying rare-bin fixed-level uniformity. On U=(0,1)^D,
# F=x1; bin [-d+eps, eps) retains first interval length eps. Exact local
# projection volume eps*1^(D-1), eps=d^D, ratio d^(D/2) -> 0.
rare=[]
for D,m in product(range(2,9),range(1,10)):
 d=Q(1,4**m);eps=d**D;ratio=eps/Q(1,2**(m*D))
 assert 0<eps<d and ratio==Q(1,2**(m*D))
 rare.append((D,m,str(ratio)))
# Fixed affine score projection versus pair: selected complete bin eps=Delta;
# step product volume Delta; pair product measure Delta^2/2^D.
affine=[]
for D,m in product(range(1,9),range(1,10)):
 d=Q(1,4**m)
 proj=d;pair=d*d/2**D
 assert pair<proj
 affine.append((D,m,str(proj),str(pair)))
print(json.dumps({"flat_selected_bin_controls":nflat,"circle_selected_bin_controls":ncircle,"index_count_controls":idx,"random_offset_controls":offsets,"rare_varying_bin_counterexamples":len(rare),"affine_pair_vs_projection_controls":len(affine),"scope":"Fixed-score local regular chart; fixed selected regular level only. No global coefficient or actual independent-set bound."},indent=2))
