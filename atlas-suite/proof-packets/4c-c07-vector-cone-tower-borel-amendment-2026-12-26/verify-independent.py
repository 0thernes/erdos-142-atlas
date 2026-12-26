from fractions import Fraction as Q
import json,hashlib,bisect,math
from itertools import combinations
from pathlib import Path
P=Path(__file__).resolve().parent;S=P
# Historical manifest hashes from exact independent original replay.
primary_pin='c6a06da9663e8a6b8ff7bd0e6ed887207142ae642c1a1d4e007c7fb87f916e0b'
transfer_pin='d899f095644f712a6ce08c608ea4f29bd4b1e763c16ef8add624d0dfaa29bbfe'
J=json.loads((S/'certificate.json').read_bytes());old=json.loads((S/'result.json').read_bytes())
L,U,M,u,ell=map(Q,J['parameters']); assert L<0<U and M==Q(-5107,20000)
n=J['N'];dx=(U-L)/(n-1);assert n==601
knots=[L+i*dx for i in range(n)];g=[Q(v,J['f_scale']) for v in J['f']];p=[ell*x+Q(a,J['p_offset_scale']) for x,a in zip(knots,J['p_nodes'])]
assert all(0<=v<=1 for v in g) and all(v>=ell*x for x,v in zip(knots,p))
def idx(x):return min(n-2,max(0,bisect.bisect_right(knots,x)-1))
def interp(v,x):
 i=idx(x);t=(x-knots[i])/dx;return (1-t)*v[i]+t*v[i+1]
# Independent interval integration directly over intersected grid cells, no source cumulative polynomial.
def integral(a,b):
 assert L<=a<=b<=U
 if a==b:return Q(0)
 i=idx(a);j=idx(b);tot=Q(0)
 for s in range(i,j+1):
  l=max(a,knots[s]);r=min(b,knots[s+1])
  if r>l:
   tot+=(r-l)*(interp(g,l)+interp(g,r))/2
 return tot
# Cache direct values to avoid recomputation at shared boundaries
from functools import lru_cache
@lru_cache(None)
def actual(x):
 q=interp(p,x);v=Q(1,2)+u*x
 # Child formulas xL=M*x+2(w-1/6), xH=-2*M*x-4(w-2/3).
 a=max(q,Q(-1,10),(L-M*x)/2+Q(1,6))
 b=min(q+Q(1,2),v,Q(9,10),(U-M*x)/2+Q(1,6))
 c=max(q+Q(1,2),Q(-1,10),(-2*M*x+Q(8,3)-U)/4)
 d=min(q+Q(3,4),v,Q(9,10),(-2*M*x+Q(8,3)-L)/4)
 y=lambda w:M*x+2*(w-Q(1,6))
 z=lambda w:-2*M*x-4*(w-Q(2,3))
 lo=integral(y(a),y(b))/2 if a<b else Q(0)
 hi=integral(z(d),z(c))/4 if c<d else Q(0)
 return lo+hi
# Affine function represented by values at parameter t=0,1 inside each original knot cell.
def at(f,t):return (1-t)*f[0]+t*f[1]
def sx(f,g):return (f[0]-g[0],f[1]-g[1])
def cross(f,g):
 d=sx(f,g)
 if d[0]!=d[1]:
  t=d[0]/(d[0]-d[1])
  if 0<t<1:return t
def aff(fn,k):return tuple(fn(x) for x in knots[k:k+2])
def minquad(vals):
 # q(t)=c+bt+atÂ² with normalized t in [0,1]
 l,m,r=vals;a=2*(l+r-2*m);b=r-l-a;v=min(l,r)
 t=-b/(2*a) if a else Q(0)
 if a>0 and 0<t<1:v=min(v,l+b*t+a*t*t)
 return v,(l,b,a)
rate=Q(J['lambda']);mutation=Q(580519,1000000)
count=bad=positive_cells=0;mins=[];control=0
for k,(x0,x1) in enumerate(zip(knots,knots[1:])):
 if g[k]==g[k+1]==0:
  assert actual(x0)>=0 and actual(x1)>=0;continue
 positive_cells+=1
 q=p[k:k+2];v=aff(lambda x:Q(1,2)+u*x,k)
 lo=[q,(Q(-1,10),)*2,aff(lambda x:(L-M*x)/2+Q(1,6),k)]
 hi=[tuple(z+Q(1,2) for z in q),v,(Q(9,10),)*2,aff(lambda x:(U-M*x)/2+Q(1,6),k)]
 hlo=[tuple(z+Q(1,2) for z in q),(Q(-1,10),)*2,aff(lambda x:(-2*M*x+Q(8,3)-U)/4,k)]
 hhi=[tuple(z+Q(3,4) for z in q),v,(Q(9,10),)*2,aff(lambda x:(-2*M*x+Q(8,3)-L)/4,k)]
 cuts={Q(0),Q(1)}
 for a,b in list(combinations(lo+hi,2))+list(combinations(hlo+hhi,2)):
  t=cross(a,b)
  if t is not None:cuts.add(t)
 cs=sorted(cuts)
 def x(t):return x0+dx*t
 for l,r in zip(cs,cs[1:]):
  m=(l+r)/2
  bounds=[]
  for b0,b1,mode in [(lo,hi,'L'),(hlo,hhi,'H')]:
   low=max(b0,key=lambda f:at(f,m));high=min(b1,key=lambda f:at(f,m))
   if at(low,m)>=at(high,m):continue
   for row in (low,high):
    if mode=='L':fn=lambda t: M*x(t)+2*(at(row,t)-Q(1,6))
    else:fn=lambda t:-2*M*x(t)-4*(at(row,t)-Q(2,3))
    a,b=fn(l),fn(r);assert L<=a<=U and L<=b<=U
    if a!=b:
     q0,q1=sorted((a,b))
     for node in knots[bisect.bisect_right(knots,q0):bisect.bisect_left(knots,q1)]:
      t=l+(node-a)*(r-l)/(b-a)
      assert l<t<r;bounds.append(t)
  ts=sorted({l,r,*bounds})
  for a,b in zip(ts,ts[1:]):
   points=[x(a),x((a+b)/2),x(b)]
   vals=[actual(y)-rate*interp(g,y) for y in points]
   v,(c,B,A)=minquad(vals)
   assert v>=0
   # extra independent one-third point validates the reconstructed quadratic.
   y=x(a+(b-a)/3)
   assert actual(y)-rate*interp(g,y)==c+B/3+A/9;control+=1
   vals=[actual(y)-mutation*interp(g,y) for y in points]
   bv,_=minquad(vals)
   if bv<0:bad+=1
   count+=1;mins.append(v)
assert count==1512 and positive_cells==504 and bad==1428 and min(mins)>0
assert str(min(mins))==old['min_positive_margin']
root=interp(g,Q(0));assert root==Q(old['root_f'])>0
assert rate<Q(580518528116805469013,10**21)<mutation
# Exact source-independent invariant finite controls: head constraints, negative gate and affine identities.
# v midpoint, endpoints share p and 3/4-window. Relative values chosen on rational grid.
neg=0;shift=Q(1,10)
for a in range(1,18):
 for b in range(1,18):
  w1,w3=Q(a,24),Q(b,24);v=(w1+w3+1)/2
  if not 0<v<Q(3,4):continue
  assert w1<Q(1,2) and w3<Q(1,2) and v>Q(1,2)
  for X in [Q(-1,3),Q(0),Q(1,4)]:
   xl=lambda w:M*X+2*(w-Q(1,6));xh=lambda w:-2*M*X-4*(w-Q(2,3))
   assert xl(w1)+xl(w3)+xh(v)==0
   # convex memory example F(X,w)=XÂ²+wÂ², Bh arbitrary cancels.
   assert X*X+w1*w1+X*X+w3*w3-2*(X*X+(v-Q(1,2))**2)>=0
   neg+=1
coef=2*math.sqrt(2*math.log2(1/float(rate)))
print(json.dumps({'status':'PASS_WITH_GENERIC_BOREL_AMENDMENT','primary_manifest':primary_pin,'transfer_manifest':transfer_pin,'exact_interpolated_subintervals':count,'extra_1_3_controls':control,'mutation_rejected':bad,'positive_cells':positive_cells,'zero_cells':600-positive_cells,'margin':str(min(mins)),'root_f':str(root),'negative_carry_identity_controls':neg,'lambda':str(rate),'coefficient_approx_diagnostic':coef,'scope':'Scalar certificate independently exact; vector family requires Borel F (or open-domain finite convex F). No new record or Lean.'},indent=2))