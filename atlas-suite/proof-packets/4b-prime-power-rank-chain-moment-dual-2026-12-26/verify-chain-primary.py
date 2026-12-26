from math import prod,isqrt
from fractions import Fraction as Q
from itertools import product
from random import Random
import json
def square(n):return {j*j%n for j in range(n)}
def crt(x,m):
 B=prod(m);return sum(a*(B//p)*pow(B//p,-1,p)for a,p in zip(x,m))%B
# Canonical six source chains (witnesses from exact prior profile search).
P=[3,7,11,31,59,103]
C=[[0,1],[0,1,2],[0,1,4,5],[0,1,8,5,2,9,10],[0,1,20,29,27,21,46,49,36],[0,1,29,92,2,61,17,30,93,18,19]]
T=list(map(len,C));W=[14,8,9,8,5,3];u,v,L=187,250,47
for p,c in zip(P,C):assert all((b-a)%p in square(p)for i,a in enumerate(c)for b in c[i+1:])
# Chain partitions in actual modular prime-powers, fixed free words.
def chains(p,c,m):
    return [[sum(a*p**(2*j)+b*p**(2*j+1)for j,(a,b)in enumerate(zip(low,free)))for low in product(c,repeat=m)]for free in product(range(p),repeat=m)]
parts=0;pairs=0
for p,c,m in [(3,C[0],3),(3,C[0],4),(7,C[1],2),(11,C[2],2),(31,C[3],1),(59,C[4],1),(103,C[5],1)]:
 ch=chains(p,c,m);n=p**(2*m);qr=square(n)
 allv=[x for a in ch for x in a];assert len(allv)==len(set(allv))==p**m*len(c)**m
 for a in ch:
  # product() orders low words most-significant loop outside; j=0 least significant digit.
  # This matches graph edge direction because first differing coordinate index is lowest.
  for i,x in enumerate(a):
   for y in a[i+1:]:
    assert (y-x)%n in qr and (x-y)%n not in qr
    pairs+=1
 parts+=len(ch)
# Exact rational powered chain cover bound for every partition of 6, small m.
def partitions(xs):
 if not xs:yield [];return
 a,*r=xs
 for p in partitions(r):
  yield [{a},*p]
  for i in range(len(p)):
   yield [g|{a} if j==i else g for j,g in enumerate(p)]
ps=list(partitions(list(range(6))));assert len(ps)==203
count=0
for m in [(1,)*6,(1,2,1,2,1,2),(0,1,0,2,1,0),(3,1,2,2,1,1)]:
 # avoid enormous powers by checking exact one-component inequalities and combine integer algebra
 for gset in ps:
  for G in gset:
   active=[i for i in G if m[i]]
   if not active:continue
   B=prod(P[i]**(2*m[i])for i in active);Qcard=prod((P[i]*T[i])**m[i]for i in active)
   Tmax=max(T[i]**m[i]for i in active);wg=sum(W[i]for i in active)
   assert Qcard**(v*L)<=B**(u*L)*Tmax**(u*wg)
   count+=1
# Exact two-factor chain-cover optimum at f=1/2 via monotonically coupled uniform level path.
# Integrate a rational shared U over union of rank quantile breakpoints.
def level_path(m,n,t):
    ans=[]
    for k in range(m+n-1):
        l=max(0,k-(n-1));r=min(m-1,k)
        i=l+int((r-l+1)*t);ans.append((i,k-i))
    return ans
path_checks=0;coverage_checks=0;moment_checks=0
for m in range(1,11):
 for n in range(1,11):
    Ns=[min(m-1,k)-max(0,k-(n-1))+1 for k in range(m+n-1)]
    cuts=sorted(set([Q(0),Q(1)]+[Q(i,d)for d in Ns for i in range(1,d)]))
    cov={}
    for l,r in zip(cuts,cuts[1:]):
        path=level_path(m,n,(l+r)/2)
        assert all((c-a,d-b) in [(1,0),(0,1)]for (a,b),(c,d) in zip(path,path[1:]))
        for x in path:cov[x]=cov.get(x,Q(0))+r-l
        path_checks+=1
    for i,j in product(range(m),range(n)):
        assert cov[i,j]==Q(1,Ns[i+j]);coverage_checks+=1
    S=sum(t*t for t in Ns)
    widths={x:Q(Ns[sum(x)]**2,S) for x in cov}
    assert sum(Q(t*t,S)for t in Ns)==1
    # Half moment: each sqrt width is N_s/sqrt(S), so squared sum/S exact.
    assert sum(Ns[sum(x)]for x in cov)**2==S*S
    # dual sum 1/p_x equals S.
    assert sum(1/p for p in cov.values())==S
    moment_checks+=1
# Actual CRT example p3,p7: chain grid (2,3) rank sizes 1,2,2,1, multiplier 21.
# Assign rank spans N_s^2/(sum N_s^2). Check every directed modular edge.
p,q=3,7;ms=[9,49];base=prod(ms);qr=square(base)
A=[(a+p*b,i)for i,a in enumerate(C[0])for b in range(p)]
B=[(a+q*b,j)for j,a in enumerate(C[1])for b in range(q)]
ns=[1,2,2,1];weights=[x*x for x in ns];starts=[sum(weights[:i])for i in range(4)]
points=[(crt([a,b],ms),starts[i+j],weights[i+j])for (a,i),(b,j) in product(A,B)]
assert len(points)==len(set(x for x,a,w in points))==126
edge_checks=0
for x,a,w in points:
 for y,b,z in points:
  if x!=y and (y-x)%base in qr:
   assert a+w<=b;edge_checks+=1
assert sum(isqrt(w) for x,a,w in points)**2==21**2*10**2
# Exact comparison at half-power: improved moment squared=21^2*10,
# uniform rank squared=126^2/4; independent moment squared=21^2*6.
assert 21**2*10>126**2//4>21**2*6
print(json.dumps({'chain_parts':parts,'modular_chain_pairs':pairs,'six_prime_partitions':len(ps),'exact_group_weight_tests':count,
 'uniform_chain_quantile_paths':path_checks,'rank_coverage_checks':coverage_checks,'moment_dual_controls':moment_checks,
 'actual_CRT_example':{'modulus':base,'points':len(points),'directed_edges':edge_checks,'rank_width_numerators':weights,'denominator':10,'new_moment_squared':4410,'uniform_rank_moment_squared':3969,'independent_product_moment_squared':2646},'scope':'Finite replay of exact analytical chain-cover and two-factor moment theorems; no global 4b bound.'},indent=2))

