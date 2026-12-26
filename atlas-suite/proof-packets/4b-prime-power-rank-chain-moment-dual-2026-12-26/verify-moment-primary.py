from itertools import product
from math import isqrt
import json
def weighted_height(n,width):
 S=[i for i,w in enumerate(width)if w>0]
 QR={x*x%n for x in range(n)}
 edges={a:[b for b in S if b!=a and (b-a)%n in QR]for a in S}
 indeg={a:0 for a in S};H={a:width[a]for a in S}
 for a in S:
  for b in edges[a]:indeg[b]+=1
 q=[a for a in S if not indeg[a]];count=0
 while q:
  a=q.pop();count+=1
  for b in edges[a]:
   H[b]=max(H[b],H[a]+width[b]);indeg[b]-=1
   if not indeg[b]:q.append(b)
 return max(H.values(),default=0)if count==len(S)else None
# Each width vector is absent/positive at each residue; valid iff longest
# weighted directed path fits D, by earliest-start path potential.
out=[]
for p,k,T,D,choices in [(3,1,2,2,(0,1,2)),(3,2,2,2,(0,1,2)),(5,1,2,3,(0,1,2,3)),(7,1,3,3,(0,1,2,3))]:
 n=p**k;maxima=[0,0,0];feasible=0
 for v in product(choices,repeat=n):
  H=weighted_height(n,v)
  if H is None or H>D:continue
  feasible+=1
  vals=[sum(w>0 for w in v),sum(v),sum(w*w for w in v)]
  maxima=[max(a,b)for a,b in zip(maxima,vals)]
 q=p**(k//2);t=T**((k+1)//2)
 assert maxima==([q*t,q*D,q*D*D] if p%4==3 else [q*t,q*t*D,q*t*D*D])
 out.append({'p':p,'k':k,'D':D,'vectors':len(choices)**n,'feasible':feasible,'max_moments_0_1_2':maxima})
# Half-power exact integer sqrt numerator. D=8 gives balanced widths 4
# for 2 selected low residues of p=3, modulus 9; all chosen widths square.
p=3;k=2;n=9;D=8;choices=(0,1,4);maximum=0;feasible=0
for v in product(choices,repeat=n):
 H=weighted_height(n,v)
 if H is None or H>D:continue
 feasible+=1;maximum=max(maximum,sum(isqrt(w)for w in v))
assert maximum**2==3**2*2*D
print(json.dumps({'integer_moment_censuses':out,'half_moment':{'vectors':3**9,'feasible':feasible,'max_sqrt_width_sum':maximum,'square':maximum**2},'scope':'Full width-vector enumeration, direct modular graph and exact longest path, f=0,1,2 and restricted-square-width f=1/2; mathematical theorem covers all positive real widths.'},indent=2))
