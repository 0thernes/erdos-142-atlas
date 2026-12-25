import json,itertools
from pathlib import Path
from collections import Counter
p=Path(__file__).parent
data=json.loads((p/'finite.json').read_text(encoding='utf8'))
counts=Counter(); results=[]
for row in data:
 q,n,order=row['q'],row['n'],[tuple(x) for x in row['order']]
 assert len(order)==len(set(order))==row['size']
 index={x:i for i,x in enumerate(order)}
 min_def=None
 for i,x in enumerate(order):
  for j,z in enumerate(order):
   if i==j:continue
   y=tuple((a+b)*pow(2,-1,q)%q for a,b in zip(x,z))
   if y not in index:continue
   k=index[y];assert max(i,j)>k
   de=(1<<i)+(1<<j)-2*(1<<k)
   assert de>0
   min_def=de if min_def is None else min(min_def,de)
   counts['strict_AP_defects']+=1
 # j=2 and j=3 exact largest score layer and AP-free replay when small
 layers=Counter((1<<i)+(1<<j) for i in range(len(order)) for j in range(len(order)))
 largest=max(layers.values())
 assert largest*(2*((1<<(len(order)-1))-1)+1)>=len(order)**2
 target=max(layers,key=layers.get)
 A={x+z for i,x in enumerate(order) for j,z in enumerate(order) if (1<<i)+(1<<j)==target}
 assert len(A)==largest
 for x,z in itertools.product(A,repeat=2):
  if x==z:continue
  y=tuple((a+b)*pow(2,-1,q)%q for a,b in zip(x,z))
  assert y not in A
  counts['cap_layer_checks']+=1
 results.append(dict(q=q,n=n,size=len(order),min_defect=min_def,largest_two_tensor_level=largest))
# Quotient projection counterexample.
A={(0,0),(0,1),(1,0),(2,1)}
for x,z in itertools.product(A,repeat=2):
 if x==z:continue
 y=tuple(2*(a+b)%3 for a,b in zip(x,z));assert y not in A
assert {x[0] for x in A}==set(range(3))
# Verify split quotient Z/15 -> Z/5 with kernel Z/3, arbitrary fiber shifts.
B=[0,1,2]; Fs={0:[0,1],1:[1,2],2:[2,0]}; L=1
f={b+5*k: (2*L+1)*(1<<i)+j for i,b in enumerate(B) for j,k in enumerate(Fs[b])}
for x,z in itertools.product(f,repeat=2):
 if x==z:continue
 y=8*(x+z)%15
 if y in f:
  assert f[x]+f[z]>2*f[y];counts['quotient_AP_checks']+=1
# Nonsplit quotient Z/9 -> Z/3 with kernel Z/3, no homomorphic section.
B=[0,1]; Fs={0:[0,1],1:[1,2]}; f={b+3*k:3*(1<<i)+j for i,b in enumerate(B) for j,k in enumerate(Fs[b])}
for x,z in itertools.product(f,repeat=2):
 if x==z:continue
 y=5*(x+z)%9
 if y in f:
  assert f[x]+f[z]>2*f[y];counts['nonsplit_quotient_AP_checks']+=1
res={'status':'PASS','witnesses':results,'checks':dict(counts)}
(p/'result.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res))
