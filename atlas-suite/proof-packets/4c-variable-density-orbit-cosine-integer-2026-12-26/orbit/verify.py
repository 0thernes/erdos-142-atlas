from fractions import Fraction as F
from random import Random
from itertools import product
import json
rng=Random(142160)
controls=0;sharp=[]
for q in range(2,50):
 # Target cyclic Laplacian d_j=1 except last=-(q-1), solve first differences u_j=f_j-f_{j-1}.
 d=[1]*(q-1)+[-(q-1)];u=[0]
 for x in d[:-1]:u.append(u[-1]+x)
 avg=F(sum(u),q);u=[F(x)-avg for x in u]; assert sum(u)==0
 f=[F(0)]
 for x in u[1:]:f.append(f[-1]+x)
 assert [f[(j+1)%q]+f[(j-1)%q]-2*f[j] for j in range(q)]==d
 sharp.append(dict(q=q,active=q-1))
 for _ in range(40):
  k=rng.randrange(1,6);fs=[[rng.randrange(-8,9) for j in range(q)] for i in range(k)]
  ds=[[f[(j+1)%q]+f[(j-1)%q]-2*f[j] for j in range(q)] for f in fs];assert all(sum(z)==0 for z in ds)
  eps=rng.randrange(0,5);delta=(q-1)*eps+1
  A={j for j in range(q) if min(z[j] for z in ds)>=-eps and max(z[j] for z in ds)>=delta}
  assert len(A)<=q-1;controls+=1
print(json.dumps(dict(controls=controls,sharp=sharp),sort_keys=True,indent=2))
