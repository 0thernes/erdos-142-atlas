from pathlib import Path
from itertools import product
from collections import Counter
import math,json
controls=0;edges=0;roles=0;cases=[]
for p in (17,31,43,61,97):
  for a in (1,2):
    for b in (max(2,p//4),max(2,p//2),p):
      B=set(range(b));K=max(1,p//10)
      A={u+p*((a*u*u+v)%p):(u,v) for u,v in product(range(p),B)}
      actual=Counter()
      role=[Counter(),Counter(),Counter()]
      for x,(u,v) in A.items():
        for d in range(1,K+1):
          if d<=u<p-d and x-d in A and x+d in A:
            T=[A[x-d],(u,v),A[x+d]]
            assert len(set(y[0] for y in T))==3
            assert T[0][1]==(v+2*a*u*d-a*d*d)%p and T[2][1]==(v-2*a*u*d-a*d*d)%p
            for i,y in enumerate((x-d,x,x+d)):
              role[i][y]+=1;actual[y]+=1
            edges+=1
      for x,(u,v) in A.items():
        M=sum((v-a*d*d+2*a*u*d)%p in B and (v-a*d*d-2*a*u*d)%p in B for d in range(1,K+1))
        Eplus=sum((v-a*d*d-2*a*u*d)%p in B and (v-4*a*d*d-4*a*u*d)%p in B for d in range(1,K+1))
        Eminus=sum((v-a*d*d+2*a*u*d)%p in B and (v-4*a*d*d+4*a*u*d)%p in B for d in range(1,K+1))
        assert role[0][x]<=Eplus and role[1][x]<=M and role[2][x]<=Eminus
        assert actual[x]<=3*K
        controls+=1;roles+=3
      cases.append(dict(p=p,a=a,b=b,K=K,total_APs=sum(actual.values())//3,max_actual_degree=max(actual.values(),default=0)))
# Nonvacuous full B analytic parameters: G=1, delta=1, all role extensions equal K.
p=100000007;assert all(p%d for d in range(2,math.isqrt(p)+1));K=p//32
Rupper=2+p.bit_length();Hupper=(math.isqrt(p)+1)*Rupper
assert K>=8*Hupper and K>=Hupper and p>=48 and K>=192*Rupper
out=dict(status='PASS',vertex_controls=controls,role_extension_checks=roles,actual_no_wrap_AP_checks=edges,cases=cases,large_control=dict(p=p,K=K,Rupper=Rupper,Hupper=Hupper,G=1,delta=1,each_role_count=K))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
