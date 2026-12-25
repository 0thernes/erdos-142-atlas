from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import json

def edge(x,y,z):return (1<<x)|(1<<y)|(1<<z)
def best(p,E):
    E=sorted(E,key=lambda z:(z.bit_count(),z))
    @lru_cache(None)
    def go(M):
        e=next((e for e in E if M&e==e),0)
        if not e:return M
        opts=[]
        while e:
            bit=e&-e;e-=bit;opts.append(go(M^bit))
        return max(opts,key=int.bit_count)
    M=go((1<<p)-1)
    return M,go.cache_info().currsize
pair_checks=0;gauss_checks=0;edge_checks=0;witness_checks=0;states=0;cases=[]
for p in (3,5,7,11,13,17,19):
    Ds=sorted(set([p-1,2*p-1,(p*p-1)//2])); ans={D:dict(size=-1) for D in Ds}
    for a in range(1,p):
        f=[a*u*u%p for u in range(p)]
        for d in range(1,(p-1)//3+1,2):
            u=(p-d)//2
            assert 0<=u-d<u<u+d<p
            for b in range(p):
                v=(f[u]+b)%p;x=u+p*v
                t=(b-2*a*d*d)%p
                yy=x-d;zz=x+d
                assert (yy//p-f[yy%p])%p==t and (zz//p-f[zz%p])%p==b
                assert t!=b
                pair_checks+=1
        # Exact Gauss squared-magnitude correlation coefficients,
        # for nonzero quadratic coefficient and every linear coefficient.
        for t in range(p):
            vals=[(a*u*u+t*u)%p for u in range(p)]
            H=Counter((x-y)%p for x in vals for y in vals)
            assert H[0]==2*p-1 and all(H[j]==p-1 for j in range(1,p))
            gauss_checks+=1
        E=set()
        for j in range(1,max(Ds)+1):
            for u in range(p):
                for b in range(p):
                    x=u+p*((f[u]+b)%p)
                    y=(x-j)%(p*p);z=(x+j)%(p*p)
                    by=(y//p-f[y%p])%p;bz=(z//p-f[z%p])%p
                    E.add(edge(b,by,bz));edge_checks+=1
            if j in ans:
                M,n=best(p,E);states+=n
                B=[i for i in range(p) if M>>i&1]
                A={u+p*((f[u]+b)%p) for u in range(p) for b in B}
                assert not any((x-d)%(p*p) in A and (x+d)%(p*p) in A for x in A for d in range(1,j+1))
                witness_checks+=len(A)*j
                if len(B)>ans[j]['size']:ans[j]=dict(size=len(B),a=a,B=B)
        # Independent theoretical forbidden edge generator for full orbit.
        S0={(-2*a*d*d+c)%p for d in range(1,p) for c in (-1,0,1)}
        theory={edge(b,(b-d)%p,(b+d)%p) for b in range(p) for d in range(1,p)}
        theory|={edge(x,y,z) for x,y,z in product(range(p),repeat=3) if (x+z-2*y)%p in S0}
        assert E==theory
    cases.append(dict(p=p,cutoffs={str(D):ans[D] for D in Ds}))
out=dict(status='PASS',explicit_short_pair_AP_checks=pair_checks,complete_gauss_integer_correlations=gauss_checks,actual_edge_generation_checks=edge_checks,exact_max_search_states=states,independent_witness_step_checks=witness_checks,cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
for c in cases:print(c['p'],c['cutoffs'])
