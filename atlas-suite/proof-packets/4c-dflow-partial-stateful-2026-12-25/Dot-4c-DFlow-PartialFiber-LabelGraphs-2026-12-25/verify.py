from functools import lru_cache
from itertools import product
from pathlib import Path
import json

def mis(adj,p):
    @lru_cache(None)
    def go(M):
        if not M:return 0
        u=max((i for i in range(p) if M>>i&1),key=lambda i:(adj[i]&M).bit_count())
        if not (adj[u]&M):return (1<<u)|go(M^(1<<u))
        v=go(M^(1<<u));w=(1<<u)|go(M&~((1<<u)|adj[u]))
        return max(v,w,key=int.bit_count)
    ans=go((1<<p)-1)
    return ans,go.cache_info().currsize

def parentmax(p,E):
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

cases=[];degree_checks=0;states=0;stepchecks=0;repeated_checks=0;hyperedge_checks=0
for p in (5,7,11,13,17,19):
    D=p-1;best=(0,None);full=0
    for a in range(1,p):
        f=[a*u*u%p for u in range(p)]
        E=set()
        for j in range(1,D+1):
            for u,b in product(range(p),repeat=2):
                x=u+p*((f[u]+b)%p);y=(x-j)%(p*p);z=(x+j)%(p*p)
                by=(y//p-f[y%p])%p;bz=(z//p-f[z%p])%p
                E.add((1<<b)|(1<<by)|(1<<bz));hyperedge_checks+=1
        M,n=parentmax(p,E);states+=n;full=max(full,M.bit_count()*p)
        # Independent cyclic proximity maximum degree proof control.
        for b in range(p):
            X=[u+p*((f[u]+b)%p) for u in range(p)]
            for d in (1,D//2,D,2*p):
                bound=2*(2*(2*d//p)+3)-1
                for u in range(p):
                    deg=sum(v!=u and min((X[v]-X[u])%(p*p),(X[u]-X[v])%(p*p))<=2*d for v in range(p))
                    assert deg<=bound;degree_checks+=1
        G={u+p*f[u] for u in range(p)}
        if any((x-j)%(p*p) in G and (x+j)%(p*p) in G for x in G for j in range(1,D+1)):continue
        for b in range(1,p):
            Bs=(0,b);A={u+p*((f[u]+bb)%p):(bb,u) for u in range(p) for bb in Bs}
            adj={bb:[0]*p for bb in Bs}
            for x,(bb,u) in A.items():
                for j in range(1,D+1):
                    y=(x-j)%(p*p);z=(x+j)%(p*p)
                    if y not in A or z not in A:continue
                    T=[A[y],(bb,u),A[z]]
                    rep=next(k for k in Bs if sum(q[0]==k for q in T)>=2)
                    U=[q[1] for q in T if q[0]==rep]
                    assert len(U)==2
                    i,jj=U;adj[rep][i]|=1<<jj;adj[rep][jj]|=1<<i
                    repeated_checks+=1
            masks={}
            for bb in Bs:
                M,n=mis(adj[bb],p);masks[bb]=M;states+=n
            Q={x for x,(bb,u) in A.items() if masks[bb]>>u&1}
            assert not any((x-j)%(p*p) in Q and (x+j)%(p*p) in Q for x in Q for j in range(1,D+1))
            stepchecks+=len(Q)*D
            if len(Q)>best[0]:best=(len(Q),dict(alpha=a,labels=Bs,occupied=sorted(Q),fiber_sizes=[m.bit_count() for m in masks.values()]))
    cases.append(dict(p=p,D=D,full_parent_optimum=full,partial_graph_optimum=best[0],witness=best[1]))
distinct_controls=0
for p in (5,7,11,13,17,19):
    for a in range(1,p):
        S={(-2*a*d*d)%p for d in range(1,(p-1)//3+1,2)}
        for B in ([0,1],list(range(min(p,5))),list(range(p))):
            repeated=sum((x+z-2*y)%p in S for x,y,z in product(B,repeat=3) if len({x,y,z})<3)
            assert repeated<=3*len(B)**2
            distinct_controls+=1
out=dict(distinct_repeat_count_controls=distinct_controls,status='PASS',exact_search_states=states,proximity_degree_checks=degree_checks,actual_parent_hyperedge_checks=hyperedge_checks,repeated_AP_edges=repeated_checks,independent_periodic_step_checks=stepchecks,cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
for c in cases:print(c['p'],c['full_parent_optimum'],c['partial_graph_optimum'])
