from functools import lru_cache
from itertools import product
from pathlib import Path
import math,json

def solve(n,E,cap=200000):
    E2={e for e in E if e.bit_count()==2}
    E3={e for e in E if e.bit_count()==3 and not any((e^(1<<i)) in E2 for i in range(n) if e>>i&1)}
    E=list(E2|E3);adj=[0]*n
    for e in E:
        for i in range(n):
            if e>>i&1:adj[i]|=e
    todo=(1<<n)-1;out=0;states=0
    while todo:
        seed=todo&-todo;comp=seed;front=seed
        while front:
            bit=front&-front;front-=bit;i=bit.bit_length()-1
            add=adj[i]&~comp;comp|=add;front|=add
        todo&=~comp
        F=sorted([e for e in E if e&comp],key=lambda e:(e.bit_count(),e))
        @lru_cache(None)
        def go(M):
            nonlocal states
            states+=1
            assert states<=cap
            e=next((e for e in F if M&e==e),0)
            if not e:return M
            opts=[]
            while e:
                bit=e&-e;e-=bit;opts.append(go(M^bit))
            return max(opts,key=int.bit_count)
        out|=go(comp)
    return out,states,len(E2),len(E3)

def edges(p,a,B,D):
    f=[a*u*u%p for u in range(p)]
    V=[u+p*((f[u]+bb)%p) for bb in B for u in range(p)]
    idx={v:i for i,v in enumerate(V)};E=set();triples=[]
    for x in V:
        for j in range(1,D+1):
            y=(x-j)%(p*p);z=(x+j)%(p*p)
            if y not in idx or z not in idx:continue
            ids=[idx[y],idx[x],idx[z]];labels=[i//p for i in ids]
            if len(set(labels))<3:
                rep=next(i for i in labels if labels.count(i)>=2)
                U=[i for i in ids if i//p==rep];assert len(U)==2
                E.add((1<<U[0])|(1<<U[1]))
            else:E.add(sum(1<<i for i in ids));triples.append(tuple(ids))
    return V,E,triples

def diagnostics(p,B,V,E,triples,D):
    b=len(B);adj=[set() for _ in V]
    for e in E:
        if e.bit_count()!=2:continue
        i,j=[z for z in range(len(V)) if e>>z&1]
        assert i//p==j//p
        adj[i].add(j);adj[j].add(i)
    groups=[]
    for k in range(b):
        cols=[]
        for u in sorted(range(k*p,(k+1)*p),key=lambda i:(-len(adj[i]),i)):
            c=next((c for c,X in enumerate(cols) if not adj[u].intersection(X)),None)
            if c is None:cols.append([u])
            else:cols[c].append(u)
        groups.append(cols)
    C0=max(map(len,groups));out=[]
    for C in (2,3,4,5):
        if C+C0>p:continue
        s=p//(C+C0);assert s
        chunks=[]
        for G in groups:
            U=[tuple(X[i:i+s]) for X in G for i in range(0,len(X)-s+1,s)]
            assert len(U)>=C;chunks.append(U[:C])
        lookup={v:(k,c) for k,G in enumerate(chunks) for c,U in enumerate(G) for v in U}
        F={tuple(sorted(lookup[i] for i in T)) for T in triples if all(i in lookup for i in T)}
        L=max((sum(any(k==kk for k,c in X) for X in F) for kk in range(b)),default=0)
        safe=[]
        for choices in product(range(C),repeat=b):
            if not any(all(choices[k]==c for k,c in X) for X in F):
                Q={V[v] for k,c in enumerate(choices) for v in chunks[k][c]}
                assert len(Q)==b*s
                assert not any((x-j)%(p*p) in Q and (x+j)%(p*p) in Q for x in Q for j in range(1,D+1))
                safe.append(choices)
        out.append(dict(C=C,C0=C0,s=s,distinct_assignments=len(F),L=L,safe_assignments=len(safe),total_assignments=C**b,lll_ok=(L==0 or math.e*(3*L-2)<=C**3),alteration_ok=2*len(F)<=b*C**3))
    return out

cases=[];states=0;checks=0;orders=0
for p,a,two in ((5,1,8),(7,4,12),(11,3,20),(13,4,25),(17,7,34),(19,1,36),(23,4,44)):
    D=p-1;G={u+p*(a*u*u%p) for u in range(p)}
    assert not any((x-j)%(p*p) in G and (x+j)%(p*p) in G for x in G for j in range(1,D+1))
    # Independently recompute best two-label benchmark over all safe-singleton alpha.
    two_max=0
    for aa in range(1,p):
        GG={u+p*(aa*u*u%p) for u in range(p)}
        if any((x-j)%(p*p) in GG and (x+j)%(p*p) in GG for x in GG for j in range(1,D+1)):continue
        for bb in range(1,p):
            V2,E2,T2=edges(p,aa,(0,bb),D)
            MM,ss,_,_=solve(2*p,E2);states+=ss
            Q2={x for i,x in enumerate(V2) if MM>>i&1}
            assert not any((x-j)%(p*p) in Q2 and (x+j)%(p*p) in Q2 for x in Q2 for j in range(1,D+1))
            checks+=len(Q2)*D
            two_max=max(two_max,len(Q2))
    assert two_max==two
    best=None
    for b in range(2,p):
        B=(0,1,b);V,E,T=edges(p,a,B,D)
        counts={}
        for ids in T:
            labels=tuple(B[i//p] for i in ids)
            counts[labels]=counts.get(labels,0)+1
            orders+=1
        assert all(v<=12 for v in counts.values())
        M,s,n2,n3=solve(3*p,E);states+=s
        Q={x for i,x in enumerate(V) if M>>i&1}
        assert not any((x-j)%(p*p) in Q and (x+j)%(p*p) in Q for x in Q for j in range(1,D+1));checks+=len(Q)*D
        if best is None or len(Q)>best['size']:best=dict(size=len(Q),B=B,occupied=sorted(Q),pair_constraints=n2,triple_constraints=n3)
    V,E,T=edges(p,a,best['B'],D)
    diag=diagnostics(p,best['B'],V,E,T,D)
    cases.append(dict(p=p,D=D,alpha=a,cases_completed=p-2,two_label_benchmark=two,best=best,chunk_diagnostics=diag))
# Scaling diagnostics for larger residual label counts with same fixed alpha.
scaling=[]
for p,a in ((13,4),(17,7),(19,1),(23,4)):
    D=p-1
    for b in (4,5,6,7):
        B=tuple(range(b))
        V,E,T=edges(p,a,B,D)
        diag=diagnostics(p,B,V,E,T,D)
        scaling.append(dict(p=p,alpha=a,label_count=b,distinct_AP_occurrences=len(T),chunk_diagnostics=diag))
out=dict(larger_label_diagnostics=scaling,status='PASS',exact_component_search_states=states,independent_periodic_step_checks=checks,ordered_distinct_AP_occurrences=orders,cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
for c in cases:print(c['p'],c['two_label_benchmark'],c['best']['size'],[(x['C'],x['L'],x['safe_assignments']) for x in c['chunk_diagnostics']])
