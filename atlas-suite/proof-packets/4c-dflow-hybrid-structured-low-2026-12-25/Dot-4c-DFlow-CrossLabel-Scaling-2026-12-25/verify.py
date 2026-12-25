from pathlib import Path
from collections import defaultdict
from random import Random
import json, math, heapq
import numpy as np
rng=Random(142);nr=np.random.default_rng(142)

def alpha_safe(p,D):
    # for p=1 mod4 choose -2alpha nonresidue, hence singleton graph
    # globally cap by the proven full-orbit criterion.
    Q={x*x%p for x in range(1,p)}
    for a in range(1,p):
        if (-2*a)%p not in Q:
            return a
    raise AssertionError

def make_parent(p,a,B,D):
    P=p*p;b=len(B)
    uu=np.tile(np.arange(p,dtype=np.int64),b)
    bb=np.repeat(np.array(B,dtype=np.int64),p)
    V=uu+p*((a*uu*uu+bb)%p)
    idx=np.full(P,-1,dtype=np.int64);idx[V]=np.arange(len(V))
    adj=[set() for _ in V];triples=[];repeated=0
    for d in range(1,D+1):
        Y=idx[(V-d)%P]; Z=idx[(V+d)%P]
        I=np.flatnonzero((Y>=0)&(Z>=0))
        T=np.stack((Y[I],I,Z[I]),axis=1);L=T//p
        eq01=L[:,0]==L[:,1];eq02=L[:,0]==L[:,2];eq12=L[:,1]==L[:,2]
        assert not np.any(eq01&eq02)
        for mask,i,j in ((eq01,0,1),(eq02,0,2),(eq12,1,2)):
            Pairs=T[mask][:,[i,j]]
            repeated+=len(Pairs)
            for u,v in Pairs.tolist():
                adj[u].add(v);adj[v].add(u)
        T=T[~(eq01|eq02|eq12)]
        if len(T):triples.append(T)
    T=np.concatenate(triples) if triples else np.empty((0,3),dtype=np.int64)
    groups=[]
    for k in range(b):
        cols=[]
        for u in sorted(range(k*p,(k+1)*p),key=lambda i:(-len(adj[i]),i)):
            c=next((c for c,X in enumerate(cols) if not adj[u].intersection(X)),None)
            if c is None:cols.append([u])
            else:cols[c].append(u)
        groups.append(cols)
    return V,T,groups,repeated

def solve_classes(F,b,C):
    if len(F)==0:return np.zeros(b,dtype=np.int64),0
    L=F//C;R=F%C
    inc=[np.flatnonzero(np.any(L==k,axis=1)) for k in range(b)]
    best=None;bestn=len(F)+1
    for restart in range(2):
        ass=nr.integers(0,C,size=b);bad=np.all(ass[L]==R,axis=1);n=int(bad.sum())
        steps=800 if len(F)<100000 else 300
        for tt in range(steps+1):
            if n<bestn:bestn=n;best=ass.copy()
            if not n:break
            e=int(nr.choice(np.flatnonzero(bad)))
            opts=[]
            for k in L[e]:
                ix=inc[k];old=int(bad[ix].sum());orig=ass[k]
                for c in range(C):
                    if c==orig:continue
                    ass[k]=c;new=int(np.all(ass[L[ix]]==R[ix],axis=1).sum())
                    opts.append((new-old,int(k),c))
                ass[k]=orig
            if rng.random()<0.08:delta,k,c=rng.choice(opts)
            else:
                m=min(t[0] for t in opts);delta,k,c=rng.choice([t for t in opts if t[0]==m])
            ass[k]=c;bad[inc[k]]=np.all(ass[L[inc[k]]]==R[inc[k]],axis=1);n+=delta
        if bestn==0:break
    assert int(np.all(best[L]==R,axis=1).sum())==bestn
    return best,bestn

def cover_vertices(p,V,T,selected,D):
    member=np.zeros(len(V),dtype=bool);member[list(selected)]=True
    active_T=T[np.all(member[T],axis=1)]
    inc=defaultdict(list)
    for e,row in enumerate(active_T.tolist()):
        for v in row:inc[v].append(e)
    degree={v:len(E) for v,E in inc.items()}
    heap=[(-d,v) for v,d in degree.items()];heapq.heapify(heap)
    active=np.ones(len(active_T),dtype=bool);removed=set()
    while heap:
        neg,v=heapq.heappop(heap)
        if v in removed or -neg!=degree[v]:continue
        if -neg==0:break
        removed.add(v)
        for e in inc[v]:
            if not active[e]:continue
            active[e]=False
            for w in active_T[e]:
                w=int(w);degree[w]-=1
                if w not in removed:heapq.heappush(heap,(-degree[w],w))
    assert not np.any(active)
    Q={int(V[v]) for v in selected if v not in removed}
    P=p*p
    assert not any((x-j)%P in Q and (x+j)%P in Q for x in Q for j in range(1,D+1))
    return dict(initial_vertices=len(selected),initial_AP_occurrences=len(active_T),deleted_vertices=len(removed),occupied=sorted(Q),density=len(Q)/P,finite_loss=math.log2(P/len(Q))/math.sqrt(math.log2(D)) if Q else None)

def asymmetric(p,B,V,T,groups,D):
    b=len(B);C=max(map(len,groups))
    look=np.full(len(V),-1,dtype=np.int64)
    sizes=np.zeros((b,C),dtype=np.int64)
    for k,G in enumerate(groups):
        for c,U in enumerate(G):look[U]=k*C+c;sizes[k,c]=len(U)
    F,W=np.unique(np.sort(look[T],axis=1),axis=0,return_counts=True) if len(T) else (np.empty((0,3),dtype=np.int64),np.empty(0,dtype=np.int64))
    L=F//C;R=F%C
    inc=[np.flatnonzero(np.any(L==k,axis=1)) for k in range(b)]
    ass=np.argmax(sizes,axis=1);bad=np.all(ass[L]==R,axis=1)
    n=int(W[bad].sum());occ=int(sizes[np.arange(b),ass].sum())
    best=ass.copy();obj=n-occ
    for tt in range(500):
        if not np.any(bad):break
        e=int(nr.choice(np.flatnonzero(bad)));opts=[]
        for k in L[e]:
            ix=inc[k];old=int(W[ix][bad[ix]].sum());orig=ass[k]
            for c in range(len(groups[k])):
                if c==orig:continue
                ass[k]=c;now=np.all(ass[L[ix]]==R[ix],axis=1)
                dN=int(W[ix][now].sum())-old;dO=int(sizes[k,c]-sizes[k,orig])
                opts.append((dN-dO,dN,dO,int(k),c))
            ass[k]=orig
        if not opts:break
        if rng.random()<.05:_,dN,dO,k,c=rng.choice(opts)
        else:
            mn=min(t[0] for t in opts);_,dN,dO,k,c=rng.choice([t for t in opts if t[0]==mn])
        ass[k]=c;bad[inc[k]]=np.all(ass[L[inc[k]]]==R[inc[k]],axis=1);n+=dN;occ+=dO
        if n-occ<obj:best=ass.copy();obj=n-occ
    sel={v for k,c in enumerate(best) for v in groups[k][int(c)]}
    out=cover_vertices(p,V,T,sel,D)
    out.update(C0=C,distinct_assignments=len(F),L=int(np.bincount((F//C).ravel(),minlength=b).max(initial=0)))
    return out

def make_choices(p,B,V,T,groups,C,D):
    b=len(B);C0=max(map(len,groups));s=p//(C+C0)
    if s<1:return None
    chunks=[]
    for G in groups:
        U=[]
        for X in G:
            X=X.copy();rng.shuffle(X)
            U.extend(tuple(X[i:i+s]) for i in range(0,len(X)-s+1,s))
        assert len(U)>=C;rng.shuffle(U);chunks.append(U[:C])
    look=np.full(len(V),-1,dtype=np.int64)
    for k,G in enumerate(chunks):
        for c,U in enumerate(G):look[list(U)]=k*C+c
    F=look[T];F=F[np.all(F>=0,axis=1)]
    F=np.unique(np.sort(F,axis=1),axis=0)
    L=int(np.bincount((F//C).ravel(),minlength=b).max(initial=0))
    ass,n=solve_classes(F,b,C)
    # Deterministic greedy discard-label cover of only violated class assignments.
    H=F[np.all(ass[F//C]==F%C,axis=1)]//C
    removed=set()
    while len(H):
        k=int(np.bincount(H.ravel(),minlength=b).argmax())
        removed.add(k);H=H[~np.any(H==k,axis=1)]
    Q={int(V[u]) for k,c in enumerate(ass) if k not in removed for u in chunks[k][int(c)]}
    # independent exact periodic membership check for every selected residue and every short step
    P=p*p
    assert not any((x-j)%P in Q and (x+j)%P in Q for x in Q for j in range(1,D+1))
    selected={v for k,c in enumerate(ass) for v in chunks[k][int(c)]}
    vertex_result=cover_vertices(p,V,T,selected,D)
    ld=math.log2(max(1,L))/math.sqrt(math.log2(D))
    ad=math.log2(p/b)/math.sqrt(math.log2(D))
    return dict(vertex_cover=vertex_result,C=C,C0=C0,s=s,E=len(F),L=L,a_D=ad,l_D=ld,lll_budget=ad+ld/3,lll_ok=(L==0 or math.e*(3*L-2)<=C**3),alteration_ok=2*len(F)<=b*C**3,best_assignment_conflicts=n,discarded_labels=len(removed),occupied=sorted(Q),density=len(Q)/P,finite_loss=math.log2(P/len(Q))/math.sqrt(math.log2(D)) if Q else None)

cases=[]
for p in (61,113,257):
    D=p-1;a=alpha_safe(p,D)
    for ex in (.5,1.0):
        b=max(3,round(p*2**(-ex*math.sqrt(math.log2(D)))))
        for kind in ('interval','random'):
            B=list(range(b)) if kind=='interval' else sorted(rng.sample(range(p),b))
            V,T,G,rep=make_parent(p,a,B,D)
            rows=[make_choices(p,B,V,T,G,C,D) for C in (2,3)]
            rows=[r for r in rows if r]
            asym=asymmetric(p,B,V,T,G,D)
            cases.append(dict(p=p,D=D,alpha=a,b=b,target_a=ex,B_kind=kind,B=B,distinct_AP_occurrences=len(T),repeated_AP_occurrences=rep,asymmetric=asym,rows=rows))
            for r in rows:print(p,b,kind,r['C'],r['E'],r['L'],r['best_assignment_conflicts'],r['discarded_labels'],len(r['occupied']),len(r['vertex_cover']['occupied']),len(asym['occupied']),flush=True)
out=dict(status='PASS',cases=cases,scope='bounded heuristic class-choice search, direct exact witness verification; no optimality or asymptotic claim')
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
