from itertools import product,combinations
from collections import deque
from functools import lru_cache
from math import prod
from pathlib import Path
import json,random
def val(w,B):
    a=0
    for x,b in zip(w,B): a=a*b+x
    return a
def words(B): return product(*(range(b) for b in B))
def apfree(A):
    S=set(A)
    return all((a+c)%2 or (a+c)//2 not in S for a,c in combinations(S,2))
def dsafe(A,P,D):
    S=set(A)
    return all((x-j)%P not in S or (x+j)%P not in S for x in S for j in range(1,D+1))
@lru_cache(None)
def r3(n):
    best=0
    bad=[[(1<<a)|(1<<b) for b in range(c) if (a:=2*b-c)>=0] for c in range(n)]
    def go(k,mask,count):
        nonlocal best
        if count+n-k<=best:return
        if k==n:
            best=max(best,count);return
        if not any(mask&v==v for v in bad[k]):
            go(k+1,mask|(1<<k),count+1)
        go(k+1,mask,count)
    go(0,0,0);return best
def step(states,edges,d):
    return {v for u in states for label,v in edges.get(u,[]) if label==d}
def accepts(w,edges,I,F):
    cur=set(I)
    for k,d in enumerate(w):cur=step(cur,edges[k],d)
    return bool(cur&F)
def trim(edges,I,F):
    n=len(edges);R=[set(I)]
    for E in edges:R.append({v for u in R[-1] for _,v in E.get(u,[])})
    C=[set() for _ in range(n+1)];C[n]=set(F)
    for k in range(n-1,-1,-1):C[k]={u for u in edges[k] if any(v in C[k+1] for _,v in edges[k][u])}
    S=[R[k]&C[k] for k in range(n+1)]
    return [{u:[(d,v) for d,v in E.get(u,[]) if v in S[k+1]] for u in S[k]} for k,E in enumerate(edges)],S
def block_words(B,E,a,b,u,v):
    return {val(w,B[a:b]) for w in words(B[a:b]) if accepts(w,E[a:b],{u},{v})}
def make_trie(B,A,duplicate=False):
    E=[{} for _ in B];I={0};F=set();next_id=1;path_ids={():0}
    for w in words(B):
        if val(w,B) not in A:continue
        for k,d in enumerate(w):
            u=path_ids[w[:k]]
            if w[:k+1] not in path_ids:path_ids[w[:k+1]]=next_id;next_id+=1
            v=path_ids[w[:k+1]]
            if (d,v) not in E[k].setdefault(u,[]):E[k][u].append((d,v))
        F.add(path_ids[w])
    if duplicate:
        # Clone all internal/final states, and allow cross paths with same labels.
        # Distinct accepted language unchanged; path multiplicity can be huge.
        clone={u:u+next_id for u in range(1,next_id)}
        for k in range(len(B)):
            old=E[k];new={}
            for u,es in old.items():
                expanded=[(d,t) for d,v in es for t in [v,clone[v]]]
                new[u]=expanded
                if u in clone:new[clone[u]]=list(expanded)
            E[k]=new
        F|={clone[v] for v in F}
    return E,I,F
def partitions(n):
    for flags in product((0,1),repeat=n-1):
        yield [0]+[i+1 for i,f in enumerate(flags) if f]+[n]
rng=random.Random(142)
stats={'r3_exact':{},'accepted_word_replays':0,'trimmed_fibre_checks':0,'proper_fibre_checks':0,'block_product_checks':0,'cyclic_AP_controls':0,'carry_BFS_cases':0,'carry_BFS_witnesses':0,'minimum_length_controls':0,'nfa_duplicate_paths_control':0}
for n in range(2,25):stats['r3_exact'][str(n)]=r3(n)
for B in [(2,3,2),(2,2,2,3),(3,2,3)]:
    P=prod(B)
    for trial in range(5):
        # Random greedy globally safe sets.
        xs=list(range(P));rng.shuffle(xs);A=set()
        for x in xs:
            if apfree(A|{x}):A.add(x)
        E,I,F=make_trie(B,A,duplicate=bool(trial%2))
        empirical={val(w,B) for w in words(B) if accepts(w,E,I,F)}
        assert empirical==A
        stats['accepted_word_replays']+=len(list(words(B)))
        if trial%2:stats['nfa_duplicate_paths_control']+=1
        E,S=trim(E,I,F)
        for a in range(len(B)):
            for b in range(a+1,len(B)+1):
                Q=prod(B[a:b])
                for u in S[a]:
                    for v in S[b]:
                        W=block_words(B,E,a,b,u,v)
                        assert apfree(W) and len(W)<=r3(Q)
                        stats['trimmed_fibre_checks']+=1
                        stats['proper_fibre_checks']+=bool(W)
        for cuts in partitions(len(B)):
            bound=prod(len(S[b])*r3(prod(B[a:b])) for a,b in zip(cuts,cuts[1:]))
            assert len(A)<=bound
            stats['block_product_checks']+=1
# Period P>>D, with proper large-step APs, not globally AP-free.
B=(2,2,2,3);P=prod(B);D=2;A={x for x in range(P) if x%3 in (0,1)}
assert dsafe(A,P,D) and not apfree(A)
stats['cyclic_AP_controls']+=len(A)*D
E,I,F=make_trie(B,A,duplicate=True);E,S=trim(E,I,F)
for a in range(len(B)):
    if prod(B[a:])<=2*D+1:
        for b in range(a+1,len(B)+1):
            for u in S[a]:
                for v in S[b]:
                    assert apfree(block_words(B,E,a,b,u,v))
                    stats['trimmed_fibre_checks']+=1
# Homogeneous arbitrary automaton over LSD-first digits.
def carry_bfs(B,E,I,F):
    starts=[(x,y,z,0,False) for x,y,z in product(I,repeat=3)]
    pred={s:None for s in starts};q=deque(starts)
    while q:
        st=q.popleft();a,b,c,carry,flag=st
        if a in F and b in F and c in F and carry==0 and flag:
            digs=[]
            while pred[st] is not None:
                st,ds=pred[st];digs.append(ds)
            return list(reversed(digs)),len(pred)
        for (x,p),(y,r),(z,t) in product(E.get(a,[]),E.get(b,[]),E.get(c,[])):
            v=carry+x+z-2*y
            if v%B:continue
            cp=v//B;assert cp in (-1,0,1)
            nxt=(p,r,t,cp,flag or x!=z)
            if nxt not in pred:pred[nxt]=(st,(x,y,z));q.append(nxt)
    return None,len(pred)
def homogeneous_language(B,E,I,F,n):
    return {sum(d*B**i for i,d in enumerate(w)) for w in product(range(B),repeat=n) if accepts(w,[E]*n,I,F)}
fixtures=[
    (3,{0:[(0,0),(1,0)]},{0},{0}), # safe independent alphabet
    (3,{0:[(0,0),(1,1)],1:[(0,0)]},{0},{0,1}), # safe correlated alphabet
    (2,{0:[(0,0),(1,0)]},{0},{0}), # first AP length 2
    (3,{0:[(0,0),(1,0),(2,0)]},{0},{0}), # first AP length 1
]
for _ in range(40):
    B=rng.choice((2,3));s=rng.choice((2,3))
    E={u:[(d,v) for d in range(B) for v in range(s) if rng.random()<0.25] for u in range(s)}
    I={0};F={rng.randrange(s)}
    fixtures.append((B,E,I,F))
for B,E,I,F in fixtures:
    S=set(E)|I|F|{v for es in E.values() for _,v in es}
    witness,num=carry_bfs(B,E,I,F)
    assert num<=6*len(S)**3
    stats['carry_BFS_cases']+=1
    if witness is not None:
        vals=[sum(witness[j][k]*B**j for j in range(len(witness))) for k in range(3)]
        assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
        assert len(witness)<=6*len(S)**3-1
        for k in range(3):assert accepts([d[k] for d in witness],[E]*len(witness),I,F)
        stats['carry_BFS_witnesses']+=1
    # Brute-force equal-length interiors independently to length <=6.
    for n in range(1,min(6,len(witness) if witness else 6)+1):
        A=homogeneous_language(B,E,I,F,n)
        assert apfree(A)==(witness is None or n<len(witness))
        stats['minimum_length_controls']+=1
# Degenerate accepting path count counterexample: same word has 2 endpoints.
# A nondeterministic pair bound MUST NOT replace endpoint-word pairs by words.
E={0:[(0,1),(0,2)]}
assert len(E[0])==2 and len({d for d,_ in E[0]})==1
stats['nfa_multiplicity_negative_control']=1
assert apfree({0,1,4,5}) and not apfree({0,1,2,3})
stats['noncontiguous_digit_negative_control']=1
stats['one_state_binary_pattern_checks']=0
for n in range(1,11):
    mx=0
    for mask in range(1<<n):
        positions=[k for k in range(n) if mask>>k&1]
        A={sum(d<<k for d,k in zip(ds,positions)) for ds in product((0,1),repeat=len(positions))}
        safe=apfree(A)
        if safe:mx=max(mx,len(A))
        if mask&(mask<<1):assert not safe
        stats['one_state_binary_pattern_checks']+=1
    assert mx==2**((n+1)//2)
Path('result.json').write_text(json.dumps(stats,indent=2)+'\n',encoding='utf-8')
print(json.dumps(stats,indent=2))
print('EXACT REPLAY PASS')
