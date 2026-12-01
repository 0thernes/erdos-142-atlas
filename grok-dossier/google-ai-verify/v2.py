# SPDX-License-Identifier: Apache-2.0
import itertools, json, math
from functools import lru_cache
def maxset(N, bad_triple_fn, triples=None):
    # generic max independent set in 3-uniform hypergraph via branch and bound (increasing order)
    # triples: list of (x,y,z) sorted; constraint: not all three in A
    T=[[] for _ in range(N+1)]  # for each max element z: list of (x,y) pairs with x<y<z
    for t in triples:
        x,y,z=sorted(t)
        if x==y or y==z: continue
        T[z].append((x,y))
    best=[0,[]]
    def rec(idx,curr,cs):
        if len(curr)+(N-idx+1)<=best[0]: return
        if idx>N:
            best[0]=len(curr); best[1]=list(curr); return
        ok=all(not(x in cs and y in cs) for x,y in T[idx])
        if ok:
            curr.append(idx); cs.add(idx); rec(idx+1,curr,cs); cs.discard(idx); curr.pop()
        rec(idx+1,curr,cs)
    rec(1,[],set()); return best[0],best[1]
def ap_triples(N):
    return [(a,(a+c)//2,c) for a in range(1,N+1) for c in range(a+2,N+1,2)]
res={}
# Klein bottle: a+c=2b OR (2N+2)-(a+c)=2b, distinct a,b,c
def kb_triples(N, allow_ac_equal=False):
    T=set(ap_triples(N))
    for a in range(1,N+1):
        for c in range(a if allow_ac_equal else a+1,N+1):
            s=2*N+2-(a+c)
            if s%2==0:
                b=s//2
                if 1<=b<=N and len({a,b,c})==(2 if a==c else 3) and b not in (a,c):
                    T.add(tuple(sorted((a,b,c))) if a!=c else None)
    T.discard(None)
    return [t for t in T if len(set(t))==3]
res['KB_distinct']={N:maxset(N,None,kb_triples(N))[0] for N in range(1,26)}
# with a=c allowed: the pair {a, N+1-a} forbidden -> 2-element constraint
def kb_pairs_max(N):
    tri=kb_triples(N)
    # add pair constraints a with b=N+1-a (a!=b): cannot both be in A
    best=[0]
    pairs={a:N+1-a for a in range(1,N+1) if N+1-a!=a}
    T=[[] for _ in range(N+1)]
    for t in tri:
        x,y,z=sorted(t); T[z].append((x,y))
    def rec(idx,curr,cs):
        if len(curr)+(N-idx+1)<=best[0]: return
        if idx>N: best[0]=len(curr); return
        ok=all(not(x in cs and y in cs) for x,y in T[idx]) and not (idx in pairs and pairs[idx] in cs)
        if ok:
            curr.append(idx); cs.add(idx); rec(idx+1,curr,cs); cs.discard(idx); curr.pop()
        rec(idx+1,curr,cs)
    rec(1,[],set()); return best[0]
res['KB_with_degenerate']={N:kb_pairs_max(N) for N in range(1,26)}
# check the file's twisted triple (10,14,20) at N=20
N=20; res['KB_10_14_20']={'2N+2-(10+14)':2*N+2-24,'2*10':20,'file_uses_2*22-24':44-24}
# Midpoint erosion
def erosion(N):
    A=set(range(1,N+1)); t=0
    while True:
        mids={(a+c)//2 for a in A for c in A if a<c and (a+c)%2==0 and (a+c)//2 in A}
        if not mids: return t,sorted(A)
        A-=mids; t+=1
res['erosion']={N:erosion(N) for N in (5,10,50,200)}
# Holographic: A 3AP-free, 1,N in A, and no b in A with b-d,b+d both not in A
def holo(N):
    best=[0,None]
    for r in range(N,1,-1):
        for comb in itertools.combinations(range(2,N),r-2):
            A={1,N,*comb}
            okk=True
            for b in A:
                for d in range(1,min(b-1,N-b)+1):
                    x,y=b-d,b+d
                    if (x in A and y in A) or (x not in A and y not in A): okk=False;break
                if not okk: break
            if okk: return r,sorted(A)
    return 2,[1,N]
res['holo']={N:holo(N) for N in range(3,19)}
# Parity-locked: forbid a+c=2b with a≡c≢b mod 2; balanced. Construction {n≡0,1 mod 4}
def altcheck(A):
    S=set(A)
    for a in A:
        for c in A:
            if a<c and (a+c)%2==0:
                b=(a+c)//2
                if b in S and b%2!=a%2: return (a,b,c)
    return None
for N in (40,400):
    A=[n for n in range(1,N+1) if n%4 in (0,1)]
    res.setdefault('alt',{})[N]={'size':len(A),'even':sum(1 for a in A if a%2==0),'odd':sum(1 for a in A if a%2),'violation':altcheck(A)}
# Twin: A Behrend-free in lower half, B = A + ceil(N/2)
def twincheck(A,B):
    SA,SB=set(A),set(B)
    for X,Y in ((A,SB),(B,SA)):
        for a in X:
            for c in X:
                if a<c and (a+c)%2==0 and (a+c)//2 in Y: return False
    return True
import subprocess
N=82; A=[1,2,4,5,10,11,13,14,28,29,31,32,37,38,40,41]; B=[a+41 for a in A]
res['twin_N82']={'size_each':16,'cross_ok':twincheck(A,B),'r3_41':16}
# Carryless: a xor c == 2b, distinct; construction [2^(n-1), 2^n)
def xor_check(A):
    S=set(A)
    for a in A:
        for c in A:
            if a<c and ((a^c)%2==0) and (a^c)//2 in S and (a^c)//2 not in (a,c): return (a,(a^c)//2,c)
    return None
for n in (6,10):
    A=list(range(2**(n-1),2**n))
    res.setdefault('xor_top_half',{})[2**n-1]={'size':len(A),'violation':xor_check(A)}
def xor_triples(N):
    T=[]
    for a in range(1,N+1):
        for c in range(a+1,N+1):
            x=a^c
            if x%2==0:
                b=x//2
                if 1<=b<=N and b not in (a,c): T.append((a,b,c))
    return T
res['xor_exact']={N:maxset(N,None,xor_triples(N))[0] for N in (8,16,24,32,40)}
# Braid: forbid APs with d>=2 only
def braid_triples(N): return [(a,a+d,a+2*d) for d in range(2,N) for a in range(1,N-2*d+1)]
res['braid_exact']={N:maxset(N,None,braid_triples(N)) for N in (10,20,30,40)}
json.dump(res,open('v2.json','w'),indent=0,default=str)
for k,v in res.items(): print(k,v)
