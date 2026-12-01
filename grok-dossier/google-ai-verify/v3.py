# SPDX-License-Identifier: Apache-2.0
import json, math, itertools
import numpy as np
from scipy.optimize import linprog
res={}
# 1 monotone-3AP-free permutation of [N] via recursive odd/even split
def perm(L):
    if len(L)<=2: return L
    return perm(L[0::2])+perm(L[1::2])
def has_mono(p):
    pos={v:i for i,v in enumerate(p)}
    n=len(p)
    for a in p:
        for c in p:
            if a<c and (a+c)%2==0:
                b=(a+c)//2
                i,j,k=pos[a],pos[b],pos[c]
                if min(i,k)<j<max(i,k): return (a,b,c)
    return None
res['perm_oddeven']={N:has_mono(perm(list(range(1,N+1)))) for N in (8,13,50,200,513)}
# 2 r3(Z_p) cyclic (nontrivial: a+c=2b mod p, distinct) and CRT product sizes
def r3_cyclic(p):
    best=[0]
    tri=[[] for _ in range(p)]
    for a in range(p):
        for c in range(a+1,p):
            for b in range(p):
                if (a+c-2*b)%p==0 and b not in (a,c):
                    z=max(a,b,c); x,y=sorted({a,b,c}-{z}); tri[z].append((x,y))
    def rec(i,cs,size):
        if size+(p-i)<=best[0]: return
        if i==p: best[0]=size; return
        if all(not(x in cs and y in cs) for x,y in tri[i]):
            cs.add(i); rec(i+1,cs,size+1); cs.discard(i)
        rec(i+1,cs,size)
    rec(0,set(),0); return best[0]
primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
rc={p:r3_cyclic(p) for p in primes}
res['r3_Zp']=rc
P=1; dens=1.0; rows=[]
for p in primes:
    P*=p; dens*=rc[p]/p
    size=P*dens  # count of n<=P
    rows.append({'p':p,'P':P,'size':size,'exponent_log_size_over_log_P':math.log(size)/math.log(P),'cantor_exponent':math.log(2)/math.log(3)})
res['crt']=rows
# 3 LP relaxation value r3_LP(N)
def lp(N):
    tri=[(a,(a+c)//2,c) for a in range(1,N+1) for c in range(a+2,N+1,2)]
    A=np.zeros((len(tri),N))
    for i,(a,b,c) in enumerate(tri): A[i,a-1]=A[i,b-1]=A[i,c-1]=1
    r=linprog(-np.ones(N),A_ub=A,b_ub=2*np.ones(len(tri)),bounds=[(0,1)]*N,method='highs')
    return -r.fun
res['lp']={N:(round(lp(N),4),round(2*N/3,4)) for N in (10,20,30,50,80)}
# 4 ripple: Behrend log-loss g(d)=d ln2 + 2 lnN/d, integer d vs continuous
rip=[]
for e in (10,30,100,1000,10000,100000):
    L=e*math.log(10)
    g=lambda d: d*math.log(2)+2*L/d
    dc=math.sqrt(2*L/math.log(2))
    gi=min(g(math.floor(dc)),g(math.ceil(dc)))
    worst=max(g(d) for d in (math.floor(dc),math.ceil(dc)))  # not used
    # max over N in the decade of the rounding loss: sample
    losses=[]
    for t in np.linspace(L,L*1.5,400):
        dc_=math.sqrt(2*t/math.log(2)); gg=lambda d: d*math.log(2)+2*t/d
        losses.append(min(gg(math.floor(dc_)),gg(math.ceil(dc_)))-gg(dc_))
    rip.append({'log10N':e,'max_round_loss_in_log':max(losses),'ratio_factor':math.exp(max(losses)),'1/sqrt(lnN)':1/math.sqrt(L)})
res['ripple']=rip
# 5 Klein-bottle check of palindromic N=30 and N=41 sets under distinct definition
def kb_viol(A,N):
    S=set(A)
    for a in A:
        for c in A:
            if a<c:
                s=2*N+2-(a+c)
                if s%2==0 and s//2 in S and s//2 not in (a,c): return (a,s//2,c)
    return None
res['kb_pal']={'N30':kb_viol([1,3,4,8,9,11,20,22,23,27,28,30],30),'N41':kb_viol([1,2,4,5,10,11,13,14,28,29,31,32,37,38,40,41],41)}
# 6 Cantor crossover numbers in natural-log normalisation
def cross(c):
    # solve N^(log3 2) = N exp(-c sqrt(lnN)) -> (1-log3 2) L = c sqrt(L) -> sqrt L = c/(1-a)
    a=math.log(2)/math.log(3); L=(c/(1-a))**2; return L/math.log(10)
res['crossover_log10N']={'Behrend_nat_2.3548':cross(2*math.sqrt(2*math.log(2))),'EHPS_nat_2.220':cross(2.220),'file_2.828_in_nat':cross(2*math.sqrt(2)),'file_2.667_in_nat':cross(2.667)}
# 7 10^4343 claims
L=10000; res['L1288']={'cantor_log10':4343*math.log(2)/math.log(3),'behrend_2.667_nat_log10':(L-2.667*100)/math.log(10)}
json.dump(res,open('v3.json','w'),indent=0,default=str)
for k,v in res.items(): print(k,v)
