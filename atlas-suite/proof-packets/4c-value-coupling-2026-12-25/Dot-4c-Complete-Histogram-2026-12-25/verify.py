from itertools import combinations,product
from collections import Counter
from pathlib import Path
from math import factorial,prod
import json,numpy as np,random
P=Path(__file__).parent
D=json.loads((P/"shells.json").read_text());B=D["base"];M=B**D["block_width"];S={int(k):sorted(v) for k,v in D["shells"].items()};L=sorted(S)
def req(b,m):
    if not b:raise AssertionError(m)
def digits(x):
    a=[]
    for _ in range(6):x,r=divmod(x,B);a.append(r)
    req(x==0,"digit range");return a
capchecks=0
for score,A in S.items():
    req(len(A)==len(set(A)) and all(0<=x<M and sum(v*v for v in digits(x))==score for x in A),"shell")
    V=np.array(A,dtype=np.int64);n=len(V)
    for y in V:
        z=(2*y-V)%M;k=np.searchsorted(V,z);i=np.flatnonzero(k<n)
        req(not np.any((V[k[i]]==z[i])&(V[i]!=y)),"cyclic AP")
    capchecks+=n*(n-1)
pairs={}
for a,b in combinations(L,2):
    score=dict.fromkeys(S[a],0);score.update(dict.fromkeys(S[b],1));A=sorted(score);W={}
    found=None
    for i,x in enumerate(A):
        for y in A[i+1:]:
            z=2*y-x
            if z not in score:continue
            q=(score[x],score[y],score[z])
            if q in ((0,0,0),(1,1,1)):continue
            W.setdefault(q,(x,y,z));W.setdefault(q[::-1],(z,y,x))
            qc=tuple(1-v for v in q)
            if qc in W:found=(W[q],W[qc]);break
        if found:break
    req(found is not None,"complementary AP witness")
    w0,w1=found
    req(all(x+z==2*y and x!=z for x,y,z in found),"block AP")
    req(all({score[x],score[y]}=={0,1} for x,y in zip(w0,w1)),"complementary labels")
    pairs[(a,b)]=found
def compose(n):
    if n==0:yield ();return
    for x in product(range(n+1),repeat=5):
        s=sum(x)
        if s<=n:yield x+(n-s,)
# Efficient weak compositions instead of product for n>6.
def comp(n,k):
    if k==1:yield (n,);return
    for x in range(n+1):
        for r in comp(n-x,k-1):yield (x,)+r
def integer(w):return sum(x*M**i for i,x in enumerate(w))
lookup={a:i for i,s in enumerate(L) for a in S[s]}
def make_hist_ap(phase_counts,n,p):
    # Each phase must have the right number of positions. Pick one mixed
    # phase, then put complementary two-block APs in two of its positions.
    positions=[list(range(r,n,p)) for r in range(p)]
    req(all(sum(phase_counts[r])==len(positions[r]) for r in range(p)),"phase sizes")
    r=next(r for r in range(p) if sum(v>0 for v in phase_counts[r])>=2)
    i,j=[j for j,c in enumerate(phase_counts[r]) if c][:2]
    w0,w1=pairs[(L[i],L[j])]
    words=[[None]*n for _ in range(3)]
    for pos,w in zip(positions[r][:2],(w0,w1)):
        for ch,v in enumerate(w):words[ch][pos]=v
    for t in range(p):
        counts=list(phase_counts[t]);ps=positions[t]
        if t==r:counts[i]-=1;counts[j]-=1;ps=ps[2:]
        fill=[S[s][0] for s,c in zip(L,counts) for _ in range(c)]
        req(len(fill)==len(ps),"pad count")
        for pos,v in zip(ps,fill):
            for ch in range(3):words[ch][pos]=v
    A=[integer(w) for w in words]
    req(A[0]+A[2]==2*A[1] and A[0]!=A[2],"padded AP")
    for w in words:
        for r,ps in enumerate(positions):
            got=Counter(lookup[w[p]] for p in ps)
            req(tuple(got[i] for i in range(6))==tuple(phase_counts[r]),"histogram")
    return A
# Reuse precomputed lookup for finite regression: independent histogram check.
histchecks=0;scorechecks=0
for n in range(2,11):
    for c in comp(n,6):
        if sum(x>0 for x in c)<2:continue
        make_hist_ap([c],n,1);histchecks+=1
    for t in range(1,5*n):
        q,r=divmod(t,5);c=[0]*6;c[5]=q
        if r:c[r]=1
        c[0]=n-q-(r>0)
        req(sum(c)==n and sum(j*v for j,v in enumerate(c))==t and sum(x>0 for x in c)>=2,"mixed score composition")
        make_hist_ap([c],n,1);scorechecks+=1
# Arbitrary-period phase histograms, not just consecutive witness blocks.
rng=random.Random(355);phasechecks=0
for n in range(2,25):
    for p in range(1,9):
        for _ in range(3):
            c=[Counter(rng.randrange(6) for i in range(r,n,p)) for r in range(p)]
            c=[tuple(x[i] for i in range(6)) for x in c]
            if any(sum(x>0 for x in v)>=2 for v in c):make_hist_ap(c,n,p);phasechecks+=1
# Exact multinomial count independent tiny abstract reference, no AP claim.
toychecks=0
for n in range(1,4):
    sizes=[1,2,3,1,2,1];labels=[(i,j) for i,s in enumerate(sizes) for j in range(s)]
    Q=Counter(tuple(Counter(a[0] for a in w)[i] for i in range(6)) for w in product(labels,repeat=n))
    for h,N in Q.items():
        f=factorial(n)//prod(factorial(x) for x in h)*prod(s**x for s,x in zip(sizes,h))
        req(f==N,"count");toychecks+=1
out={"scope":"Exact complete histogram and total-score fiber classification for six fixed B15 cyclic caps only",
     "base":B,"block_modulus":M,"shell_sizes":{s:len(A) for s,A in S.items()},"cyclic_ordered_pair_checks":capchecks,
     "complementary_pair_witnesses":[{"shells":k,"blocks":v,"two_block_AP":[integer(w) for w in zip(*v)]} for k,v in pairs.items()],
     "padded_complete_histogram_checks":histchecks,"mixed_total_score_checks":scorechecks,"random_phase_checks":phasechecks,
     "multinomial_toy_checks":toychecks,"max_clean_complete_histogram":"4406^n","max_clean_complete_total_score":"4406^n"}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({k:v for k,v in out.items() if k!="complementary_pair_witnesses"}))