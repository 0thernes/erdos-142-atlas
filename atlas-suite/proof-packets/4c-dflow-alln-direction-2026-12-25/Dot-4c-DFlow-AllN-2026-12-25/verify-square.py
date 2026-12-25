from fractions import Fraction as F
from pathlib import Path
import hashlib,json
from math import isqrt
P=Path(__file__).parent
import argparse
parser=argparse.ArgumentParser()
parser.add_argument("--catalogue",required=True,type=Path,help="Checkout of teorth/optimizationproblems at the pinned source revision")
args=parser.parse_args()
src=args.catalogue/"constants"/"4b.md"
sha=hashlib.sha256(src.read_bytes()).hexdigest()
assert sha=="354e5f19b4a8c494c720a8075c5533b9962ffaf4cae8326090bd75e91894b041"
def patterns(q,n):
    return [(1<<i)|(1<<(i+s*s)) for s in range(1,q+1) for i in range(max(0,n-s*s))]
def good(w,pats):return all(w&m!=m for m in pats)
def slope(q):
    D=q*q; p=patterns(q,D)
    A=[s for s in range(1<<D) if good(s,p)]
    ix={a:i for i,a in enumerate(A)}
    edges=[]; end=[(1<<D)|(1<<(D-s*s)) for s in range(1,q+1)]
    for a in A:
        for b in (0,1):
            w=a+(b<<D)
            if good(w,end):edges.append((ix[a],ix[w>>1],b))
    n=len(A);dp=[[0]*n]
    for _ in A:
        nxt=[-10**9]*n
        for u,v,b in edges:nxt[v]=max(nxt[v],dp[-1][u]+b)
        dp.append(nxt)
    mean=max(min(F(dp[n][v]-dp[t][v],n-t) for t in range(n)) for v in range(n))
    p,r=mean.numerator,mean.denominator
    h=[0]*n
    for _ in A:
        for u,v,b in edges:h[v]=max(h[v],h[u]+r*b-p)
    assert all(h[v]>=h[u]+r*b-p for u,v,b in edges)
    adj=[[] for _ in A]
    for u,v,b in edges:
        if h[v]==h[u]+r*b-p:adj[u].append((v,b))
    mark=[0]*n; parent={};cyc=None
    def dfs(u):
        nonlocal cyc
        mark[u]=1
        for v,b in adj[u]:
            if mark[v]==0:
                parent[v]=(u,b)
                if dfs(v):return True
            elif mark[v]==1:
                rev=[b];w=u
                while w!=v:
                    w,bb=parent[w];rev.append(bb)
                cyc=rev[::-1];return True
        mark[u]=2;return False
    for u in range(n):
        if mark[u]==0 and dfs(u):break
    assert cyc and F(sum(cyc),len(cyc))==mean
    assert all(not(cyc[i] and cyc[(i+s*s)%len(cyc)]) for i in range(len(cyc)) for s in range(1,q+1))
    return mean,dict(q=q,D=D,states=n,edges=len(edges),mean=str(mean),cycle=cyc,dual=h,valid=A)
rat={};rows=[]
for q in range(1,4):
    mean,rec=slope(q);rat[q]=mean;rows.append(rec);print("q",q,"sigma",mean,"states",rec["states"])
controls=[]
for N in range(2,15):
    q=isqrt(N-1)
    pats=patterns(q,N);best=0
    for a in range(1<<N):
        if a.bit_count()>best and good(a,pats):best=a.bit_count()
    d=F(best,N);s=rat[q];assert s<=d<=(1+F(q*q,N))*s
    controls.append(dict(N=N,q=q,r=best,sigma=str(s)))
out=dict(tao4b_sha256=sha,exact_square_slopes=rows,finite_sandwich_controls=controls)
(P/"square-result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
print("PASS finite",len(controls),"sha4b",sha)
