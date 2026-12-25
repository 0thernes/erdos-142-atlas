from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json,hashlib,csv
P=Path(__file__).parent
import argparse
parser=argparse.ArgumentParser()
parser.add_argument("--catalogue",required=True,type=Path,help="Checkout of teorth/optimizationproblems at the pinned source revision")
args=parser.parse_args()
atlas=P.parents[3]
src=[atlas/"SCALE_COMPARISON.md",atlas/"lab"/"dflow17"/"DFlow17.lean",
     atlas/"lean"/"RothEscapeCascade.lean",args.catalogue/"constants"/"4c.md"]
pins={x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in src}
assert list(pins.values())==["11a9f4060e06fd7437867692de0139ce6d222ab8dce61e9be1bfdb5c20748639",
"8d3945a2e4b6742f95f213c4d300db060abb9ee809cfbd664cca7704bb7816ee",
"2df143972cdd40d940e134851f343d9d87be926108669f03eb9f4211ee105493",
"c3efc7d0e70a394df09da789640d1cd8760605240acdb6dfd6cb34cfb98f810b"]
def apmasks(k,D,n):
    return [sum(1<<(i+j*d) for j in range(k))
            for d in range(1,D+1) for i in range(max(0,n-(k-1)*d))]
def good(mask,aps):return all(mask&a!=a for a in aps)
def extremal(k,n):
    aps=apmasks(k,n,n)
    best=0;wit=0
    for mask in range(1<<n):
        if mask.bit_count()>best and good(mask,aps):
            best=mask.bit_count();wit=mask
    return best,wit
def beta(k,D):
    span=(k-1)*D
    aps=apmasks(k,D,span)
    valid=[s for s in range(1<<span) if good(s,aps)]
    idx={s:i for i,s in enumerate(valid)}
    end=[sum(1<<(span-j*d) for j in range(k)) for d in range(1,D+1)]
    edges=[]; out=[[] for _ in valid]
    for s in valid:
        for bit in (0,1):
            w=s+(bit<<span)
            if good(w,end):
                u,v=idx[s],idx[w>>1];edges.append((u,v,bit));out[u].append((v,bit))
    N=len(valid)
    # Valid-memory graph strongly connected: from every state append span zeros;
    # from zero append the bits of any valid state. Verify directed reachability.
    def reach(adj):
        S={0};q=[0]
        while q:
            for v in adj[q.pop()]:
                if v not in S:S.add(v);q.append(v)
        return S
    back=[[] for _ in valid]
    for u,v,b in edges:back[v].append(u)
    assert len(reach([[v for v,b in row] for row in out]))==len(reach(back))==N
    # Karp exact max-cycle-mean dynamic program (all vertices as start).
    # Independently certify final rational with a dual potential and tight cycle.
    dp=[[0]*N]
    for t in range(N):
        nxt=[-10**9]*N
        for u,v,b in edges:nxt[v]=max(nxt[v],dp[-1][u]+b)
        assert min(nxt)>=0
        dp.append(nxt)
    mean=max(min(F(dp[N][v]-dp[t][v],N-t) for t in range(N)) for v in range(N))
    p,q=mean.numerator,mean.denominator
    h=[0]*N
    for _ in range(N):
        change=False
        for u,v,b in edges:
            y=h[u]+q*b-p
            if y>h[v]:h[v]=y;change=True
        if not change:break
    assert all(h[v]>=h[u]+q*b-p for u,v,b in edges)
    # All tight edges have zero reduced weight. Any cycle gives exact primal.
    adj=[[] for _ in valid]
    for u,v,b in edges:
        if h[v]==h[u]+q*b-p:adj[u].append((v,b))
    mark=[0]*N; parent={};cycle=None
    def dfs(u):
        nonlocal cycle
        mark[u]=1
        for v,b in adj[u]:
            if mark[v]==0:
                parent[v]=(u,b)
                if dfs(v):return True
            elif mark[v]==1:
                rev=[b];z=u
                while z!=v:
                    z,b0=parent[z];rev.append(b0)
                cycle=rev[::-1];return True
        mark[u]=2;return False
    for u in range(N):
        if not mark[u] and dfs(u):break
    assert cycle and F(sum(cycle),len(cycle))==mean
    # Direct cyclic AP test independent from memory graph.
    assert not any(all(cycle[(i+j*d)%len(cycle)] for j in range(k)) for i in range(len(cycle)) for d in range(1,D+1))
    return mean,dict(k=k,D=D,states=N,edges=len(edges),beta=str(mean),
        period="".join(map(str,cycle)),dual_potential=h,valid_masks=valid)
rows=[];rat={}
for k,Dmax in [(3,6),(4,3),(5,2)]:
    for D in range(1,Dmax+1):
        b,rec=beta(k,D);rat[k,D]=b;rows.append(rec)
        print(k,D,b,rec["states"],flush=True)
# Compare separately to historical k3 values, no trust in them for proofs.
with (atlas/"lab"/"out"/"beta3.csv").open(encoding="utf-8-sig") as f:
    for row in csv.DictReader(f):
        D=int(row["D"])
        if (3,D) in rat:assert F(row["beta"])==rat[3,D]
cases=[];padding=0
for k,Dmax in [(3,6),(4,3),(5,2)]:
    for n in range(1,15):
        r,w=extremal(k,n)
        D=(n-1)//(k-1)
        if (k,D) in rat:
            b=rat[k,D]
            assert b<=F(r,n)<=(1+F(D,n))*b
            cases.append(dict(k=k,N=n,D=D,r=r,beta=str(b),delta=str(F(r,n))))
        for d in range(1,Dmax+1):
            b=rat[k,d]
            assert F(r,n+d)<=b
            # explicitly pad 3 blocks, verify every bounded AP.
            period=n+d;rep=sum(w<<(j*period) for j in range(3))
            assert good(rep,apmasks(k,d,3*period))
            padding+=1
out=dict(source_pins=pins,exact_beta_certificates=rows,allN_sandwich=cases,
         padded_word_controls=padding)
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
print("PASS exact sandwiches",len(cases),"padding",padding)
