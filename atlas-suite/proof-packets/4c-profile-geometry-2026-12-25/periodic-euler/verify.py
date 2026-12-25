from collections import Counter,defaultdict
from itertools import product
from math import gcd
from pathlib import Path
import json,hashlib

W=("200121010201","201012102001","201210200101")
def require(b,msg):
    if not b: raise ValueError(msg)
def profiles(words,k,p):
    return [Counter((i%p,w[i:i+k]) for i in range(len(w)-k+1)) for w in words]
def direct(words,k,p,rule=True):
    require(len(set(map(len,words)))==1 and min(map(len,words))>=k,"length")
    x,y,z=(int(w,3) for w in words)
    require(x<y<z and x+z==2*y,"integer AP")
    require(len({w[:k-1] for w in words})==len({w[1-k:] for w in words})==1,"ends")
    counts=profiles(words,k,p)
    require(counts[0]==counts[1]==counts[2],"phase-specific profiles")
    if rule: require(all("11" not in w and "22" not in w for w in words),"digit rule")
    return len(counts[0])

# State=(carry,phase, per-channel tuple of at most k-1 least-significant
# digits in the order consumed); edge=(state, digit triple, next state).
def advance(s,d,k,p):
    c,phase,mem=s
    q=c+d[0]+d[2]-2*d[1]
    require(q%3==0 and q//3 in (-1,0,1),"carry")
    return (q//3,(phase+1)%p,tuple((a+(b,))[-(k-1):] for a,b in zip(mem,d)))
def start():return (0,0,((),(),()))
def from_words(words,k,p):
    s=start();f=Counter()
    for d in zip(*(map(int,w[::-1]) for w in words)):
        v=advance(s,d,k,p);f[(s,d,v)]+=1;s=v
    require(s[0]==0,"terminal carry")
    return f,s
def certify(f,s,t,k,p,rule=False):
    require(k>=2 and p>=1,"parameters")
    require(s==start() and t[0]==0 and len(set(t[2]))==1 and len(t[2][0])==k-1,"end/start constraints")
    deg=Counter();adj=defaultdict(set);C=[Counter() for _ in range(3)]
    nond=0
    for (a,d,b),n in f.items():
        require(type(n) is int and n>0,"positive integral multiplicity")
        require(a[0] in (-1,0,1) and 0<=a[1]<p and len(a[2])==len(d)==3 and len({len(m) for m in a[2]})==1 and all(len(m)<k and all(v in (0,1,2) for v in m) for m in a[2]) and all(v in (0,1,2) for v in d),"state/digit validity")
        require(advance(a,d,k,p)==b,"edge validity")
        require(len(a[2][0])==k-1 or len(set(d))==1,"common initial endpoint")
        if rule:require(all(not m or m[-1]!=v or v==0 for m,v in zip(a[2],d)),"adjacency rule")
        deg[a]+=n;deg[b]-=n;adj[a].add(b);adj[b].add(a)
        nond+=n*(len(set(d))>1)
        if len(a[2][0])==k-1:
            for j in range(3): C[j][((a[1]-k+1)%p,a[2][j]+(d[j],))]+=n
    require(C[0]==C[1]==C[2],"Parikh equality")
    require(nond>0,"nontrivial")
    desired=Counter();desired[s]+=1;desired[t]-=1
    require(all(deg[v]==desired[v] for v in set(deg)|set(desired)),"Euler degree balance")
    visited={s};stack=[s]
    while stack:
        for u in adj[stack.pop()]:
            if u not in visited:visited.add(u);stack.append(u)
    require(set(adj)<=visited,"disconnected support")
    # Hierholzer reconstruction consumes every positive multiplicity exactly.
    rem=f.copy();out=defaultdict(list)
    for e in f:out[e[0]].append(e)
    stack=[(s,None)];rev=[]
    while stack:
        v,_=stack[-1]
        while out[v] and rem[out[v][-1]]==0:out[v].pop()
        if out[v]:
            e=out[v][-1];rem[e]-=1;stack.append((e[2],e))
        else:
            _,e=stack.pop()
            if e is not None:rev.append(e)
    trail=list(reversed(rev));require(not any(rem.values()),"unused edges")
    require(trail[0][0]==s and trail[-1][2]==t and all(a[2]==b[0] for a,b in zip(trail,trail[1:])),"not a trail")
    words=tuple("".join(str(e[1][j]) for e in reversed(trail)) for j in range(3))
    # The flow proves ordered midpoint equality; sorted endpoints are optional.
    if int(words[0],3)>int(words[2],3):words=words[::-1]
    direct(words,k,p,rule=rule)
    return words
def disconnected(k,p):
    # Anchor actual trivial zero path. Each constant nontrivial loop visits
    # all phase states once, with signed carries +1 and -1.
    f,t=from_words(("0"*k,)*3,k,p)
    for d,c in [((0,0,2),1),((2,2,0),-1)]:
        for phase in range(p):
            a=(c,phase,tuple((v,)*(k-1) for v in d))
            b=advance(a,d,k,p)
            f[(a,d,b)]+=1
    return f,t
def check_fails(f,t,k,p,reason):
    try:certify(f,start(),t,k,p)
    except ValueError as e:require(str(e)==reason,("unexpected rejection",str(e),reason))
    else:raise RuntimeError("accepted invalid flow")
rows=[]
for p in range(1,65):
    pad=(1-len(W[0]))%p;B=tuple("0"*pad+w for w in W);L=len(B[0])
    require(gcd(L,p)==1,"period tune")
    words=tuple(w*p for w in B)
    n=direct(words,3,p)
    f,t=from_words(words,3,p)
    reconstructed=certify(f,start(),t,3,p,rule=True)
    direct(reconstructed,3,p,rule=False)
    # Reconstructed trail need not stay within rule unless rule also
    # constrains every edge; here original edges encode adjacency, so check it.
    direct(reconstructed,3,p)
    rows.append({"period":p,"padding":pad,"length":len(words[0]),"phase_gram_keys":n,
                 "positive_edges":len(f),"total_edges":sum(f.values())})
controls=0
for k,p in product(range(2,7),range(1,9)):
    f,t=disconnected(k,p)
    check_fails(f,t,k,p,"disconnected support");controls+=1
# One explicit period-two phase-sensitive counterexample is also retained.
p=2;example=tuple(("0"* ((1-len(W[0]))%p)+w)*p for w in W)
result={"periodic_witnesses":len(rows),"width":3,"rows":rows,
        "disconnected_controls":controls,"period_two_example":{"words":example,"integers":[int(w,3) for w in example]},
        "scope":"Exact finite carry and periodic-profile witnesses; not a universal 4c coefficient obstruction."}
Path(__file__).with_name("result.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({"periods":len(rows),"disconnected_controls":controls,"total_edges":sum(r["total_edges"] for r in rows),"largest_length":rows[-1]["length"]}))