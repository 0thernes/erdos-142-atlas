from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import json
P=Path(__file__).parent
def req(b,m):
    if not b:raise AssertionError(m)
def delta(x):return x[0]+x[2]-2*x[1]
def construct_delta(target,width):
    if target>=0:ans=(min(target,width-1),0,max(0,target-(width-1)))
    else:ans=tuple(width-1-v for v in construct_delta(-target,width))
    req(all(0<=v<width for v in ans) and delta(ans)==target,"delta");return ans
def digits(c,e,B,guard):
    if guard is None:return construct_delta(B*e-c,B)
    req(c==0,"guard carry")
    return tuple(guard+2*v for v in construct_delta(B*e//2,B//2))
def guard_alphabet(B,g):return tuple(range(B)) if g is None else tuple(range(g,B,2))
reach=0
for B in (4,6,8):
    for n in range(2,7):
        for bits in product((0,1),repeat=n):
            G=[i%2 if bits[i] else None for i in range(n)]
            free=[j for j in range(1,n) if G[j] is None]
            for v in product((-1,0,1),repeat=len(free)):
                c=[0]*(n+1)
                for j,t in zip(free,v):c[j]=t
                W=[digits(c[i],c[i+1],B,G[i]) for i in range(n)]
                req(all(c[i]+delta(w)==B*c[i+1] and all(a in guard_alphabet(B,G[i]) for a in w) for i,w in enumerate(W)),"carry edge")
                X,Y,Z=zip(*W);E=lambda w:sum(x*B**i for i,x in enumerate(w))
                req(E(X)+E(Z)==2*E(Y),"path AP");reach+=1
joint=[]
for B,n in ((4,5),(6,5),(4,6)):
    for mask in (0,1,0b10101,(1<<n)-1):
        G=[i%2 if mask>>i&1 else None for i in range(n)]
        g=sum(v is not None for v in G);free=[j for j in range(1,n) if G[j] is None];k=len(free)
        alpha={j:1<<t for t,j in enumerate(free)}
        for modular in (False,True):
            Q=(1<<k) if modular else None
            f=lambda x:x if Q is None else x%Q
            w=[0]
            for j in range(1,n):w.append(f(B*w[-1]-alpha.get(j,0)))
            alphas=[f(B*w[j-1]-w[j]) for j in free]
            req(len({f(sum(v*t for v,t in zip(alphas,b))) for b in product((0,1),repeat=k)})==2**k,"dissociation")
            i0,i1=0,n-1;F=[j for j in free if i0 not in (j-1,j) and i1 not in (j-1,j)]
            rem=[i for i in range(n) if i not in (i0,i1)]
            binary={f(sum(2*w[i]*b for i,b in zip(rem,t))) for t in product((0,1),repeat=len(rem))}
            doubled={f(sum(2*f(B*w[j-1]-w[j])*b for j,b in zip(F,t))) for t in product((0,1),repeat=len(F))}
            req(len(doubled)*2>=2**len(F) and len(binary)**2>=len(doubled),"actual binary checksum lower bound")
            pairs=sorted({x*x+y*y for x in guard_alphabet(B,G[i0]) for y in guard_alphabet(B,G[i1])})
            separated=[]
            for s in pairs:
                if not separated or s-separated[-1]>8*n:separated.append(s)
            labels=Counter((f(sum(a*b for a,b in zip(w,x))),sum(a*a for a in x)) for x in product(*(guard_alphabet(B,v) for v in G)))
            req(len(labels)>=len(binary)*len(separated),"joint labels")
            joint.append({"B":B,"d":n,"g":g,"free":k,"reserved_free":len(F),"modulus":Q,"actual_labels":len(labels),
                          "binary_checksum_labels":len(binary),"doubled_alpha_sums":len(doubled),
                          "separated_pair_scores":len(separated),"exact_lower":len(binary)*len(separated)})
construct=[]
for r in range(1,11):
    B=2**r;n=2*r+1;w=[0 if i%2==0 else 1<<(i//2) for i in range(n)]
    U={sum((1<<i)*a for i,a in enumerate(v)) for v in product((0,1),repeat=r)}
    req(U==set(range(B)),"binary powers")
    if r<=5:
        alphas=[B*w[i-1]-w[i] for i in range(1,n)]
        req(len({sum(a*b for a,b in zip(alphas,v)) for v in product((0,1),repeat=2*r)})==2**(2*r),"alternate dissociation")
    row={"r":r,"B":B,"d":n,"joint_label_upper":((B-1)**2+1)*(n*(B-1)**2+1)}
    if r<=2:
        G=defaultdict(list)
        for v in product(range(B),repeat=n):
            G[(sum(x*y for x,y in zip(v,w)),sum(x*x for x in v))].append(sum(x*B**i for i,x in enumerate(v)))
        A=max(G.values(),key=len);S=set(A)
        req(all((x+z)%2 or (x+z)//2 not in S for x,z in combinations(A,2)),"finite alternating selected fiber")
        row.update({"actual_max_fiber":len(A),"exact_joint_label_count":len(G),"selected_values":A})
    construct.append(row)
out={"scope":"Reachable carry-vector + actual score-label lower bound for dissociation-certified uniform pigeonhole; not a max fiber bound",
     "reachable_paths":reach,"joint_label_controls":joint,"alternating_full_box_constructive":construct}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({"paths":reach,"joint_controls":len(joint),"alternating":construct[:2]}))