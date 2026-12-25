from pathlib import Path
from collections import Counter
from math import isqrt
from decimal import Decimal,localcontext
import json
P=Path(__file__).parent
def req(b,m):
    if not b:raise AssertionError(m)
def c_bound(B):
    T=4*(B-1)**2
    return 32*(B-1)**2*(1+(T-1).bit_length())
# Independent exact signed r2 and r4 via direct square pair counts and
# convolution, compared with Jacobi's divisor sieve up to 4096.
T=4096;R2=Counter(x*x+y*y for x in range(-isqrt(T),isqrt(T)+1) for y in range(-isqrt(T),isqrt(T)+1) if x*x+y*y<=T)
R4=[0]*(T+1)
for x,a in R2.items():
    for y,b in R2.items():
        if x+y<=T:R4[x+y]+=a*b
J=[0]*(T+1);J[0]=1
for d in range(1,T+1):
    if d%4:
        for t in range(d,T+1,d):J[t]+=8*d
req(R4==J,"Jacobi formula")
req(all(R4[t]<=8*t*(1+(t-1).bit_length()) for t in range(1,T+1)),"dyadic harmonic")
def counts(prev,alphabet):
    out=Counter()
    for t,k in prev.items():
        for x in alphabet:out[t+x*x]+=k
    return out
fibers=levels=uniontests=0;table=[]
for B in range(3,16,2):
    m=(B+1)//2;E=range(0,B,2);O=range(1,B,2)
    max2=max(R2[t] for t in range(2*(B-1)**2+1))
    max4=max(R4[:4*(B-1)**2+1]);req(max4<=c_bound(B),"four exact bound")
    prev={0:Counter({0:1})}
    for d in range(1,9):
        nxt={}
        for h in range(d+1):
            # h even coordinates; all parity placements have identical score distributions.
            C=counts(prev[h-1],E) if h else counts(prev[0],O)
            req(sum(C.values())==len(E)**h*len(O)**(d-h),"parity total")
            if h<d: # independent recurrence via the other final coordinate
                req(C==counts(prev[h],O),"parity convolution ordering")
            nxt[h]=C
            if d>=4:bound=m**(d-4)*c_bound(B);tight=m**(d-4)*max4
            elif d>=2:bound=tight=m**(d-2)*max2
            else:bound=tight=1
            req(all(v<=tight<=bound for v in C.values()),"per-shell upper")
            ordered=sorted(C.values(),reverse=True)
            for K in sorted(set([1,2,3,5,10,len(ordered)])):
                K=min(K,len(ordered))
                value=sum(ordered[:K])
                req(value<=min(m**d,K*bound),"selected levels bound");uniontests+=1
            fibers+=1;levels+=len(C)
        prev=nxt
    table.append({"B":B,"max_r2":max2,"max_r4":max4,"dyadic_C_B":c_bound(B)})
# Independent tiny score distributions and actual odd-radix parity carry
# theorem: every ordered endpoint pair with midpoint in the same parity
# shell is trivial. Enumerate finite largest shell for B<=7,d<=4.
tiny=[];pairs=0
from itertools import product,combinations
for B in (3,5,7):
    E=range(0,B,2)
    for d in (2,3,4):
        G={}
        for w in product(E,repeat=d):G.setdefault(sum(x*x for x in w),[]).append(sum(x*B**i for i,x in enumerate(w)))
        A=max(G.values(),key=len);S=set(A)
        req(all((x+z)%2 or (x+z)//2 not in S for x,z in combinations(A,2)),"largest shell AP")
        pairs+=len(A)*(len(A)-1)//2
        tiny.append({"B":B,"d":d,"largest_shell":len(A),"number_scores":len(G)})
sharp=[]
with localcontext() as ctx:
    ctx.prec=60;ln2=Decimal(2).ln()
    for k in (4,8,16,32,64,128,256):
        B=2**k+1;d=2*k;m=(B+1)//2
        # Exact cardinality lower via pigeonhole then high-precision diagnostic.
        q=(m**d+d*(B-1)**2)//(d*(B-1)**2+1)
        L=Decimal(B**d).ln()-Decimal(q).ln();H=Decimal(B**d).ln()
        sharp.append({"k":k,"binary_coefficient_upper_diagnostic":str(L/(H*ln2).sqrt())})
out={"scope":"Exact finite parity score counting and analytic many-level barrier; not a global 4c lower bound",
     "jacobi_r4_checked_positive_t":T,"dyadic_bound_checked":T,"parity_profiles":fibers,"shell_levels":levels,
     "top_K_union_checks":uniontests,"small_signed_counts":table,"tiny_actual_shells":tiny,
     "tiny_endpoint_checks":pairs,"sharpness_diagnostic":sharp}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({k:v for k,v in out.items() if k not in ("small_signed_counts","tiny_actual_shells","sharpness_diagnostic")}))