import json,numpy as np
from pathlib import Path
from collections import Counter
from math import log
P=Path(__file__).parent
D=json.loads((P/"shells.json").read_text());R=json.loads((P/"result.json").read_text());M=15**6
score={x:int(s) for s,A in D["shells"].items() for x in A}
A=np.array(R["selected_values"],dtype=np.int64);q=len(A)
def req(b,m):
    if not b:raise AssertionError(m)
req(q==9491==len(set(A)) and np.all(A[:-1]<A[1:]),"witness size/order")
hist=Counter()
for x in A:
    x=int(x);v=x;digits=[]
    for i in range(6):v,r=divmod(v,15);digits.append(r)
    req(v==0 and x in score and sum(d*d for d in digits)==score[x],"actual score")
    hist[score[x]]+=1
req(dict(hist)=={int(k):v for k,v in R["score_histogram"].items()},"histogram")
# Independent endpoint-midpoint check in the odd cyclic group.
# If x+z is odd, add M before division by two.
table=np.zeros(M,dtype=bool);table[A]=True
p=0
for i,x in enumerate(A):
    z=A[i+1:];s=x+z;mid=(s+M*(s%2))//2;mid%=M
    req(not np.any(table[mid]),"cyclic midpoint conflict")
    p+=len(z)
req(p==q*(q-1)//2,"endpoint pair coverage")
out={"witness_size":q,"modulus":M,"unordered_distinct_endpoint_checks":p,
     "source_shell_membership":True,"score_histogram":dict(hist),
     "ratio_vs_single":q/4406,"ratio_vs_guard_shell":q/3300,
     "fixed_block_power_exponent":log(q)/log(M),"cyclic_APs":0,
     "scope":"Independent exact endpoint witness check; derived ratios/exponent illustrative, not 4c bound"}
(P/"independent-result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps(out))