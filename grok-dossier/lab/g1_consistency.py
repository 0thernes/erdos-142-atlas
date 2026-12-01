# SPDX-License-Identifier: Apache-2.0
"""Grok seat lab G1: internal-consistency audit of the OEIS r_k tables (k=3..6)
and of the atlas bounded-difference table against the sandwich
beta_k(D) <= r_k(L)/L <= (1+D/L) beta_k(D), L=(k-1)D+1.
Pure standard library. Inputs: OEIS b-files fetched 2026-11-29 (OEIS data: CC BY-SA 4.0)."""
import json, math, hashlib
from fractions import Fraction as F
def load(a):
    d={}
    for line in open(f"bA00300{a}.txt"):
        p=line.split()
        if len(p)==2 and not line.startswith('#'): d[int(p[0])]=int(p[1])
    d.setdefault(0,0)
    return d
R={3:load(2),4:load(3),5:load(4),6:load(5)}
out={"inputs":{f"bA00300{a}.txt":hashlib.sha256(open(f"bA00300{a}.txt","rb").read()).hexdigest() for a in (2,3,4,5)}}
viol=[]
for k,r in R.items():
    M=max(r)
    for n in range(1,M+1):
        if r[n]-r[n-1] not in (0,1): viol.append(("increment",k,n))
    for m in range(1,M+1):
        for n in range(1,M+1-m):
            if r[m+n]>r[m]+r[n]: viol.append(("subadd",k,m,n))
for k in (3,4,5):
    for n in range(1,min(max(R[k]),max(R[k+1]))+1):
        if R[k][n]>R[k+1][n]: viol.append(("k-monotone",k,n))
out["violations"]=viol
# superadditivity-type check r(2n+1)>=2 r(n) fails? (it need not hold) -> count
# sandwich vs atlas beta table
beta={3:[F(2,3),F(2,3),F(1,2),F(4,9),F(4,9),F(4,9),F(4,9),F(4,9),F(2,5),F(4,11),F(1,3),F(56,177),F(6,19)],
      4:[F(3,4),F(2,3),F(2,3),F(3,5),F(4,7),F(4,7)],5:[F(4,5),F(4,5),F(4,5),F(4,5),F(2,3)]}
sand=[]
for k,bs in beta.items():
    for D,b in enumerate(bs,1):
        L=(k-1)*D+1; d=F(R[k][L],L); hi=(1+F(D,L))*b
        sand.append({"k":k,"D":D,"L":L,"r":R[k][L],"beta":str(b),"delta":str(d),"ratio":float(d/b),"upper":float(1+F(D,L)),"ok":b<=d<=hi})
out["sandwich"]=sand
out["sandwich_all_ok"]=all(s["ok"] for s in sand)
# random-deletion heuristic at N=211 (k=3): p^3 * (#3APs) = p*N/2  => p ~ sqrt(N/(2*#AP))
N=211; nap=sum((N-1-2*d)+1 for d in range(1,(N-1)//2+1))
p=math.sqrt(N/(2*nap))
out["random_heuristic_k3_N211"]={"num_3APs":nap,"p_alteration":p,"density_after_alteration":p/2,
   "N^-1/2":N**-0.5,"N^-2/3 (atlas formula N^-2/k)":N**(-2/3),"atlas_quoted":0.003,
   "behrend_formula_exp(-2.220 sqrt ln N)":math.exp(-2.220*math.sqrt(math.log(N))),"exact":43/N}
json.dump(out,open("g1_consistency.json","w"),indent=1)
print(len(viol),"violations; sandwich ok:",out["sandwich_all_ok"]);print(json.dumps(out["random_heuristic_k3_N211"],indent=1))
for s in sand: print(s)
