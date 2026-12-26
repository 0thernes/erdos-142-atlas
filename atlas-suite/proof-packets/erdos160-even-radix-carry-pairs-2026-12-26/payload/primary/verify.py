from itertools import product
from pathlib import Path
from collections import Counter
import json,math
P=Path(__file__).parent
maps=json.loads((P/"witnesses.json").read_text())
def verify(c,carry=True):
 q=len(c);ap=0;pairs=0;seam=0
 for a,d in product(range(q),range(1,q)):
  if d==q//2:
   assert c[a]!=c[(a+d)%q];pairs+=1
  else:
   assert len({c[(a+j*d)%q] for j in range(4)})>=3;ap+=1
 if carry:
  for b,l,e in product(range(q),range(q),(0,1)):
   # independent actual two-digit carry computation
   a=e*(q//2);start=a+q*b;d=q//2+q*l
   D=[((start+j*d)//q)%q for j in range(4)]
   assert D==[b,(b+l+e)%q,(b+2*l+1)%q,(b+3*l+1+e)%q]
   assert c[D[0]]!=c[D[2]] or c[D[1]]!=c[D[3]]
   seam+=1
 return ap,pairs,seam
def canon_product(c1,c2):
 return [(a,b) for b in c2 for a in c1]
# Exact weak-cyclic/antipodal and carry checks for all source local maps.
sum_ap=sum_pairs=sum_seam=0
for entry in maps:
 c=entry["map"]
 assert len(c)==entry["q"] and len(set(c))==entry["palette"]
 assert len(set(c[::2])&set(c[1::2]))==entry["mixed_parity_colors"]
 ap,pairs,seam=verify(c);sum_ap+=ap;sum_pairs+=pairs;sum_seam+=seam
# Physical direct all steps on selected depth 2 mixed products; nested tuple labels.
byq={e["q"]:e["map"] for e in maps};prodchecks=0;mod3=0
for q,r in ((4,6),(6,8),(8,10),(10,8),(10,10),(14,16),(26,32)):
 C=canon_product(byq[q],byq[r]);Q=q*r
 ap,pairs,seam=verify(C);prodchecks+=ap+pairs+seam
 for a,d in product(range(Q),range(1,Q)):
  assert not(C[a]==C[(a+d)%Q]==C[(a+2*d)%Q]);mod3+=1
# Higher levels, actual integer and cyclic sampled proof controls, not full scans.
import random
rng=random.Random(16026)
higher=0
for radices in ((10,8,14,32),(26,10,32),(32,32,32,32,32),(4,4,4)):
 Q=math.prod(radices)
 def label(x):
  out=[]
  for q in radices:
   out.append(byq[q][x%q]);x//=q
  return tuple(out)
 for j in range(3500):
  a=rng.randrange(Q);d=rng.randrange(1,Q)
  colors=[label((a+i*d)%Q) for i in range(4)]
  assert len(set(colors))>=3 if d!=Q//2 else colors[0]!=colors[1]
  assert not(colors[0]==colors[1]==colors[2])
  higher+=1
# Exact independent complete enumeration of canonical partitions with <=K labels.
# Direct conditions, not solver clauses or assumed negative solver statuses.
def exhaust(q,K):
 tests=[[] for _ in range(q)]
 for a,d in product(range(q),range(1,q)):
  if d==q//2:
   xs=(a,(a+d)%q);tests[max(xs)].append((0,xs))
  else:
   xs=tuple((a+j*d)%q for j in range(4));tests[max(xs)].append((1,xs))
 for b,l,e in product(range(q),range(q),(0,1)):
  u=2*l+1;xs=(b,(b+u)%q,(b+l+e)%q,(b+l+e+u)%q);tests[max(xs)].append((2,xs))
 C=[-1]*q;nodes=[0]*q;leaf=0;w=None
 def rec(i,used):
  nonlocal leaf,w
  if i==q:
   leaf+=1
   if w is None:w=C[:]
   return
  for c in range(min(K,used+1)):
   C[i]=c;nodes[i]+=1
   ok=True
   for t,xs in tests[i]:
    if t==0:v=C[xs[0]]!=C[xs[1]]
    elif t==1:v=len({C[j] for j in xs})>=3
    else:v=C[xs[0]]!=C[xs[1]] or C[xs[2]]!=C[xs[3]]
    if not v:ok=False;break
   if ok:rec(i+1,max(used,c+1))
  C[i]=-1
 rec(0,0)
 return {"q":q,"K":K,"node_attempts":nodes,"valid_canonical_partitions":leaf,"first":w}
exact=[exhaust(q,k) for q,k in ((4,3),(6,5),(8,5),(10,5),(10,6))]
assert all(row["valid_canonical_partitions"]==0 for row in exact[:-1])
assert exact[-1]["valid_canonical_partitions"]>0
# q=10 parity refinement requires 4 colors per parity: any 4-element subset
# of Z/5 is four consecutive points after an affine translation.
assert len({frozenset((a+j)%5 for j in range(4)) for a in range(5)})==5
# Finite source wrap controls verify witness arithmetic (actual labels separately hash-bound).
source=json.loads((P/"source-countercontrols.json").read_text())
for r in source:
 w=r["bad_wrapped_AP"]
 assert w["vertices"]==[(w["a"]+i*w["d"])%r["q"] for i in range(4)]
 assert len(set(w["vertices"]))==4 and len(set(w["labels"]))<3
out={"local_maps":len(maps),"local_AP":sum_ap,"local_antipodes":sum_pairs,"local_carry_pairs":sum_seam,"mixed_product_checks":prodchecks,"mixed_mod3_checks":mod3,"higher_sampled_checks":higher,"exact_small_capacity":exact,"scope":"Every listed map passes full local conditions; mixed products analytic theorem and exact selected scans. Exhaustion only q4,6,8,10 local interface; not h(N) optimum. Source wrap witnesses bound to exact Git bytes separately."}
(P/"replay.json").write_text(json.dumps(out,indent=2)+"\n")
print(out)
