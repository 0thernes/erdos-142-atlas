from itertools import product,combinations
from collections import Counter
from math import comb
from pathlib import Path
import json
def enc(v,B):return sum(x*B**i for i,x in enumerate(v))
def check(B,x,y,z):
 assert sorted(x)==sorted(y)==sorted(z)
 assert all(0<=a<B for u in (x,y,z) for a in u)
 a,b,c=map(lambda v:enc(v,B),(x,y,z))
 assert a+c==2*b and a!=c
 # complement then translate: preserved equal-score / arithmetic progression
 u,v,w=([B-1-i for i in s] for s in (x,y,z))
 assert enc(u,B)+enc(w,B)==2*enc(v,B) and sorted(u)==sorted(v)==sorted(w)
def patterns(B):
 k=B//2
 if B%2:return {frozenset((i,i+1,i+k+1)) for i in range(k)}|{frozenset((i,i+k,i+k+1)) for i in range(k)}
 return {frozenset(x) for i in range(k-1) for x in combinations((i,i+1,i+k,i+k+1),3)}
count=0
for B in range(3,10001):
 k=B//2
 if B%2:
  check(B,[1,k+1,0],[k+1,0,1],[0,k+1,1]);count+=1
 else:
  check(B,[0,1,k,0],[k,0,0,1],[0,0,k,1]);check(B,[k+1,1,0],[1,k+1,0],[k+1,0,1]);count+=2
 if B%3==1:
  u=(B-1)//3;v=2*u+1
  check(B,[v,u,0],[0,v,u],[u,0,v]);count+=1
support_checks=0
for R in range(3,17):
 k=R//2;E=patterns(R)
 for mask in range(1<<R):
  S={i for i in range(R) if (mask>>i)&1}
  if any(e<=S for e in E):continue
  cap=(2*R+2)//3 if R%2 else k+(k%2)
  assert len(S)<=cap
  support_checks+=1
# Structural live-carry impossibility: independent exhaustive dense subsets.
dense_checks=0
for R in range(3,17):
 k=R//2
 for mask in range(1<<R):
  if mask.bit_count()<=(R+1)//2:continue
  S={i for i in range(R) if (mask>>i)&1}
  assert any(i+1 in S for i in S)
  if R%2:
   assert any(i+k+1 in S for i in S)
   E={i for i in S if i%2==0};O=S-E
   U={a+b for a in E for b in O}
   assert len(U)>=len(S)-1 and len({x%R for x in U})==len(U)
   assert any((a+b-2*y)==R or (a+b-2*y)==-R for a in E for b in O for y in S)
  else:assert any(i+k in S for i in S)
  dense_checks+=1
# Prouhet complement: exact moments of all three words identical.
pr=[]
for R in (3,7,13):
 k=R//2
 W=[[1,k+1,0],[k+1,0,1],[0,k+1,1]]
 for r in range(9):
  v=[[],[],[]]
  for j in range(2**(r+1)):
   for i in range(3):
    v[i].extend(W[i] if j.bit_count()%2==0 else [R-1-a for a in W[i]])
  check(R,*v)
  for t in range(r+1):assert len({sum(x*i**t for i,x in enumerate(w)) for w in v})==1
  pr.append([R,r,len(v[0])])
# Nonlocal third-cut support survives all elementary half-offset exclusions.
nonlocal_examples=[]
for R in (7,10,13,16,19,22,25):
 u=(R-1)//3;v=2*u+1
 x,y,z=[v,u,0],[0,v,u],[u,0,v]
 check(R,x,y,z)
 S={0,u,v}
 if not any(a<=S for a in patterns(R)):
  nonlocal_examples.append([R,enc(x,R),enc(y,R),enc(z,R)])
assert nonlocal_examples[0]==[7,19,133,247]
# Independent exact verification of exploratory LP certificates; no scipy used here.
groups=json.loads(Path("live-potential-certificates.json").read_text())
primal=dual=edges_checked=0
for r in groups:
 R,n=r['R'],r['size'];entries=r['feasible']+r['impossible']
 assert len(entries)==comb(R,n) and {tuple(e['D']) for e in entries}==set(combinations(range(R),n))
 for e in entries:
  D=e['D'];idx={d:i for i,d in enumerate(D)}
  raw=[]
  for x,y,z in product(D,repeat=3):
   if x==y==z:continue
   for c in (-1,0,1):
    v=x+z-2*y+c
    if v%R==0:
     c2=v//R
     assert -1<=c2<=1
     raw.append((x,y,z,c,c2))
  reach={0};co={0}
  for _ in range(3):
   reach|={v[4] for v in raw if v[3] in reach}
   co|={v[3] for v in raw if v[4] in co}
  live={v for v in raw if v[3] in reach and v[4] in co}
  if e['feasible']:
   s=e['score'];p=e['potential']
   assert all(s[idx[x]]+s[idx[z]]-2*s[idx[y]]+p[c+1]-p[c2+1]>=1 for x,y,z,c,c2 in live)
   primal+=1;edges_checked+=len(live)
  else:
   coeff=[0]*(n+3);total=0
   for v,w in e['farkas']:
    x,y,z,c,c2=v;assert tuple(v) in live and w>0
    coeff[idx[x]]+=w;coeff[idx[z]]+=w;coeff[idx[y]]-=2*w
    coeff[n+c+1]+=w;coeff[n+c2+1]-=w;total+=w
   assert total>0 and not any(coeff)
   dual+=1;edges_checked+=len(e['farkas'])
out={'parametric_word_checks':count,'support_subset_checks':support_checks,'dense_subset_checks':dense_checks,'prouhet_cases':pr,'nonlocal_examples':nonlocal_examples,'live_potential_primal':primal,'live_potential_dual':dual,'exact_certificate_edges':edges_checked,
'optimum_strict_potential':[{'base':R,'size':max(r['size'] for r in groups if r['R']==R and r['feasible'])} for R in (7,9,11)],
'scope':'Universal strict positive local potential alphabet cap ceil(B/2); permutation traps and checksum counterexamples; not global 4c bound.'}
Path("replay.json").write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps({k:v for k,v in out.items() if k!='prouhet_cases'},indent=2))
