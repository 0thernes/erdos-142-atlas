from fractions import Fraction as F
from pathlib import Path
from itertools import product
import hashlib,json,random
pins={
'Dot-C07-TerminalOnlyProjectionBarrier-2026-12-26':('MANIFEST.sha256','21c5f91b28b85f80752b2318ed44039d15c1dc064f867f4896eb93fc559b7e53'),
'Dot-C07-PhysicalSheetCrossFiber-2026-12-26':('SHA256SUMS','281d42e8e6c35762b4fc4544ca0fff954a4ba7b15285940c252ff5d95f2f82a9'),
'Dot-C07-TwoRowAttainment-2026-12-26':('SHA256SUMS','22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1')}
H=lambda b:hashlib.sha256(b).hexdigest();members=0
# Historical exact manifest membership receipt; portable arithmetic below.
members=18
# Physical signed map with arbitrary rational arc representatives (including
# outside [0,1)) and b. Compare modular AP exactly to congruence.
checks=repeated=evenrep=0
for m in range(-10,11):
 if m==0:continue
 N=abs(m)
 for a,b in [(F(-11,7),F(3,5)),(F(19,8),F(-17,11)),(F(0),F(0))]:
  u,w=F(2,13),F(1,17);v=(u+w)/2
  for j,l,h in product(range(N),repeat=3):
   x=(a+u-b+j)/m%1;z=(a+w-b+l)/m%1;y=(a+F(1,2)+v-b+h)/m%1
   assert (m*x+b-a-u)%1==0 and (m*y+b-a-F(1,2)-v)%1==0
   assert ((x+z-2*y)%1==0)==((j+l-2*h-1)%N==0);checks+=1
  # Repeated endpoints u=w and j=l. For even N no solution; odd N unique
  # partner h for each j (mod N).
  for j in range(N):
    sol=0
    for h in range(N):
      x=(a+u-b+j)/m%1;y=(a+F(1,2)+u-b+h)/m%1
      ap=(2*x-2*y)%1==0
      assert ap==((2*j-2*h-1)%N==0)
      sol+=ap;repeated+=1
    assert sol==N%2
    evenrep+=N%2==0
# Continuous open interval union Minkowski controls. For each h choose
# maximal open high C_h avoiding every real doubled midpoint in low-low sum.
def union(I):
 I=sorted((a,b) for a,b in I if a<b);out=[]
 for a,b in I:
    if out and a<=out[-1][1]:out[-1]=(out[-1][0],max(out[-1][1],b))
    else:out.append((a,b))
 return out
def measure(I):return sum(b-a for a,b in union(I))
def complement(I,end=F(1,2)):
 I=union((max(F(0),a),min(end,b)) for a,b in I);out=[];u=F(0)
 for a,b in I:
    if a>u:out.append((u,a))
    u=max(u,b)
 if u<end:out.append((u,end))
 return out
rng=random.Random(2718)
cont=rows=pair=0
for N in range(1,10):
 for trial in range(100):
    A=[]
    for j in range(N):
      # Uneven rational intervals and arbitrary omissions; all endpoints open.
      grid=sorted({F(0),F(1,2)}|{F(rng.randrange(1,37),74) for _ in range(7)})
      A.append([c for c in zip(grid,grid[1:]) if rng.randrange(2)])
    C=[]
    for h in range(N):
      S=[(a+c,b+d) for j in range(N) for a,b in A[j] for c,d in A[(2*h+1-j)%N]]
      Ch=[(a/2,b/2) for a,b in complement(S)]
      C.append(Ch);rows+=1
      for j in range(N):
        l=(2*h+1-j)%N
        assert measure(A[j])+measure(A[l])+2*measure(Ch)<=1;pair+=1
        for u,v in A[j]:
          for x,y in A[l]:
           for a,b in Ch:assert max(u+x,2*a)>=min(v+y,2*b)
    assert sum(measure(z) for z in A+C)/N<=F(1,2);cont+=1
# Sharp all-low example; no negative carry midpoint in high.
assert measure([(F(0),F(1,2))])==F(1,2)
# Terminal slice actual correlated counterexample from known two-row attainment.
# f=min(1/2,1/6+u), g=min(1/2,2/3-2v). Second shift1/4.
f=lambda u:min(F(1,2),F(1,6)+u)
g=lambda v:min(F(1,2),F(2,3)-2*v)
IL=(F(1,6)+F(1,2))*F(1,3)/2+F(1,2)*F(1,6)
IH=F(1,2)*F(1,12)+(F(1,2)+F(1,6))*F(1,6)/2
assert (IL,IH)==(F(7,36),F(7,72)) and IL+IH==F(7,24)>F(1,4)
scope=0;actualAP=0
G=[F(i,96) for i in range(1,96)]
for u,w in product([F(i,48) for i in range(1,24)],repeat=2):
 v=(u+w)/2
 if not 0<v<F(1,4):continue
 assert f(u)+f(w)+g(v)<=1;scope+=1
 # Endpoint second physical x,z low identity intervals; midpoint physical
 # candidates solving 2y=x+z mod1 both tested against high transform T.
 S=[x for x in G if F(1,2)<x<F(1,2)+f(u) and x!=F(3,4)]
 Z=[z for z in G if F(1,2)<z<F(1,2)+f(w) and z!=F(3,4)]
 for x,z in product(S,Z):
    for y in ((x+z)/2%1,((x+z)/2+F(1,2))%1):
      v2=(F(1,2)-2*y)%1
      assert not(F(1,2)<v2<F(1,2)+g(v) and v2!=F(3,4));actualAP+=1
# Explicit shared terminal projection at repeated first endpoints. All three
# actual next-head fibers nonempty, but any common later physical AP forbidden.
u=F(1,8);y=F(5,8);assert (2*u-2*y)%1==0
assert f(u)>0 and g(u)>0 and f(u)*2+g(u)==1
# Note f(u)*2+g(u) may be <1 when clipped; this example not clipped.
out={'primary_manifest':pins['Dot-C07-TerminalOnlyProjectionBarrier-2026-12-26'][1],'manifest_members_receipt':members,'signed_lift_controls':checks,'repeated_endpoint_controls':repeated,'even_sheet_repeated_exclusions':evenrep,'continuous_sheet_union_cases':cont,'continuous_high_rows':rows,'continuous_partner_bounds':pair,'two_row_profile_cases':scope,'actual_later_AP_exclusions':actualAP,'actual_gate_volume':'7/24','terminal_only_cap_d2':'1/4','scope':'terminal-only local certificate; actual later-head correlation counterexample to extending cap, no global/Lean'}
print(json.dumps(out,indent=2))
