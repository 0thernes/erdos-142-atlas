from itertools import product
from pathlib import Path
import json
B=3
data=json.loads(Path("coupled3-accepted.json").read_text())
expected={r["mask"]:r for r in data}
T=list(product(range(3),repeat=3));start=("start",);end=("end",)
def check(mask):
 A=[[bool(mask&(1<<(3*i+j))) for j in range(3)] for i in range(3)]
 def moves(q):
  if q==end:return
  if q==start:c=0;prev=None;flag=False
  else:c,prev,flag=q
  if q!=start and c==0 and flag:yield end,0
  for t in T:
   if prev is not None and not all(A[a][b] for a,b in zip(prev,t)):continue
   x,y,z=t;v=x+z-2*y+c
   if v%3:continue
   c2=v//3;assert -1<=c2<=1
   yield (c2,t,flag or not x==y==z), x*x+z*z-2*y*y
 reach={start};queue=[start];edges=[]
 for u in queue:
  for v,w in moves(u):
   edges.append((u,v,w))
   if v not in reach:reach.add(v);queue.append(v)
 if end not in reach:return True
 rev={u:[] for u in reach}
 for u,v,w in edges:rev[v].append(u)
 co={end};queue=[end]
 for v in queue:
  for u in rev[v]:
   if u not in co:co.add(u);queue.append(u)
 E=[(u,v,w) for u,v,w in edges if u in co and v in co]
 INF=10**9;d={u:INF for u in co};d[start]=0
 # Independent synchronous length-limited relaxation, not in-place.
 for j in range(len(co)):
  new=d.copy()
  for u,v,w in E:
   if d[u]<INF:new[v]=min(new[v],d[u]+w)
  if new==d:return d[end]>0
  d=new
 # Improvement after |co| steps means a live negative cycle; cannot certify.
 return False
def mul(A,C):return [[sum(A[i][k]*C[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
verified=0;max_scc_cap=0;all_scc=True
for mask in range(512):
 ok=check(mask)
 assert ok==(mask in expected),(mask,ok)
 if ok:
  r=expected[mask];A=r['matrix'];t=r['row_bound']['power'];m=r['row_bound']['max_row_sum']
  P=[[int(i==j) for j in range(3)] for i in range(3)]
  for _ in range(t):P=mul(P,A)
  assert max(map(sum,P))==m and 2**t*m*m<3**(2*t)
  R=[[i==j or bool(A[i][j]) for j in range(3)] for i in range(3)]
  for k in range(3):
   for i,j in product(range(3),repeat=2):R[i][j]=R[i][j] or (R[i][k] and R[k][j])
  cap=max(sum(A[i][j] for j in range(3) if R[i][j] and R[j][i]) for i in range(3))
  max_scc_cap=max(cap,max_scc_cap);all_scc &= cap<=2
  verified+=1
out={'all_masks_independently_replayed':512,'accepted':verified,'rejected':512-verified,'all_accepted_exact_row_bound_below_3_over_sqrt2':True,'all_accepted_SCC_internal_row_sum_at_most_2':all_scc,'maximum_internal_row_sum':max_scc_cap,'scope':'Squared-digit energy criterion, nearest-neighbor base3 rules, all initial/final digits allowed'}
Path("coupled3-independent.json").write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps(out,indent=2))
