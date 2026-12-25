from itertools import product
from collections import defaultdict,deque
import json
from pathlib import Path
import numpy as np
B=3
triples=list(product(range(B),repeat=3))
states=[(c,t,f) for c in (-1,0,1) for t in triples for f in (0,1)]
idx={v:i for i,v in enumerate(states)}
N=len(states)+2;start=N-2;end=N-1
templates=[]
for t in triples:
 x,y,z=t;delta=x+z-2*y
 if delta%B==0:
  c2=delta//B
  templates.append((start,idx[(c2,t,int(not x==y==z))],0,x*x+z*z-2*y*y))
for st,u in idx.items():
 c,prev,flag=st
 if c==0 and flag:templates.append((u,end,0,0))
 for t in triples:
  x,y,z=t
  v=x+z-2*y+c
  if v%B:continue
  c2=v//B
  if abs(c2)>1:continue
  req=0
  for a,b in zip(prev,t):req|=1<<(B*a+b)
  templates.append((u,idx[(c2,t,flag|int(not x==y==z))],req,x*x+z*z-2*y*y))
def classify(mask):
 edges=[(u,v,w) for u,v,req,w in templates if mask&req==req]
 f=[[] for _ in range(N)];b=[[] for _ in range(N)]
 for u,v,w in edges:f[u].append(v);b[v].append(u)
 def reach(x,adj):
  S={x};queue=[x]
  for y in queue:
   for z in adj[y]:
    if z not in S:S.add(z);queue.append(z)
  return S
 R=reach(start,f)
 if end not in R:return True,'no_nontrivial_AP',None
 L=R&reach(end,b)
 edges=[(u,v,w) for u,v,w in edges if u in L and v in L]
 inf=10**9;dist=[inf]*N;dist[start]=0
 for i in range(len(L)):
  change=False
  for u,v,w in edges:
   if dist[u]!=inf and dist[u]+w<dist[v]:
    dist[v]=dist[u]+w;change=True
  if not change:break
  if i==len(L)-1:return False,'negative_live_cycle',None
 return dist[end]>0,'energy_gap' if dist[end]>0 else 'nonpositive_path',dist[end]
def mul(A,C):
 return [[sum(A[i][k]*C[k][j] for k in range(B)) for j in range(B)] for i in range(B)]
def bounds(A):
 # exact row-sum upper bound using B/sqrt2; integer comparisons only
 P=[[int(i==j) for j in range(B)] for i in range(B)]
 for t in range(1,33):
  P=mul(P,A)
  m=max(map(sum,P))
  if 2**t*m*m < B**(2*t):return {'below':True,'power':t,'max_row_sum':m}
 return {'below':False}
results=[]
for mask in range(1<<(B*B)):
 A=[[int(bool(mask&(1<<(B*i+j)))) for j in range(B)] for i in range(B)]
 rho=max(abs(np.linalg.eigvals(np.array(A,dtype=float))))
 ok,why,gap=classify(mask)
 if ok:results.append({'mask':mask,'matrix':A,'spectral_radius_numeric':float(rho),'why':why,'gap':gap,'row_bound':bounds(A)})
results.sort(key=lambda z:z['spectral_radius_numeric'],reverse=True)
out={'base':B,'total_matrices':1<<(B*B),'states':N,'transition_templates':len(templates),'accepted':len(results),'all_accepted_exactly_below_B_over_sqrt2':all(r['row_bound']['below'] for r in results),'top':results[:8],'scope':'Fixed B=3, all nearest-neighbor digit rules, squared-digit additive score, strict positive-return-energy certificate; not global closure. Numerical radius ranking illustrative, exact row-sum upper certificates.'}
Path('coupled3-results.json').write_text(json.dumps(out,indent=2)+'\n')
Path('coupled3-accepted.json').write_text(json.dumps(results,indent=2)+'\n')
print(json.dumps(out,indent=2))
