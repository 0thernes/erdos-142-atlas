from itertools import combinations,product
import json

def cert(B,k,D):
 R=B**k
 score={a:sum((a//B**i%B)**2 for i in range(k)) for a in D}
 # (carry, seen nontrivial) expanded graph, minimum integer energy edges.
 edges={}
 for x,y,z in product(D,repeat=3):
  delta=x+z-2*y;w=score[x]+score[z]-2*score[y];flag=int(not x==y==z)
  for c in (-1,0,1):
   v=delta+c
   if v%R:continue
   c2=v//R
   assert -1<=c2<=1
   for j in (0,1):
    key=(2*(c+1)+j,2*(c2+1)+(j|flag))
    edges[key]=min(w,edges.get(key,10**9))
 # target (0,true) can reach? shortest paths, negative cycle reachable and co-reachable fails.
 co={3}
 for _ in range(6):
  co|={u for u,v in edges if v in co}
 dist=[10**9]*6;dist[2]=0
 for _ in range(5):
  for (u,v),w in edges.items():
   if dist[u]<10**9:dist[v]=min(dist[v],dist[u]+w)
 if any(dist[u]<10**9 and dist[u]+w<dist[v] and v in co for (u,v),w in edges.items()):return False,None
 return dist[3]>0,(None if dist[3]==10**9 else dist[3])
for B,k in [(3,1),(4,1),(5,1),(3,2),(4,2)]:
 R=B**k
 tested=0;win=None
 for n in range(R,0,-1):
  for D in combinations(range(R),n):
   tested+=1;ok,cost=cert(B,k,D)
   if ok:win=(n,list(D),cost);break
  if win:break
 print(B,k,'tested',tested,'best',win,flush=True)
