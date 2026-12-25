from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import json
def vertices(ineq):
 P=set()
 for (a,b,c),(d,e,f) in combinations(ineq,2):
  det=a*e-b*d
  if not det:continue
  x=F(c*e-b*f,det);y=F(a*f-c*d,det)
  if all(g*x+h*y<=i for g,h,i in ineq):P.add((x,y))
 return sorted(P)
def hull(P):
 P=sorted(set(P))
 def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
 def half(P):
  Q=[]
  for p in P:
   while len(Q)>=2 and cross(Q[-2],Q[-1],p)<=0:Q.pop()
   Q.append(p)
  return Q
 return half(P)[:-1]+half(P[::-1])[:-1]
def area(P):
 return sum(a*d-b*c for (a,b),(c,d) in zip(P,P[1:]+P[:1]))/2
def ehps(e):
 return [hull(vertices([(-1,0,F(-1,2)),(1,0,1),(0,-1,0),(0,1,1),(-1,-1,F(-2,3)),(1,1,F(7,6))])),
 hull(vertices([(-1,0,F(-1,2)),(1,0,1),(0,-1,0),(0,1,F(1,2)),(-1,-1,-F(7,6)-e),(1,1,F(17,12))])),
 hull(vertices([(-1,0,0),(1,0,F(1,2)),(0,-1,F(-1,2)),(0,1,1),(-1,-1,-F(7,6)-e),(-0+1,1,F(17,12)),(-2,-1,-F(3,2)-e)]))]
def strict_inside(P,points):
 for (a,b),(c,d) in zip(P,P[1:]+P[:1]):
  for x,y in points:
   if (c-a)*(y-b)-(d-b)*(x-a)<=0:return False
 return True
res=[]
for eps in (F(1,1000),F(1,100)):
 P=ehps(eps);mu=sum(area(p) for p in P)
 assert mu<=F(7,24)
 M=[hull([(a+c,b+d) for (a,b),(c,d) in product(P[i],P[j])]) for i in range(3) for j in range(i,3)]
 # Certify entire open-grid cells by convex corner containment strict.
 witnesses=[];grid=32
 for i,j in product(range(grid),repeat=2):
  pts=[(F(x,grid),F(y,grid)) for x,y in product((i,i+1),(j,j+1))]
  found=None
  for k,Q in enumerate(M):
   for dx,dy in product((0,1),repeat=2):
    if strict_inside(Q,[(x+dx,y+dy) for x,y in pts]):
     found=(k,dx,dy);break
   if found:break
  if found:witnesses.append([i,j,*found])
 cover=F(len(witnesses),grid*grid)
 rootupper=mu/2+(1-cover)/4
 assert cover>F(4,5) and rootupper<F(19,100)
 rec={'eps':str(eps),'mu':str(mu),'grid':grid,'cover':str(cover),'root_volume_upper':str(rootupper),'sum_polygons':[[[str(a),str(b)]for a,b in P] for P in M],'witnesses':witnesses}
 res.append(rec);print({k:v for k,v in rec.items() if k not in ('witnesses','sum_polygons')},flush=True)
Path('ehps-cover.json').write_text(json.dumps(res,indent=2)+'\n',encoding='utf-8')
print('EXACT SUMSET COVER PASS')
