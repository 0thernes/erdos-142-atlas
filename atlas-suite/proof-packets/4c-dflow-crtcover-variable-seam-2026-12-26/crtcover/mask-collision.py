import itertools,math,json
from pathlib import Path
def pre(m,g):
 ans=[]
 for a in range(1,1<<m):
  c=tuple(sum(a>>x&1 for x in range(s,m,g)) for s in range(g))
  w=tuple(sum(1<<s for s in range(g) if any((a>>x)&(a>>((x+d)%m))&(a>>((x+2*d)%m))&1 for x in range(s,m,g))) for d in range(m))
  e=sum(1<<d for d,x in enumerate(w) if x)
  ans.append((a,c,w,e))
 return ans
m,n,g=6,10,2;P=30
F=pre(m,g);G=pre(n,g);records={};best=None;h=0
for a,c,w,e in F:
 for b,f,v,z in G:
  k=(c,f,e,z)
  size=sum(x*y for x,y in zip(c,f))
  if not size or not min(c) or not min(f) or e in (1,63) or z in (1,1023):continue
  D=next(d for d in range(1,P+1) if w[d%m]&v[d%n])-1
  h+=1
  r=(D,a,b,size)
  if k in records:
   lo,hi=records[k];lo=min(lo,r);hi=max(hi,r)
   records[k]=(lo,hi)
  else:records[k]=(r,r)
for k,(lo,hi) in records.items():
 if lo[0]<hi[0] and (best is None or (hi[0]-lo[0],hi[3])>(best[2][0]-best[1][0],best[2][3])):best=(k,lo,hi)
print(best)
Path('mask-collision.json').write_text(json.dumps({'eligiblePairs':h,'classes':len(records),'maxGap':best},indent=2),'utf8')
