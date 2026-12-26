import json,itertools,math
from pathlib import Path
P=Path(__file__).resolve().parent
def ck(ok,msg):
 if not ok:raise ValueError(msg)
def old_parent(B,n,score):
 k=(3*B+3)//4;S=[]
 for a in range(B**n):
  v=[a//B**i%B for i in range(n)]
  if sum(x*x for x in v)!=score:continue
  if all((u<k if i==0 or v[i-1]%2==0 else u>=B-k)for i,u in enumerate(v)):S.append(a)
 return S
rows=json.loads((P/'witnesses.json').read_text());pairtests=0;edges=0;stat=[]
for r in rows:
 B,n,p,D=r['B'],r['n'],r['p'],r['D'];N=B**n;s=r['sourceSize'];T=r['sourceAP'];a=r['multiplier']
 ck(2*N<p<4*N and p>=3 and all(p%i for i in range(2,math.isqrt(p)+1)),'prime')
 S=old_parent(B,n,r['score']);SS=set(S)
 E=[(x,(x+z)//2,z)for x,z in itertools.combinations(S,2)if (x+z)%2==0 and (x+z)//2 in SS]
 ck(len(S)==s and len(E)==T,'parent')
 ck(D==((p-1)//2 if T==0 else min((p-1)//2,((p-1)*s)//(4*T))) and (4*D*T<=s*(p-1)),'guaranteed count')
 bad=[y for x,y,z in E if min((y-x)*a%p,(x-y)*a%p)<=D]
 R=set(bad);V=sorted(x*a%p for x in S if x not in R);A=set(V)
 ck(len(bad)==r['badEdges'] and len(R)==r['removedMidpoints'] and V==r['retained'] and len(V)*2>=s,'actual deletion')
 first=p;inv2=pow(2,-1,p)
 for x,z in itertools.combinations(V,2):
  pairtests+=1;y=(x+z)*inv2%p
  if y in A:d=(y-x)%p;first=min(first,d,p-d)
 ck(first==r['actualFirstBad'] and first>D,'full cyclic direct check')
 edges+=T;stat.append((B,n,D,p,len(V),s,first))
out={'cases':len(rows),'APEdges':edges,'modularEndpointPairs':pairtests,'statistics':stat}
(P/'replay.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
print({k:v for k,v in out.items()if k!='statistics'})
