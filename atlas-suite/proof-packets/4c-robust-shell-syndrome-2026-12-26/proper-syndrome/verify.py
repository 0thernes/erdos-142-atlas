from pathlib import Path
import itertools,collections,json
P=Path(__file__).resolve().parent
def ck(ok,msg):
 if not ok:raise ValueError(msg)
def parent(r):
 B,n,t=r['B'],r['n'],r['score'];k=(3*B+3)//4
 R={}
 for x in range(B**n):
  v=tuple(x//B**j%B for j in range(n))
  if sum(z*z for z in v)==t and all((z<k)if i==0 or v[i-1]%2==0 else(z>=B-k)for i,z in enumerate(v)):R[x]=v
 E=[(x,(x+z)//2,z)for x,z in itertools.combinations(R,2)if (x+z)%2==0 and (x+z)//2 in R]
 return R,E
def carry(x,y,z,B):
 a=0;v=[]
 for i,j,k in zip(x,y,z):
  a,b=divmod(i+k-2*j+a,B);ck(b==0 and abs(a)<=1,'exact carry');v.append(a)
 ck(v[-1]==0,'endpoint')
 return tuple(v[:-1])
def features(v,kind):
 if kind=='linear':return v
 Z=v if kind=='adjacent' else tuple(x%2 for x in v)
 return v+(sum(a*b for a,b in zip(Z,Z[1:])),)
def lab(v,w,q):return sum(a*b for a,b in zip(v,w))%q
rows=json.loads((P/'result.json').read_text());parents={};checks=0;edges=0;exactCarries=0
for r in rows:
 B,n=r['B'],r['n'];R,E=parent(r);parents[(B,n)]=(R,E);s=len(R)
 ck(s==r['s'] and len(E)==r['T'],'parent')
 patterns=collections.Counter(carry(R[x],R[y],R[z],B)for x,y,z in E)
 ck([[list(c),v]for c,v in sorted(patterns.items())]==r['carryHistogram'],'histogram')
 edges+=len(E)
 for qrow in r['tests']:
  q=qrow['q']
  # exact carry weighted optimum, independent enumeration
  v=min(sum(cnt for c,cnt in patterns.items()if sum(a*b for a,b in zip(alpha,c))%q==0)for alpha in itertools.product(range(q),repeat=n-1) if any(alpha))
  ck(v==qrow['exactMinCarrySurvivors'],'actual carry optimum')
  exactCarries+=q**(n-1)-1
  for label in [qrow['bestActual'],qrow['minRatioWithMassFloor']]:
   w=label['w'];alpha=label['alpha'];t=label['target'];K={x for x,v in R.items()if lab(v,w,q)==t}
   ck(all((B*w[j-1]-w[j])%q==alpha[j-1] for j in range(1,n)),'checksum equation')
   ap=[(x,y,z)for x,y,z in E if x in K and y in K and z in K]
   ck(len(K)==label['binSize'] and len(ap)==label['binAP'],'actual label')
   for x,y,z in ap:ck(sum(a*b for a,b in zip(alpha,carry(R[x],R[y],R[z],B)))%q==0,'carry passes')
   S=sorted(K-{y for x,y,z in ap});ck(S==label['retained'],'actual deletion')
   T=set(S);ck(all((x+z)%2 or (x+z)//2 not in T for x,z in itertools.combinations(S,2)),'safe')
   checks+=1
# independent witness membership and actual AP totals for every nonlinear/linear result
out=[]
for filename,isunion in [('exhaustive-fibres.json',False),('union-fibres.json',True)]:
 for r in json.loads((P/filename).read_text()):
  R,E=parents[r['B'],r['n']]
  for test in r['tests']:
   cand=[test['best'],test['halfMassLow']]if isunion else [test]
   for x in cand:
    q=x['q'];K={a for a,v in R.items()if (x['mask']>>lab(features(v,x['kind']),x['weights'],q))&1} if isunion else {a for a,v in R.items()if lab(features(v,x['kind']),x['weights'],q)==x['target']}
    T=sum(a in K and b in K and c in K for a,b,c in E)
    ck(sorted(K)==x['retained'] and len(K)==x['size'] and T==x.get('AP',0),'explicit quotient')
    checks+=1
# Pure Python independently exhaust two important linear q3 quotient optima.
for B,n,q in [(10,5,3),(8,6,3),(10,5,4)]:
 R,E=parents[B,n];s=len(R);best=0;bestRat=None;tested=0
 for w in itertools.product(range(q),repeat=n):
  label={x:lab(v,w,q)for x,v in R.items()}
  cnt=collections.Counter(label.values());edge=collections.Counter((1<<label[x])|(1<<label[y])|(1<<label[z])for x,y,z in E)
  for mask in range(1,1<<q):
   h=sum(a for t,a in cnt.items()if mask>>t&1)
   T=sum(a for m,a in edge.items()if m&mask==m)
   if not T:best=max(best,h)
   if 2*h>=s and (bestRat is None or T*bestRat[1]<bestRat[0]*h or T*bestRat[1]==bestRat[0]*h and h>bestRat[1]):bestRat=(T,h)
   tested+=1
 r=next(r for r in json.loads((P/'union-fibres.json').read_text())if r['B']==B and r['n']==n)
 z=next(t for t in r['tests']if t['best']['kind']=='linear' and t['best']['q']==q)
 ck(best==z['best']['size'] and bestRat==(z['halfMassLow']['AP'],z['halfMassLow']['size']),'independent full optimum')
 out.append(dict(B=B,n=n,q=q,tested=tested,maxSafe=best,halfMassMinRatio=bestRat))
# Direct recheck every repaired explicit half-mass union against its source selection.
for row in json.loads((P/'repaired-unions.json').read_text()):
 src=next(x for x in json.loads((P/'union-fibres.json').read_text())if x['B']==row['B']and x['n']==row['n'])
 src=next(x['halfMassLow']for x in src['tests']if x['halfMassLow']['kind']==row['kind']and x['halfMassLow']['q']==row['q'])
 S=set(src['retained']);bad={ (a+b)//2 for a,b in itertools.combinations(S,2) if (a+b)%2==0 and (a+b)//2 in S}
 ck(sorted(S-bad)==row['retained'] and row['removed']==len(bad),'exact repaired union')
 T=set(row['retained']);ck(all((a+b)%2 or (a+b)//2 not in T for a,b in itertools.combinations(T,2)),'repaired AP-free')
 checks+=1
result={'carryCoefficientVectorsChecked':exactCarries,'sourceAPEdges':edges,'explicitFibreAndUnionCertificates':checks,'independentFullOptima':out}
(P/'replay.json').write_text(json.dumps(result,indent=2)+'\n','utf8');print(result)
