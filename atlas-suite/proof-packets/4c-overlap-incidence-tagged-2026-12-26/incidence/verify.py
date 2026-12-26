from pathlib import Path
from collections import Counter
from fractions import Fraction
import json,itertools,math
P=Path(__file__).resolve().parent
def ck(t,s):
 if not t:raise ValueError(s)
def digits(x,B,n):return tuple(x//B**i%B for i in range(n))
def valid(v,B,kind):
 s=0;k=(3*B+3)//4
 for d in v:
  if kind=='majority' and d>=k:return False
  if kind=='state' and not ((d<k) if s==0 else (d>=B-k)):return False
  if kind=='scattered' and d%4==2:return False
  s=d%2
 return True
def half_count(B,n):
 C={0:1}
 for _ in range(n):
  E=Counter()
  for z,a in C.items():
   for d in range((B+1)//2):E[z+d*d]+=a
  C=E
 return max(C.values())
rows=json.loads((P/'witnesses.json').read_text());checks=0;endpoint_pairs=0;parents=0;triples=0;stats=[]
for r in rows:
 B,n=r['B'],r['n'];N=B**n;q=r['q'];t=r['target'];W=r['weights'];S=r['retained'];score=r['score']
 ck(len(S)==len(set(S))==r['count'],'distinct count')
 ck(half_count(B,n)==r['halfBox'],'half baseline')
 hist=Counter();parent=set()
 for x in range(N):
  v=digits(x,B,n)
  if valid(v,B,r['kind']):
   y=sum(d*d for d in v);hist[y]+=1
   if y==score:parent.add(x)
 ck(len(parent)==r['parentSize'],'actual parent')
 ck(score in [a for a,b in sorted(hist.items(),key=lambda v:(-v[1],v[0]))[:5]],'five-largest parent')
 ap=[(x,(x+z)//2,z) for x,z in itertools.combinations(sorted(parent),2) if (x+z)%2==0 and (x+z)//2 in parent]
 ck(len(ap)==r['T'],'incidence')
 kept={x for x in parent if sum(W[i][d]for i,d in enumerate(digits(x,B,n)))%q==t}
 rem={y for x,y,z in ap if x in kept and y in kept and z in kept}
 ck(len(kept)==r['parentSelected'] and len(rem)==r['removedMidpoints'] and sorted(kept-rem)==S,'actual hash deletion exact')
 A=set(S)
 for x,z in itertools.combinations(S,2):
  endpoint_pairs+=1
  ck((x+z)%2!=0 or (x+z)//2 not in A,'AP-free')
 # periodic padding is exact for all D<P, repeated endpoint AP excluded by odd P.
 ck(r['period']==2*N-1 and r['D']==r['period']-1 and all(0<=x<N for x in S),'period')
 ck(r['count']>=r['certifiedLower'] and r['certifiedLower']==max(0,math.ceil(Fraction(r['parentSize']*q*q-r['T'],q**3))),'lower')
 parents+=len(parent);triples+=len(ap)
 stats.append({'B':B,'n':n,'kind':r['kind'],'count':len(S),'halfBox':r['halfBox'],'ratioToHalfBox':str(Fraction(len(S),r['halfBox'])),'parentSizeToLargest':str(Fraction(len(parent),max(hist.values())))})
out={'cases':len(rows),'parentPoints':parents,'parentAPOccurrences':triples,'retainedEndpointPairs':endpoint_pairs,'allWitnessesExceedHalfBox':all(r['count']>r['halfBox']for r in rows),'stats':stats}
(P/'replay.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
print({k:v for k,v in out.items()if k!='stats'})
