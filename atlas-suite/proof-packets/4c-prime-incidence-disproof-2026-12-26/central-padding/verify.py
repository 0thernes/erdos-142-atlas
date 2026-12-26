import math,random,json
from fractions import Fraction
from pathlib import Path
P=Path(__file__).resolve().parent
def ck(ok,msg):
 if not ok:raise ValueError(msg)
def mean(a,k):
 return Fraction(sum(x*x for x in range(a,a+k)),k)
def squarePair(M):
 H={}
 for a in range(M+1):
  for b in range(a,min(M,math.isqrt(M*M-a*a))+1):
   H.setdefault(a*a+b*b,(a,b))
 return H
def four(q,H):
 for s,t in H.items():
  if s>q:continue
  if q-s in H:return (*t,*H[q-s])
 raise ValueError('4 squares')
rows=[]
rng=random.Random(14220261226)
for B in [1616,2032]:
 k=3*B//4;M=(k-1)//2;H=squarePair(M)
 for L in [16384,32768]:
  reserve=16*math.isqrt(L)
  if reserve*reserve<256*L:reserve+=1
  # explicitly enough to exceed 16 sqrt L
  ck(reserve**2>=256*L,'reserve')
  f=L-reserve;ell=max(1,M//80)
  for frac in [Fraction(1,8),Fraction(1,4),Fraction(1,2),Fraction(3,4),Fraction(7,8)]:
   target=(frac*L*M*M).numerator//(frac*L*M*M).denominator
   mu=Fraction(target,1)-Fraction(reserve*M*M,2);mu/=f
   if not 0<=mu<=M*M:continue
   a=min(range(M-ell+2),key=lambda x:abs(mean(x,ell)-mu))
   if abs(mean(a,ell)-mu)>2*M+1:continue
   good=0
   for j in range(12):
    free=[rng.randrange(a,a+ell)for _ in range(f)]
    R=target-sum(x*x for x in free)
    if not 0<=R<=(reserve-4)*M*M:continue
    h,r=divmod(R,M*M);tail=[M]*h+list(four(r,H));tail += [0]*(reserve-len(tail))
    ck(len(free+tail)==L and all(0<=x<=M for x in free+tail) and sum(x*x for x in free+tail)==target,'padding')
    good+=1
   ck(good>=9,'sample finite control')
   rows.append({'B':B,'M':M,'length':L,'reserve':reserve,'target':target,'normalizedTarget':str(frac),'slidingStart':a,'width':ell,'meanError':str(abs(mean(a,ell)-mu)),'checked':12,'valid':good})
# All mod4 adjustments choose common intersection digits and end even.
for B in [8,16,24,32,1616,2032]:
 k=3*B//4;lo=B-k;hi=k-1
 odd=next(x for x in range(lo,hi+1)if x%2);even=next(x for x in range(lo,hi+1)if x%2==0)
 for r in range(4):
  v=[odd]*r+[even]*(4-r)
  ck(v[-1]%2==0 and sum(x*x for x in v)%4==r and all(lo<=x<=hi for x in v),'mod4 adjustment')
ck(2**435>3**272,'exponent threshold')
out={'cases':rows,'count':len(rows),'allSampleCompletions':sum(x['valid']for x in rows),'exactExponentComparison':'2^435>3^272','scope':'finite controls for quantitative analytical padding; not local AP incidence proof'}
(P/'replay.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
print(len(rows),out['allSampleCompletions'])
