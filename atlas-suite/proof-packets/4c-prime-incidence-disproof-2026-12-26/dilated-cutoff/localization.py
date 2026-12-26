from fractions import Fraction
from collections import Counter
from pathlib import Path
import itertools,math,json
def ck(t,m):
 if not t:raise ValueError(m)
rows=[]
for B in (8,16,24,32):
 k=3*B//4;bottom=Fraction((k-1)*(2*k-1),6);avg=Fraction(5*B*B,16)-Fraction(B,2)+Fraction(1,6)
 # exact independent parity representation row by row
 for s in (0,1):
  via={(B-k)*s+p+2*r for p in (0,1)for r in range(k//2)}
  ck(via==set(range((B-k)*s,(B-k)*s+k)),'parity bijection')
 hist=[Counter({0:1}),Counter()]
 for n in range(1,7):
  nxt=[Counter(),Counter()]
  for s in (0,1):
   for z,c in hist[s].items():
    for d in range((B-k)*s,(B-k)*s+k):nxt[d%2][z+d*d]+=c
  hist=nxt;H=hist[0]+hist[1];total=sum(H.values())
  ck(total==k**n,'parent count')
  mu=Fraction(sum(t*v for t,v in H.items()),total)
  ck(mu==bottom+(n-1)*avg,'exact mean')
  mx=max(H.values());peak=[t for t,v in H.items()if v==mx]
  ck(mx*(n*(B-1)**2+1)>=total,'pigeonhole')
  rows.append({'B':B,'n':n,'total':total,'mean':str(mu),'maxCount':mx,'peakScores':peak})
 # direct two-rank representation bound all two parity classes
 for s,t,p,q in itertools.product((0,1),repeat=4):
  a=[(B-k)*s+p+2*r for r in range(k//2)]
  b=[(B-k)*t+q+2*r for r in range(k//2)]
  reps=Counter(x*x+y*y for x in a for y in b)
  for z,c in reps.items():
   if z==0:ck(c==1,'zero representation')
   else:
    tau=sum(1+(i*i!=z)for i in range(1,math.isqrt(z)+1)if z%i==0)
    ck(c<=4*tau,'representation control')
Path('localization-replay.json').write_text(json.dumps({'histograms':rows,'scope':'finite controls of exact mean and rank representation; no asymptotic proof from data'},indent=2)+'\n','utf8')
print('histogram controls',len(rows))
