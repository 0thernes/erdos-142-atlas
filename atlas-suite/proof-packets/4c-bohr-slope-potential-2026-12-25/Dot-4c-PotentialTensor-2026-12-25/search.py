import random,itertools,json
from pathlib import Path
def solve(q,n,trials):
 pts=list(itertools.product(range(q),repeat=n)); N=len(pts); ix={x:i for i,x in enumerate(pts)}
 inv=pow(2,-1,q)
 mid=[[ix[tuple((a+b)*inv%q for a,b in zip(x,y))] for y in pts] for x in pts]
 best=[]; rng=random.Random(142+q*10+n); allmask=(1<<N)-1
 for _ in range(trials):
  order=[];mask=0;ban=0
  while (avail:=allmask&~(mask|ban)):
   options=[a for a in range(N) if avail>>a&1]
   # Minimize new forbidden centers, with random perturbation
   if rng.random()<.8:
    rng.shuffle(options); options=options[:min(12,len(options))]
    def cost(a):
     k=0
     for b in order:k|=1<<mid[a][b]
     return (k&~(mask|ban)).bit_count()+rng.random()*2
    a=min(options,key=cost)
   else:a=rng.choice(options)
   for b in order:ban|=1<<mid[a][b]
   order.append(a);mask|=1<<a
  if len(order)>len(best):best=order
 return {'q':q,'n':n,'size':len(best),'product':((q+1)//2)**n,'order':[pts[i] for i in best]}
if __name__=='__main__':
 out=[solve(q,n,t) for q,n,t in [(3,2,500),(3,3,2000),(5,2,3000),(7,2,3000),(9,2,1000),(5,3,500)]]
 print(json.dumps(out))
 Path(__file__).with_name('finite.json').write_text(json.dumps(out,indent=2)+'\n')
