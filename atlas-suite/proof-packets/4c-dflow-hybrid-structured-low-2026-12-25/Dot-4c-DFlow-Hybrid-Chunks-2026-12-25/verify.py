from itertools import product
from fractions import Fraction as F
from pathlib import Path
import random,json
rng=random.Random(142)
r={'integer_transition_checks':0,'odd_cover_controls':0,'even_cover_controls':0,'actual_AP_witnesses':0}
# h coarse intervals, q residue classes. Every category digit qLa+r+qu.
# Direct actual residual check independently against two-piece formula.
for h in range(2,6):
 for q in range(2,6):
  N=h*q
  for rem in range(q):
   for L in (3,4,5):
    if rem and L<4:continue
    B=h*q*L+rem
    fibres=[[q*L*a+res+q*u for u in range(L)] for a,res in product(range(h),range(q))]
    for x,y,z in product(range(N),repeat=3):
     vals={a+d-2*b for a,b,d in product(fibres[x],fibres[y],fibres[z])}
     D0=x//q+z//q-2*(y//q);R=x%q+z%q-2*(y%q)
     for c,cp in product((-1,0,1),repeat=2):
      num=rem*cp-c-R;D=h*cp-D0
      ok=(num%q==0 and (abs(D)<=1 or (D==2 and num//q==-2) or (D==-2 and num//q==2)))
      assert ok==(B*cp-c in vals)
      r['integer_transition_checks']+=1
def odd_edges(h,q):
 inv=pow(2,-1,q)
 if h%2==0:
  return [((a,t),(a+h//2,(t-inv)%q),F(1)) for a in range(h//2) for t in range(q)]
 shift=(h-1)//2
 E=[]
 for a,t in product(range(h),range(q)):
  b=(a+shift)%h;cp=1 if a>b else -1
  E.append(((a,t),(b,(t+cp*inv)%q),F(1,2)))
 return E
def even_edges(h,q):
 return [((h-1,t),(0,(t+1)%q),F(1)) for t in range(q)]
def realize(h,q,L,W,V,odd):
 n=len(W);B=h*q*L;cs=[0]
 for i in range(n-1):
  a,r=W[i];b,s=V[i]
  cs.append(0 if a==b else (1 if a>b else -1) if odd else (1 if b>a else -1))
 cs.append(0)
 assert any(cs)
 xx=[];yy=[];zz=[]
 for i in range(n):
  a,r=W[i];b,s=V[i]
  e=(a,r);f=(b,s)
  cats=(e,f,e) if odd else (e,e,f)
  def fib(t):
   a,r=t;return [q*L*a+r+q*u for u in range(L)]
  x,y,z=next((x,y,z) for x,y,z in product(*(fib(t) for t in cats)) if cs[i]+x+z-2*y==B*cs[i+1])
  xx.append(x);yy.append(y);zz.append(z)
 vals=[sum(a*B**i for i,a in enumerate(x)) for x in (xx,yy,zz)]
 assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
for h in range(2,11):
 for q in range(2,12):
  odd=bool(q%2)
  E=odd_edges(h,q) if odd else even_edges(h,q)
  if odd:
   assert len({frozenset((u,v)) for u,v,_ in E})==len(E)
   assert sum(w for u,v,w in E)==F(h*q,2)
   for t in product(range(h),range(q)):
    assert sum(w for u,v,w in E if t in (u,v))==1;r['odd_cover_controls']+=1
  else:
   for t in product(range(h),range(q)):
    covered=sum(w for u,v,w in E if t in (u,v))
    assert covered==(1 if t[0] in (0,h-1) else 0);r['even_cover_controls']+=1
   assert len(E)+(h-2)*q==(h-1)*q
  # Generate W,V via transformed combined paired symbols (a_i,r_(i+1)).
  for n in (2,3,4):
   for rep in range(8):
    aw=[];av=[];rw=[rng.randrange(q)];rv=list(rw)
    for i in range(n-1):
     u,v,_=rng.choice(E)
     if rng.randrange(2):u,v=v,u
     if i and rng.randrange(2):v=u
     aw.append(u[0]);av.append(v[0]);rw.append(u[1]);rv.append(v[1])
    top=rng.randrange(h);aw.append(top);av.append(top)
    W=list(zip(aw,rw));V=list(zip(av,rv))
    realize(h,q,3,W,V,odd);r['actual_AP_witnesses']+=1
Path('verified.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r,indent=2));print('EXACT REPLAY PASS')
