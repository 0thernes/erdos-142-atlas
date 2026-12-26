from pathlib import Path
from math import gcd,isqrt
from collections import defaultdict
from itertools import product
import json,random
P=Path(__file__).resolve().parent

def squares_mod(q):
 m=q*q
 sq={x*x%m:x for x in range(m)}
 pair={}
 for u,a in sq.items():
  for v,b in sq.items():
   pair.setdefault((u+v)%m,(a,b))
 out={}
 for t in range(m):
  for v,c in sq.items():
   if (t-v)%m in pair:
    out[t]=(*pair[(t-v)%m],c);break
  assert t in out and sum(a*a for a in out[t])%m==t
 return out

def four(s):
 assert s>=0
 for a in range(isqrt(s),-1,-1):
  r=s-a*a
  for b in range(isqrt(r),-1,-1):
   t=r-b*b
   for c in range(isqrt(t)+1):
    d=isqrt(t-c*c)
    if c*c+d*d==t:return a,b,c,d
 raise AssertionError('four square')

def even_rep(a,m):
 a%=m
 return a if a%2==0 else a+m

def val(w,B):return sum(d*B**i for i,d in enumerate(w))
def sq(w):return sum(d*d for d in w)
def valid(w,B):
 p=0
 for x in w:
  lo=B//4 if p else 0
  if not lo<=x<lo+3*B//4:return False
  p=x%2
 return p==0

# Literal prior reflected local gadget.
M0=4096;B=4*M0;m=8;g=[32]*m;y=[3*M0-128]*m;S=sum(z*z for z in g);D=2*S//M0
a=2*(M0//6);b=a+B//2;d=M0;pe=M0;po=M0+1
X=[a+D,b,b+1,d]+[v+2*z for v,z in zip(y,g)]+[v-2*z for v,z in zip(y,g)]
Y=[b+D,a,b+1,d]+y+y
Z=[a+D,b+1,b,d]+[v-2*z for v,z in zip(y,g)]+[v+2*z for v,z in zip(y,g)]
pos=[[pe]+v+[pe] for v in (X,Y,Z)]
neg=[[po]+[B-1-x for x in v]+[pe] for v in (X,Y,Z)]
K=len(pos[0])
for W in (pos,neg):
 assert all(valid(w,B)for w in W) and len(set(map(sq,W)))==1 and val(W[0],B)+val(W[2],B)==2*val(W[1],B) and val(W[0],B)!=val(W[2],B)

def generators(w,q):
 d=q;J=[]
 for i,a in enumerate(w):
  nxt=gcd(d,a)
  if nxt<d:J.append(i);d=nxt
 return J,d

def solve(w,J,q):
 states={0:()}
 for j in J:
  states={(r+w[j]*a)%q:(*v,a) for r,v in states.items() for a in range(q)}
 return states

def signature_prefix(w,q,n,J,slots=12):
 candidates=[k for k in range(slots) if not any(k*K<=j<(k+1)*K for j in J)]
 sig=[]
 for slot in candidates:
  start=slot*K
  sig.append(tuple(sum(w[start+i]*(pos[e][i]-pos[1][i]) for i in range(K))%q for e in (0,2)))
 bins={};best=None
 for mask in range(1<<len(candidates)):
  lab=tuple(sum(sig[i][j] for i in range(len(candidates)) if mask>>i&1)%q for j in range(2))+(mask.bit_count(),)
  if lab not in bins:bins[lab]=mask
  else:
   other=bins[lab];dist=(other^mask).bit_count()
   if best is None or dist>best[0]:best=(dist,other,mask)
 assert best and best[0]>0
 _,u,v=best
 W=[[None]*n for _ in range(3)];active=[]
 signs=[]
 for idx,slot in enumerate(candidates):
  sign=(u>>idx&1)-(v>>idx&1)
  if not sign:continue
  signs.append(sign);start=slot*K;active.extend(range(start,start+K))
  block=pos if sign==1 else neg
  for i in range(3):W[i][start:start+K]=block[i]
 assert sum(signs)==0
 F=lambda word:sum(w[i]*word[i] for i in active)%q
 assert len(set(map(F,W)))==1
 Qs=[sum(word[i]**2 for i in active) for word in W]
 assert len(set(Qs))==1
 return W,set(active),F(W[0]),Qs[0],best[0]

def padding(q,w,n,J,active,prefix,L0,Q0,target,Q,mods):
 W=[list(t) for t in prefix]
 def put(i,x):
  assert i not in active and all(t[i] is None for t in W)
  for t in W:t[i]=x
 tail=list(range(12*K,n))
 cluster=next(list(range(i,i+4)) for i in tail[:-3] if all(j not in J for j in range(i,i+4)))
 # B divisible8, M0 even; four common intersection digits reset.
 for k,j in enumerate(cluster):put(j,M0+(k<(Q-Q0)%4))
 F0=(L0+sum(w[j]*W[0][j] for j in cluster))%q
 g=solve(w,J,q)
 for j,a in zip(J,g[(target-F0)%q]):put(j,even_rep(a,q))
 groups=defaultdict(list)
 for j in tail:
  if W[0][j] is None:groups[w[j]%q].append(j)
 js=next(v[:6] for v in groups.values() if len(v)>=6)
 current=sum(x*x for x in W[0] if x is not None)
 a,b,c=mods[((Q-current)*pow(2,-1,q*q))%(q*q)] if q>1 else (0,0,0)
 for j,z in zip(js,(a,-a,b,-b,c,-c)):put(j,even_rep(z,q*q))
 current=sum(x*x for x in W[0] if x is not None)
 U=Q-current
 assert U%(4*q*q)==0 and U>0
 left=[i for i,x in enumerate(W[0]) if x is None]
 reserve=[j for j in tail if W[0][j] is None][:4]
 assert len(reserve)==4
 free=[j for j in left if j not in reserve]
 # Exact finite test picks a common amplitude on 2q grid just below threshold.
 # This does not emulate asymptotic interval count (finite B smaller than n²q).
 a=2*q*isqrt((U-B*B//8)//(len(free)*4*q*q))
 for j in free:put(j,a)
 rem=U-len(free)*a*a
 # Rounding on the main grid can be larger at this finite B. Raise some one-step
 # amplitudes until the residual is in the asymptotic target range.
 step=(a+2*q)**2-a*a
 for j in free:
  if rem<B*B//4 or rem-step<B*B//16:break
  for t in W:t[j]=a+2*q
  rem-=step
 assert 0<=rem<B*B//3 and rem%(4*q*q)==0
 for j,z in zip(reserve,four(rem//(4*q*q))):put(j,2*q*z)
 assert all(valid(t,B)for t in W)
 assert len(set(map(sq,W)))==1 and sq(W[0])==Q
 vals=[val(t,B)for t in W]
 assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
 assert all(sum(x*y for x,y in zip(w,t))%q==target for t in W)
 return len(free),rem

rng=random.Random(14220261226);mods={q:squares_mod(q) for q in range(1,32,2)}
checks=[]
for q in (1,3,5,9,15,21,31):
 n=12*K+10*q+70
 for mode in ('allzero','random','rare','proper-subgroup'):
  w=[rng.randrange(q) for _ in range(n)] if mode=='random' else [0]*n
  if mode=='rare':w[0]=1%q # reserve excludes first candidate block
  if mode=='proper-subgroup':
   div=next((p for p in range(2,q) if q%p==0),q)
   w=[(rng.randrange(q)*div)%q for _ in range(n)]
  J,d=generators(w,q)
  assert len(J)<=q.bit_length()
  prefix,active,L0,Q0,A=signature_prefix(w,q,n,J)
  labels=list(range(0,q,d))
  for target in labels:
   for residue in (0,1,2,3):
    Q=5*n*B*B//16+residue
    free,rem=padding(q,w,n,J,active,prefix,L0,Q0,target,Q,mods[q])
    checks.append(dict(q=q,mode=mode,n=n,target=target,residue=residue,activeBlocks=A,free=free,residual=rem))
out=dict(status='PASS',modular_square_residues=sum(map(len,mods.values())),actual_selected_target_AP_checks=len(checks),controls=checks,scope='finite exact controls; analytical exponent in README')
(P/'result.json').write_text(json.dumps(out,indent=2)+'\n','utf-8')
print({k:v for k,v in out.items() if k!='controls'})
