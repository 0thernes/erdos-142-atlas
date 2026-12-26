from pathlib import Path
from itertools import product
import random,math,json,hashlib
O=Path(__file__).parent;man=json.loads((O/'verified-source-manifests.json').read_text(encoding='utf8'))
# Original manifest hashes were verified in the independent review. The public-portable replay runs the same mathematical controls below, without accessing external folders.
# Independent four-square decomposition via pair dictionary and complement, deterministic.
def four(x):
 a=math.isqrt(x);d={}
 for i in range(a+1):
  for j in range(math.isqrt(x-i*i)+1):d[i*i+j*j]=(i,j)
 for z,(i,j) in d.items():
  if x-z in d:return i,j,*d[x-z]
 raise AssertionError(x)
def valid(w,B,st):
 M=B//4
 for x in w:
  if not (0<=x<3*M if st==0 else M<=x<B):return False
  st=x%2
 return True
def value(w,B):return sum(x*B**j for j,x in enumerate(w))
def sq(w):return sum(x*x for x in w)
def parity(w):return tuple(x%2 for x in w)
def check(W,B,st,t=None,proper=True):
 X,Y,Z=W;assert all(valid(w,B,st) for w in W);assert value(X,B)+value(Z,B)==2*value(Y,B);assert (not proper or X!=Z);assert sq(X)==sq(Y)==sq(Z);assert t is None or sq(X)==t
# Independent explicit construction of oriented capped-tail local AP. Different four-square method.
def gadget(B,o,tail=(0,0,0,0),st=0,extended=False):
 M=B//4; e=tuple(t^st for t in tail) if extended else tail;W=[[2,2*M,2*M+1,M],[2*M+2,0,2*M+1,M],[2,2*M+1,2*M,M]]
 if o:
  for w in W:w[1]+=1;w[2]+=1
 g=four(M//2 if o else M)
 for j,u in enumerate(g):
  v=(2*M+e[j]) if extended else M
  W[0]+=[v+2*u,v-2*u];W[1]+=[v,v];W[2]+=[v-2*u,v+2*u]
 if st:W=[[B-1-x for x in w] for w in W]
 check(W,B,st);assert len(set(sum(w) for w in W))==1;assert parity(W[0])==parity(W[1]) and parity(W[2])!=parity(W[1]);return W
rng=random.Random(20261226);lc=0
for B in (256,264,280,512,1024):
 for o,st,tail in product(range(2),range(2),product(range(2),repeat=4)):
  W=gadget(B,o,tail,st,True);M=B//4;assert all(w[-1]%2==tail[-1] for w in W);assert all(sum(parity(w))==sum(parity(W[0])) for w in W);lc+=1
# Exhaust all 8192 pairs of incoming state and parity block; equivalence classes via direct tuple mapping.
counts=[]
for st in range(2):
 P=tuple(x^st for x in (0,0,1,0));Q=tuple(x^st for x in (0,1,0,0));groups={}
 for b in product(range(2),repeat=12):
  key=(P+b[4:]) if b[:4] in (P,Q) and all(b[k]==b[k+1] for k in (4,6,8,10)) else b
  groups.setdefault(key,[]).append(b)
 assert len(groups)==4080 and sum(len(x)==2 for x in groups.values())==16
 assert all(len(set((q[-1],sum(q)) for q in v))==1 for v in groups.values());counts.append({'state':st,'classes':len(groups),'paired':16})
# Exact full padding, choose targets across endpoints, arbitrary profile classes.
def fill(W,B,n,t,st,extension):
 M=B//4;prefix=len(W[0]);assert all(len(w)==prefix for w in W);s=sq(W[0]);assert all(sq(w)==s for w in W);k=sum(parity(W[0]));assert all(sum(parity(w))==k for w in W);j=(t-k)%4;suf=([M] if extension else [])+[x for i in range(j) for x in (1,M)];R=t-s-sq(suf);assert R>=0 and R%4==0;K=(3*M-2)//2;h,r=divmod(R//4,K*K);suf+=[2*K]*h+[2*x for x in four(r)];assert len(suf)<=n-prefix;suf+=[0]*(n-prefix-len(suf));out=[w+suf for w in W];check(out,B,0,t,W[0]!=W[2]);expected=([0] if extension else [])+[x for i in range(j) for x in(1,0)]+[0]*(n-prefix-(1 if extension else 0)-2*j);assert list(parity(suf))==expected;return out
full=0
for B,n in product((256,264,512),(96,97,143)):
 r=n//48
 for t in ((n*B*B+3)//4,(n*B*B)//3):
  for u,v in product(product(range(2),repeat=r),repeat=2):
   W=[[] for k in range(3)]
   for o,z in zip(u,v):
    b=gadget(B,o);b=b if o!=z else [b[1]]*3
    for k in range(3):W[k]+=b[k]
   fill(W,B,n,t,0,False);full+=1
ext=0
for B,n in product((256,264),(96,143,192)):
 for j in range(25):
  r=n//48;W=[[] for k in range(3)];st=0
  for i in range(r):
   if rng.randrange(2):b=gadget(B,rng.randrange(2),tuple(rng.randrange(2) for k in range(4)),st,True)
   else:
    bits=[rng.randrange(2) for k in range(12)];w=[2*(B//4)+e for e in bits];b=[w]*3
   st=b[0][-1]%2
   for k in range(3):W[k]+=b[k]
  t=rng.randint((9*n*B*B+31)//32,n*B*B//3);fill(W,B,n,t,st,True);ext+=1
# Direct state-DP residue representability, not the source's diagonalization lift. Exhaust all norm residues for small odd groups.
dp=[]
for mods in ((1,),(3,),(5,),(9,),(3,3),(9,3),(3,5)):
 q=math.lcm(*mods);N=math.prod(mods);t=2*math.ceil(math.log2(N))+3
 for mode in ('zero','random','repeated','sparse'):
  if mode=='zero':ws=[tuple(0 for x in mods)]*t
  elif mode=='repeated':ws=[tuple(rng.randrange(x) for x in mods)]*t
  elif mode=='sparse':ws=[tuple((1 if j==i and x>1 else 0) for i,x in enumerate(mods)) for j in range(t)]
  else:ws=[tuple(rng.randrange(x) for x in mods) for j in range(t)]
  states={(tuple(0 for _ in mods),0)}
  for w in ws:
   options={(tuple(x*y%m for y,m in zip(w,mods)),x*x%(q*q)) for x in range(q*q)}
   new={(tuple((a+b)%m for a,b,m in zip(g,h,mods)),(r+s)%(q*q)) for g,r in states for h,s in options}
   states=new
  zero=tuple(0 for _ in mods);assert all((zero,k) in states for k in range(q*q));dp.append({'moduli':mods,'mode':mode,'positions':t,'states':len(states),'norm_residues':q*q})
res={'source_manifests':man,'local_block_checks':lc,'quotient_classes':counts,'full_cube_target_checks':full,'extension_full_pair_checks':ext,'group_dp':dp,'group_norm_residues_checked':sum(x['norm_residues'] for x in dp),'status':'PASS'};(O/'independent-controls.json').write_text(json.dumps(res,indent=2)+'\n',encoding='utf8');print({k:v for k,v in res.items() if k not in ('source_manifests','group_dp')})
