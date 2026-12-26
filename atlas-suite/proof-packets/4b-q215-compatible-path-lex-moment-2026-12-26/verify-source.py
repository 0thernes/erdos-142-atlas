from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
from hashlib import sha256
import json,subprocess,math
P=Path(__file__).parent
import argparse
parser=argparse.ArgumentParser(description="Exact source-linked graph, path and moment replay; provide immutable public source bytes.")
parser.add_argument("--source", type=Path, required=True)
args=parser.parse_args()
S=P
raw=args.source.read_bytes()
assert sha256(raw).hexdigest()=="51a59b80579860c8f32cbb1dbbcd029a4c7cf5e18c80e4bf2dda7c57048f908b"
a=json.loads(raw)['kernel_17_topo']; assert len(set(map(tuple,a)))==17
PPS=(5,43)
words={d:list(product(range(17),repeat=d)) for d in (1,2)}
def coord(w,p,j):
 return sum(a[i][j]*p**(2*k) for k,i in enumerate(w))
def sq(delta,p,e):
 delta%=p**(2*e)
 if not delta:return True
 while delta% (p*p)==0:delta//=p*p
 return delta%p in {i*i%p for i in range(1,p)}
def ok(x,y,j):
 p=PPS[j];return sq(coord(y,p,j)-coord(x,p,j),p,len(x))
def edges(d):
 w=words[d];c=[tuple(coord(x,p,i) for i,p in enumerate(PPS)) for x in w]
 return {(i,j) for i,x in enumerate(c) for j,y in enumerate(c) if i!=j and all(sq(v-u,p,d) for u,v,p in zip(x,y,PPS))}
E={d:edges(d) for d in (1,2)}
assert tuple(map(len,E.values()))==(78,21432)
assert all(i<j and any(a[x][1]!=a[y][1] for x,y in zip(words[d][i],words[d][j])) for d in E for i,j in E[d])
# Check all possible shared free lifts at one digit, independently by modular-square set.
qrfull=[{x*x%(p*p) for x in range(p*p)} for p in PPS]
for j,p in enumerate(PPS):
 for x,y,v in product(range(17),range(17),range(p)):
  u=a[x][j]+v*p;z=a[y][j]+v*p
  assert ok((x,),(y,),j)==((z-u)%(p*p) in qrfull[j])
base=[(0,2,4,6,8,9,10,11,13,15),(1,3,4,6,8,9,10,11,12,14,16),(1,3,5,7,8,9,10,11,12,14,16)]
d2=json.loads((S/'candidate-2block.json').read_bytes())
paths={1:base,2:[x['path'] for x in d2['weights']]}
weights={1:[9,1,10],2:[x['weight'] for x in d2['weights']]}
coverage={}
for d in paths:
 c=Counter()
 for path,w in zip(paths[d],weights[d]):
  assert len(set(path))==len(path)>0 and w>0
  assert all((i,j) in E[d] for i,j in zip(path,path[1:]))
  assert ok(words[d][path[-1]],words[d][path[0]],0)
  for v in path:c[v]+=w
 assert len(c)==17**d
 coverage[d]=[F(c[i],sum(weights[d])) for i in range(17**d)]
# Factor all adjacency cases by blocks, verify physical transitions with independent p-adic test.
trans=boundary=0
for r,t in product((1,2),repeat=2):
 for U,V in product(paths[r],paths[t]):
  X=[words[r][i] for i in U];Y=[words[t][j] for j in V]
  trans+=len(X)*len(Y)-1
  for x,z in zip(X,X[1:]):
   xx=x+Y[-1];zz=z+Y[0]
   assert all(ok(xx,zz,j) for j in (0,1));boundary+=1
  assert ok(X[-1]+Y[-1],X[0]+Y[0],0)
assert trans==4795616
assert (4,6) in E[1] and not ok((16,),(0,),0) and (4*17+16,6*17) not in E[2]
assert (0,2) in E[1] and (2,7) in E[1] and (0,7) not in E[1]
# Alternate dyadic root using integer-scaled quotient and monotone Newton.
def root_floor(N,k):
 x=1<<((N.bit_length()+k-1)//k)
 while True:
  y=((k-1)*x+N//x**(k-1))//k
  if y>=x:return x
  x=y
D=1<<52
def roots(x,k):
 N=x.numerator*D**k//x.denominator;m=root_floor(N,k)
 assert m**k<=N<(m+1)**k
 return F(m,D),F(m+1,D)
T=sum(roots(1/p,36)[1] for p in coverage[1]);assert T.numerator**9000<215**4773*T.denominator**9000
w=json.loads((S/'candidate-widths.json').read_bytes());W=w['W'];den=w['D'];ends=[0]*17
for j in range(17):
 ends[j]=W[j]+max((ends[i] for i,k in E[1] if k==j),default=0)
assert max(ends)==999996<=den
Z=sum(roots(F(x,den),38)[0] for x in W);assert Z.numerator**5000>215**2581*Z.denominator**5000
# Alternate 56-term log, 30-term exp with outward fixed-point rounding.
L=1<<90
def lower(x):return F(x.numerator*L//x.denominator,L)
def upper(x):return -lower(-x)
def local(x):
 assert 1<=x<=2
 t=(x-1)/(x+1);s=sum(t**(2*i+1)*F(2,2*i+1) for i in range(56))
 return lower(s),upper(s+2*t**113/(113*(1-t*t)))
l2,u2=local(F(2))
def log(x):
 k=0
 while x<1:x*=2;k-=1
 while x>=2:x/=2;k+=1
 l,u=local(x)
 return lower(l+k*(l2 if k>=0 else u2)),upper(u+k*(u2 if k>=0 else l2))
def expupper(x):
 assert 0<=x<1
 s=sum(x**i/math.factorial(i) for i in range(30))
 return upper(s+x**30/math.factorial(30)/(1-x/31))
f=F(663,25000);alpha=F(758076596813,10**12)
U={d:(1-f)*log(sum(expupper(f/(1-f)*log(1/p)[1]) for p in coverage[d]))[1] for d in (1,2)}
b=(2*alpha-1)*log(F(215))[0]
res=(2*b-U[2],3*b-U[1]-U[2]);assert all(x>0 for x in res)
old=json.loads((S/'primary-receipt.json').read_bytes())['tight_log_reserves_lower_at_scale_2^80']
new=[int(x*2**80) for x in res];assert all(v>=u for v,u in zip(new,old))
print(json.dumps(dict(status='PASS',base_edges=78,two_word_edges=21432,shared_free_controls=17**2*48,lex_factorized_transitions=trans,boundary_checks=boundary,root_bits=52,log_bits=90,log_reserve_at_2pow80=new,span=max(ends)),indent=2))
