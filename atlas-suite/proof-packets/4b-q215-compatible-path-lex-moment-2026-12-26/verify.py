from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import json,math
P=Path(__file__).parent;S=P
base=[(0,2,4,6,8,9,10,11,13,15),(1,3,4,6,8,9,10,11,12,14,16),(1,3,5,7,8,9,10,11,12,14,16)]
d2=json.loads((S/'candidate-2block.json').read_bytes())
paths={1:base,2:[x['path'] for x in d2['weights']]}
weights={1:[9,1,10],2:[x['weight'] for x in d2['weights']]}
coverage={}
for d in paths:
 c=Counter()
 for path,w in zip(paths[d],weights[d]):
  assert len(set(path))==len(path)>0 and w>0
  assert all(i<j for i,j in zip(path,path[1:]))
  for v in path:c[v]+=w
 assert set(c)==set(range(17**d))
 coverage[d]=[F(c[i],sum(weights[d])) for i in range(17**d)]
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
w=json.loads((S/'candidate-widths.json').read_bytes());W=w['W'];den=w['D']
assert len(W)==17 and all(0<x<=den for x in W)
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
print(json.dumps(dict(status='PASS arithmetic only; actual source graph/physical feasibility require verify-source.py',coverage=[len(coverage[1]),len(coverage[2])],root_bits=52,log_bits=90,log_reserve_at_2pow80=new),indent=2))
