from pathlib import Path
from math import gcd,lcm
from itertools import product
import random,json
P=Path(__file__).resolve().parent

def prime_power_parts(q):
 a=3;out=[]
 while a*a<=q:
  if q%a==0:
   e=0
   while q%a==0:q//=a;e+=1
   out.append((a,e))
  a+=2
 if q>1:out.append((q,1))
 return out

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mul(a,v):return [a*x for x in v]
def sub(u,v):return [a-b for a,b in zip(u,v)]
def add(u,v):return [a+b for a,b in zip(u,v)]
def combine(a,u,b,v):return add(mul(a,u),mul(b,v))

def certify(weights,mods,R):
 t=len(weights);q=lcm(*mods);size=1
 for m in mods:size*=m
 assert t>=2*(size-1).bit_length()+3 and q%2
 if q==1:return [0]*t
 congruences=[]
 for p,e in prime_power_parts(q):
  pe=p**e
  localmods=[]
  for m in mods:
   a=1
   while m%p==0:m//=p;a*=p
   localmods.append(a)
  local=[tuple(a%m for a,m in zip(row,localmods)) for row in weights]
  zero=tuple(0 for _ in mods)
  pivots=[];seen={zero:()}
  for i,weight in enumerate(local):
   if weight in seen:continue
   pivots.append(i)
   seen={tuple((a+c*b)%m for a,b,m in zip(key,weight,localmods)):(*coeff,c)
         for key,coeff in seen.items() for c in range(pe)}
  kernel=[]
  for j,w in enumerate(local):
   if j in pivots:continue
   v=[0]*t;v[j]=1
   for i,c in zip(pivots,seen[w]):v[i]=-c
   assert all(sum(v[i]*local[i][k] for i in range(t))%m==0 for k,m in enumerate(localmods))
   kernel.append(v)
  # Keep integer lifts as integer combinations of kernel generators, so
  # orthogonalization mod p preserves exact p-primary weighted-sum zero.
  orth=[]
  while len(orth)<3:
   k=next((i for i,u in enumerate(kernel) if dot(u,u)%p),None)
   if k is None:
    pair=next(((i,j) for i in range(len(kernel)) for j in range(i+1,len(kernel))
               if dot(kernel[i],kernel[j])%p),None)
    assert pair is not None
    i,j=pair
    kernel[i]=add(kernel[i],kernel[j]);k=i
   u=kernel.pop(k);A=dot(u,u)%p
   assert A!=0
   orth.append(u)
   kernel=[sub(v,mul(dot(v,u)*pow(A,-1,p)%p,u)) for v in kernel]
   assert all(dot(v,u)%p==0 for v in kernel)
  assert all(dot(orth[i],orth[j])%p==0 for i in range(3) for j in range(i))
  diag=[dot(u,u)%p for u in orth]
  coeff=next(c for c in product(range(p),repeat=3)
             if any(c) and sum(a*x*x for a,x in zip(diag,c))%p==R%p)
  U=[sum(c*v[i] for c,v in zip(coeff,orth)) for i in range(t)]
  W=orth[next(i for i,c in enumerate(coeff) if c)]
  for j in range(1,e):
   pj=p**j
   assert (R-dot(U,U))%pj==0
   c=((R-dot(U,U))//pj)*pow(2*dot(U,W)%p,-1,p)%p
   U=add(U,mul(c*pj,W))
  k=next(i for i,a in enumerate(U)if a%p)
  for j in range(e,2*e):
   pj=p**j
   assert (R-dot(U,U))%pj==0
   c=((R-dot(U,U))//pj)*pow(2*U[k]%p,-1,p)%p
   U[k]+=c*pj
  assert dot(U,U)%pe**2==R%pe**2
  assert all(sum(U[i]*local[i][k] for i in range(t))%m==0 for k,m in enumerate(localmods))
  congruences.append((U,pe**2))
 result=[]
 for i in range(t):
  a=sum(U[i]*(q*q//m)*pow(q*q//m,-1,m) for U,m in congruences)%(q*q)
  if a%2:a+=q*q
  result.append(a)
 assert all(0<=x<2*q*q and x%2==0 for x in result)
 assert sum(x*x for x in result)%(q*q)==R%(q*q)
 assert all(sum(x*weights[i][k] for i,x in enumerate(result))%m==0 for k,m in enumerate(mods))
 return result

rng=random.Random(14220261226);checks=0;groups=[]
for mods in ((1,),(3,),(9,),(3,3),(5,9),(9,27),(3,3,3),(5,7),(3,9,5),(9,25),(3,3,9,5)):
 size=1
 for m in mods:size*=m
 t=2*(size-1).bit_length()+3;q=lcm(*mods)
 for mode in ('zero','random','sparse','repeated'):
  weights=[tuple(rng.randrange(m)for m in mods) for _ in range(t)]
  if mode=='zero':weights=[tuple(0 for _ in mods)]*t
  if mode=='sparse':weights=[a if i<len(mods) else tuple(0 for _ in mods) for i,a in enumerate(weights)]
  if mode=='repeated':weights=[weights[0]]*t
  targets=range(q*q) if q<=15 else [0,1,q-1,q,q+1,q*q-1]+[rng.randrange(q*q) for _ in range(30)]
  for R in targets:certify(weights,mods,R);checks+=1
  groups.append(dict(moduli=mods,mode=mode,reserve=t,exponent=q,targets=len(targets)))
out=dict(status='PASS',modular_zero_checksum_vector_checks=checks,group_cases=groups,scope='exact finite modular lemma controls, not asymptotic proof')
(P/'result-group.json').write_text(json.dumps(out,indent=2)+'\n','utf-8')
print({k:v for k,v in out.items() if k!='group_cases'})
