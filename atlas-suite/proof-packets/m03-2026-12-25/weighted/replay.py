from itertools import product,permutations
from pathlib import Path
import random,json,math
rng=random.Random(14203)
def W0(g):return sum(a*a for a in g)
def W1(g,t):
 p=len(g);return sum((g[x]*g[(x+t*h)%p])**2 for h,x in product(range(p),repeat=2))
def W2(g,t,u):
 p=len(g);return sum((g[x]*g[(x+t*h)%p]*g[(x+u*k)%p]*g[(x+t*h+u*k)%p])**2 for h,k,x in product(range(p),repeat=3))
def U3(g):
 p=len(g);return sum(math.prod(g[(x+e*a+f*b+i*c)%p] for e,f,i in product((0,1),repeat=3)) for x,a,b,c in product(range(p),repeat=4))
def F(gs,s):
 p=len(gs[0]);return sum(math.prod(gs[j][(x+s[j]*d)%p] for j in range(4)) for x,d in product(range(p),repeat=2))
checks=0; cubes=0; sharp_mass=0; rational=0
for p,count in [(5,180),(7,120),(11,40)]:
 for _ in range(count):
  Q=rng.choice((1,2,3))
  gs=[[rng.randint(-Q,Q) for _ in range(p)] for _ in range(4)]
  if rng.randrange(2):
   for g in gs:
    for i in range(p):
     if rng.randrange(2):g[i]=0
  s=rng.sample(range(p),4)
  A=W0(gs[0]); B=W1(gs[1],(s[1]-s[0])%p); C=W2(gs[2],(s[2]-s[0])%p,(s[2]-s[1])%p)
  u=U3(gs[3]); cubes+=p**4
  f=F(gs,s)
  assert u>=0
  assert B==W0(gs[1])**2
  assert C<=W0(gs[2])**3*Q**2
  assert f**8 <= A**4*B**2*C*p*u
  M=max(map(W0,gs[:3]))
  assert f**8 <= M**11*p*u*Q**2
  checks+=1; rational+=Q>1
  sharp_mass+=C==W0(gs[2])**3*Q**2
# Independent exact check every slope permutation F5 on a fixed nonuniform signed fixture.
gs=[[1,0,-1,0,1],[0,1,1,0,-1],[1,1,0,-1,0],[1,-1,0,0,1]]
u=U3(gs[3])
for s in permutations(range(5),4):
 A=W0(gs[0]); B=W1(gs[1],(s[1]-s[0])%5); C=W2(gs[2],(s[2]-s[0])%5,(s[2]-s[1])%5)
 assert F(gs,s)**8<=A**4*B**2*C*5*u
 checks+=1
# Scope mutations.
assert W1([1,0,0,0,0],0)>W0([1,0,0,0,0])**2
assert W2([2]*5,1,2)>W0([2]*5)**3
# Arithmetic pipeline, exactly from source constants.
assert 32*4*10*12==15360
assert 21*4*10*12==10080
assert 10080+21==10101
assert 2*10080==20160
assert 56702+10101+18+1==66822
count=0
for n in range(2,501):
 for a in range(1,n+1):
  D=n//a+1; P=4*n+1
  assert D*a<=P
  # exponent identity and positivity; avoid constructing >100k large powers
  assert D**32*a**11==D**21*(D*a)**11<=D**21*P**11
  count+=1
r={'weighted_and_full_cauchy_checks':checks,'rational_scale_fixtures':rational,'cube_terms':cubes,'exact_integer_density_budget_checks':count,'sharp_mass_fixtures':sharp_mass,'negative_controls':2,'old_u3_power':32,'new_u3_power':21,'old_final_K':15400,'new_final_K':10102,'old_C_log2':72200,'new_C_log2':66822}
Path('replay.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
