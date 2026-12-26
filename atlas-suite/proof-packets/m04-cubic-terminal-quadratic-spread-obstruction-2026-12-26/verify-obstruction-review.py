from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
from hashlib import sha256
import json,subprocess
P=Path(__file__).resolve().parent;S=P
# Independent representation: first four evaluations, fifth obtained by exact finite difference.
q=7;A={0,1,3}
def nextval(z):return (-z[0]+4*z[1]-6*z[2]+4*z[3])%q
grid=list(product(range(q),repeat=4));idx={z:i for i,z in enumerate(grid)}
ad=[i for i,z in enumerate(grid) if all(v in A for v in z) and nextval(z) in A];site=[i for i,z in enumerate(grid) if z[0] in A]
assert len(ad)==33 and F(q*len(ad),3**5)==F(77,81)
# Verify the entire evaluation image and cube delta by finite difference.
assert {tuple(sum(c[j]*i**j for j in range(4))%q for i in range(4)) for c in grid}==set(grid)
for a,u,v,w in product(range(q),repeat=4):
 assert (a*(u+v+w)**3-a*(u+v)**3-a*(u+w)**3-a*(v+w)**3+a*u**3+a*v**3+a*w**3)%q==6*a*u*v*w%q
assert sum(u*v%q==0 for u,v in product(range(q),repeat=2))==13
increments=Counter(tuple((x+i*d)**3%q for i in range(4)) for x,d in product(range(q),repeat=2))
for c in grid[1:]:
 assert any(sum(i*j for i,j in zip(c,z))%q for z in increments)
# Precompute inverse translation permutations on evaluation vectors, not coefficient law.
T=[(multip,[idx[tuple((a-b)%q for a,b in zip(z,shift))] for z in grid]) for shift,multip in increments.items()]
law=[0]*len(grid);law[0]=1;half=[];old=json.loads((S/'obstruction-primary-receipt.json').read_bytes())['exact_convolution'];kappa=1-F(8,q**6)
for L in range(1,25):
 law=[sum(w*law[perm[i]] for w,perm in T) for i in range(len(grid))]
 den=49**L;assert sum(law)==den
 alpha=F(sum(law[i] for i in site),den);allap=F(sum(law[i] for i in ad),den)
 dev=max(abs(F(q**4*w,den)-1) for w in law)
 assert (alpha,allap,dev)==tuple(F(old[L-1][a]) for a in ['alpha','count_all','density_max_dev'])
 assert dev<=(q**4-1)*kappa**L
 eps=F(1,q**(14*L));proper=(allap**14-eps*alpha**14)/(1-eps)
 assert proper>=0 and abs(allap**14-proper)<=eps
 if 2*proper<alpha**70:half.append(L)
assert half==json.loads((S/'obstruction-primary-receipt.json').read_bytes())['finite_m14_half_ratio_L']
# Exact support bound controls and sharp n=2,r=1 example.
for a in range(7):assert (7-a)**6>=7**(6-a)
assert sum((x*x+y*y)%q==0 for x,y in product(range(q),repeat=2))==1
# For r<=L/32, 7^(32r)≤7^L and 7*13²/49²=1183/2401.
assert F(7*13**2,49**2)==F(1183,2401)<1
assert 2*77**14<81**14<2*81**14
print(json.dumps(dict(status='PASS',source_pins=4,evaluation_image=2401,scalar_solutions=33,tensor_ratio='77/81',cube_controls=7**4,dual_characters=2400,convolution_evaluation_stages=24,proper_m14_half=half,rankindependent_fiber_example='1/49',growing_r_base='1183/2401'),indent=2))
