from itertools import product, permutations
from fractions import Fraction as F
import random,json
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x):return x[0],-x[1]
def norm(x):return x[0]*x[0]+x[1]*x[1]
def prod(xs):
    z=(1,0)
    for x in xs:z=mul(z,x)
    return z
def add(xs):
    i=j=0
    for a,b in xs:i+=a;j+=b
    return i,j
N=5
def cube(f,d):
    val=add(prod(conj(f[(x+sum(h[i] for i in range(d) if bit>>i&1))%N]) if bit.bit_count()%2 else f[(x+sum(h[i] for i in range(d) if bit>>i&1))%N] for bit in range(1<<d)) for x,*h in product(range(N),repeat=d+1))
    assert val[1]==0 and val[0]>=0
    return val[0]
def lam(fs):
    return add(prod(fs[i][(x+i*y)%N] for i in range(4)) for x,y in product(range(N),repeat=2))
r=random.Random(132026); checked=0
for rep in range(31):
    fs=[[(r.randrange(-2,3),r.randrange(-2,3)) if r.randrange(3) else (0,0) for x in range(N)] for i in range(4)] if rep else [[(i+1,0)]*N for i in range(4)]
    v=norm(lam(fs))**4
    l2=[sum(map(norm,f)) for f in fs]
    cubes2=[cube([(norm(z),0) for z in f],2) for f in fs]
    cubes3=[cube(f,3) for f in fs]
    for a,b,c,g in permutations(range(4)):
        rhs=N*l2[a]**4*l2[b]**4*cubes2[c]*cubes3[g]
        assert v<=rhs
        if not rep:assert v==rhs
        checked+=1
# All scalar telescoping coefficient comparisons after exact even powers.
density=0
for n in range(1,101):
 for j in range(1,n+1):
    al=F(j,n)
    # alpha^(5/2) <= alpha, and all other terms <= alpha.
    assert al**5<=al**2 and al**3<=al and al**2<=al
    density+=1
assert F(26,25)**4+F(26,25)/625 < F(27,25)**4
assert F(26,25)**2*F(27,25)<F(11,10)**2
assert F(11,25)<F(12,25) and F(11,75)<F(4,25)
# Rank reduction and our stronger graph's cheaper affine witness budget.
rank=0
for R in range(1,200):
    C=min(R,(R-1)//2+2)
    for k in range(R):
        assert min(k+1,k//2+2)<=C
        rank+=1
escape=0
for r in range(1,101):
 for d in range(21):
    m=r+3;R=4*r+2*d+18;CR=min(R,(R-1)//2+2)
    assert m+1<=CR and 2*m<R and F(31,125)>F(11,10)*F(1,5)
    escape+=1
out={"independent_gaussian_integer_permuted_CS":checked,"density_power_controls":density,"rank_budget_controls":rank,"stronger_graph_affine_escape_controls":escape}

print(json.dumps(out,sort_keys=True))
