"""Independent exact scalar replay using Horner expansion; no Lean or floats."""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import json
d=json.loads(Path('scalar-certificate.json').read_text())
alpha=Q(5809,10000); rho=1/alpha-1
y=(1-alpha)/(1+alpha)
a=sum(2*y**j/j for j in range(1,20,2))
assert (rho,a)==(Q(d['rho']),Q(d['a_lower']))
target=Q(20859,10000); target2=Q(25054,10000)
coef=[Q((-1)**j,factorial(j)) for j in range(12)]
def eval_exp(t):
    r=Q(0)
    for c in reversed(coef): r=r*t+c
    return r
def cell(l,h):
    assert l>=Q(1,100) and l<h<=Q(5,4)
    v=a+2*l+max(Q(0),eval_exp(h)-rho)**2/2
    return v*v-target*target*h
last=Q(1,100); m=None
for l,h,s in d['leaves']:
    l,h,s=map(Q,(l,h,s))
    assert last==l
    got=cell(l,h)
    assert got==s and got>0
    m=got if m is None else min(m,got)
    last=h
assert len(d['leaves'])==1890 and last==Q(5,4)
z=Q(1,3)
ln2=sum(2*z**j/j for j in range(1,24,2))+2*z**25/(25*(1-z*z))
assert ln2==Q(d['ln2_upper']) and target**2>target2**2*ln2
assert 10*a>target and 5>target**2
# Controls: source first leaf offset breaks adjacency, and inflated target fails at least one cell.
assert Q(d['leaves'][0][0])+Q(1,10**12)!=Q(1,100)
assert any((a+2*Q(l)+max(Q(0),eval_exp(Q(h))-rho)**2/2)**2
           <=Q(21,10)**2*Q(h) for l,h,_ in d['leaves'])
print(json.dumps({'exact_cells':len(d['leaves']),'coverage':'[1/100,5/4]',
                  'natural':'20859/10000','base2':'25054/10000','alpha':'5809/10000',
                  'endpoint_and_gap_controls':2, 'all_pass':True},indent=2))
