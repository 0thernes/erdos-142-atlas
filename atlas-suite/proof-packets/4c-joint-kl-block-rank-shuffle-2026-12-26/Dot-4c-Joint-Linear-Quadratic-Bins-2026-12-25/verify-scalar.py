"""Independent integer/rational replay of the sealed scalar certificate."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
import json
d=json.loads(Path('scalar-certificate.json').read_text())
a=F(d['a_lower']);rho=F(d['rho']);target=F(d['target'])
assert a==2*sum((F(3,22)**(2*j+1)/F(2*j+1) for j in range(6)),F(0))
assert rho==F(6,19) and target==F(209,100)
assert 10*a>target and F(9,2)>target*target
last=F(1,100);checks=0
for ls,hs,slack in d['leaves']:
    l,h=F(ls),F(hs);assert l==last and l<h<=F(1,2);last=h
    L,E=l.numerator,l.denominator;H,D=h.numerator,h.denominator
    p=sum((-1)**k*(factorial(9)//factorial(k))*(2*H)**k*D**(9-k) for k in range(10))
    q=factorial(9)*D**9
    assert F(p,q)==sum(((-1)**k*(2*h)**k/F(factorial(k)) for k in range(10)),F(0))
    Rn=max(0,19*p-6*q);Rd=19*q;An,Ad=a.numerator,a.denominator
    Nn=2*An*E*Rd**2+6*L*Ad*Rd**2+Ad*E*Rn**2
    Nd=2*Ad*E*Rd**2
    assert F(Nn,Nd)==a+3*l+max(F(0),F(p,q)-rho)**2/2
    assert Nn**2*100**2*D>209**2*H*Nd**2
    assert F(Nn,Nd)**2-target**2*h==F(slack)>0
    checks+=1
assert last==F(1,2)
x=F(1,3);ln=2*sum((x**(2*j+1)/F(2*j+1) for j in range(12)),F(0))+2*x**25/(25*(1-x*x))
assert ln==F(d['ln2_upper'])
assert 209**2*ln.denominator>251**2*ln.numerator
print(json.dumps(dict(integer_cell_checks=checks,coverage='[1/100,1/2]',
                     scalar_natural_lower='209/100',base_two_lower='251/100',
                     maximum_support_density='19/25'),indent=2))
