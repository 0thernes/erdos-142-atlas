from fractions import Fraction as F
from pathlib import Path
from math import factorial
import json
d=json.loads(Path('scalar-certificate.json').read_text())
a=F(d['a_lower']);rho=F(d['rho']);target=F(d['target'])
x=F(4191,15809)
assert a==2*sum((x**(2*j+1)/F(2*j+1) for j in range(10)),F(0))
assert rho==F(4191,5809) and target==F(20859,10000)
assert 10*a>target and 5>target*target
last=F(1,100);checks=0
for ls,hs,slack in d['leaves']:
    l,h=F(ls),F(hs);assert l==last and l<h<=F(5,4);last=h
    L,E=l.numerator,l.denominator;H,D=h.numerator,h.denominator
    p=sum((-1)**k*(factorial(11)//factorial(k))*H**k*D**(11-k) for k in range(12))
    q=factorial(11)*D**11
    assert F(p,q)==sum(((-1)**k*h**k/F(factorial(k)) for k in range(12)),F(0))
    Rn=max(0,5809*p-4191*q);Rd=5809*q;An,Ad=a.numerator,a.denominator
    Nn=2*An*E*Rd**2+4*L*Ad*Rd**2+Ad*E*Rn**2
    Nd=2*Ad*E*Rd**2
    assert F(Nn,Nd)==a+2*l+max(F(0),F(p,q)-rho)**2/2
    assert Nn**2*10000**2*D>20859**2*H*Nd**2
    assert F(Nn,Nd)**2-target**2*h==F(slack)>0
    checks+=1
assert last==F(5,4)
z=F(1,3);ln=2*sum((z**(2*j+1)/F(2*j+1) for j in range(12)),F(0))+2*z**25/(25*(1-z*z))
assert ln==F(d['ln2_upper'])
assert 20859**2*ln.denominator>25054**2*ln.numerator
print(json.dumps(dict(integer_cell_checks=checks,coverage='[1/100,5/4]',
                     scalar_natural_lower='20859/10000',base_two_lower='25054/10000',
                     maximum_support_density='5809/10000'),indent=2))
