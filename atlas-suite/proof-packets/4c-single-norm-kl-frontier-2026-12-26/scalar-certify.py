from fractions import Fraction as F
from math import factorial
import json
x=F(4191,15809)
a_lo=2*sum((x**(2*j+1)/F(2*j+1) for j in range(10)),F(0))
rho=F(4191,5809)
target=F(20859,10000)

def exp_lower(x):
    assert 0<=x<=F(5,4)
    return sum(((-1)**k*x**k/F(factorial(k)) for k in range(12)),F(0))

def lower(l,h):
    num=a_lo+2*l+F(1,2)*max(F(0),exp_lower(h)-rho)**2
    return num*num-target*target*h

def main():
    assert 10*a_lo>target
    assert 4*F(5,4)>target**2
    P=[(F(1,100),F(5,4),0)];out=[];depth=0;slack=None
    while P:
        l,h,d=P.pop();v=lower(l,h)
        if v>0:
            out.append([str(l),str(h),str(v)]);depth=max(depth,d);slack=v if slack is None else min(slack,v)
        else:
            assert d<40,(l,h,v)
            m=(l+h)/2;P.extend(((m,h,d+1),(l,m,d+1)))
    out.sort(key=lambda r:F(r[0]))
    assert F(out[0][0])==F(1,100) and F(out[-1][1])==F(5,4)
    assert all(a[1]==b[0] for a,b in zip(out,out[1:]))
    z=F(1,3);k=12
    ln2_hi=2*sum((z**(2*j+1)/F(2*j+1) for j in range(k)),F(0))+2*z**(2*k+1)/(F(2*k+1)*(1-z*z))
    assert target**2>F(25054,10000)**2*ln2_hi
    with open('scalar-certificate.json','w') as f:json.dump(dict(a_lower=str(a_lo),rho=str(rho),target=str(target),ln2_upper=str(ln2_hi),leaves=out),f,indent=2)
    print(json.dumps(dict(cells=len(out),max_depth=depth,min_squared_slack=str(slack),
          target_natural=str(target),certified_base2_lower='25054/10000',alpha_upper='5809/10000'),indent=2))
if __name__=='__main__':main()
