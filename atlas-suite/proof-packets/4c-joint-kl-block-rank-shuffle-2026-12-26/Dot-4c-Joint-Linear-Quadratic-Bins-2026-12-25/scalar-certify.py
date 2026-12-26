"""Exact rational certificate for all u=1/tau, alpha<=19/25."""
from fractions import Fraction as F
from math import factorial
import hashlib,json
a_lo=2*sum((F(3,22)**(2*j+1)/F(2*j+1) for j in range(6)),F(0))
rho=F(6,19)
target=F(209,100)

def exp_lower(x):
    assert 0<=x<=1
    return sum(((-1)**k*x**k/F(factorial(k)) for k in range(10)),F(0))

def lower(l,h):
    e=exp_lower(2*h)
    num=a_lo+3*l+F(1,2)*max(F(0),e-rho)**2
    return num*num-target*target*h

def main():
    assert 10*a_lo>target
    assert F(9,2)>target*target
    P=[(F(1,100),F(1,2),0)];out=[];depth=0;minslack=None
    while P:
        l,h,d=P.pop();v=lower(l,h)
        if v>0:
            out.append([str(l),str(h),str(v)])
            depth=max(depth,d)
            minslack=v if minslack is None else min(minslack,v)
        else:
            assert d<30,(l,h,v)
            m=(l+h)/2;P.extend(((m,h,d+1),(l,m,d+1)))
    out.sort(key=lambda r:F(r[0]))
    assert F(out[0][0])==F(1,100) and F(out[-1][1])==F(1,2)
    assert all(a[1]==b[0] for a,b in zip(out,out[1:]))
    # ln2 upper by atanh series x=1/3 including rigorous geometric tail.
    z=F(1,3);k=12
    ln2_hi=2*sum((z**(2*j+1)/F(2*j+1) for j in range(k)),F(0))+2*z**(2*k+1)/(F(2*k+1)*(1-z*z))
    assert ln2_hi<F(693148,1000000)
    assert target**2>F(251,100)**2*ln2_hi
    with open('scalar-certificate.json','w') as f:json.dump(dict(a_lower=str(a_lo),rho=str(rho),target=str(target),ln2_upper=str(ln2_hi),leaves=out),f,indent=2)
    print(json.dumps(dict(cells=len(out),max_depth=depth,min_squared_slack=str(minslack),
          target_natural=str(target),certified_base2_lower='251/100',alpha_upper='19/25'),indent=2))

if __name__=='__main__':main()
