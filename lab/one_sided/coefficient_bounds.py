"""Exact arithmetic for the reported spectral inputs in Atlas issue 6.

This is an independent verification of coefficient conversions only.
Requires Python 3.9+. Uses integer and rational arithmetic throughout.
"""
from fractions import Fraction as F
from math import isqrt

def logs(x):
    # log(x) = 2 atanh((x-1)/(x+1)). 40 terms and a geometric tail.
    z=(x-1)/(x+1)
    if not 0 < z < 1:
        raise ValueError('expected x > 1')
    zz=z*z
    term=2*z
    low=F(0)
    for j in range(40):
        low+=term/(2*j+1)
        term*=zz
    return low,low+term/(81*(1-zz))

def bracket(lo,hi):
    # Find twelfth-place decimal endpoints by integer comparison.
    scale=10**12
    a=isqrt((lo*scale**2).__floor__())
    b=isqrt((hi*scale**2).__floor__())+1
    if not (F(a,scale)**2 < lo <= hi < F(b,scale)**2 and b==a+1):
        raise ArithmeticError('precision check')
    return '(%d.%012d, %d.%012d)' % (*divmod(a,scale),*divmod(b,scale))

def main():
    x,y=logs(F(2))
    print('Source\tlambda\tBase-two C\tNatural C')
    for who,lam in [('dhrstrijker core','0.58002'),('dhrstrijker manuscript','0.580036'),
                    ('Deldor14 displacement','0.580509532383'),('555tery step 57','0.58050957'),
                    ('555tery public refinement','0.58050963'),
                    ('Floor margin','0.5805096304'),('Signed curvature','0.5805096322'),
                    ('Exact nodes','0.58050964981133')]:
        l,u=logs(1/F(lam))
        print(who,lam,bracket(8*l/y,8*u/x),bracket(8*l,8*u),sep='\t')

if __name__=='__main__':
    main()
