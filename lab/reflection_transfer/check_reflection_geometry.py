"""Independent rational check of the geometric estimates for 555tery's 10 December displacement.

The input is the formula in PROOF.md, commit 091d255a21a654eb91e83e3b72af43c7ea3cafca.
This test does not consume rows.txt or any other artifact of the supplied checker.
"""
from fractions import Fraction as Q
from itertools import product

a = Q(336557,500000)
k = Q(4679,16384)
g = a*(1/(2*k)-2)
e, h, c, d = (Q(i,10**6) for i in (-1711,1723,916,-26))
r = k + Q(1,256)
b = c*r + d
I, J = (Q(-3,8), Q(5,8)), (Q(-5,4), Q(3,4))
quarter, half = Q(1,4), Q(1,2)
knots = [I[0], Q(0), quarter, k, r, I[1]]
# On each strip p(s,t) = u*s*t + v*s + w*t + x.
pieces = [
    (0,0,0,0), (0,0,0,0), (0,1,0,-quarter),
    (256*h/(2*a), (256*b-g)/(2*a), -256*h*k/(2*a), -256*k*b/(2*a)),
    (0,(c-g)/(2*a),h/(2*a),d/(2*a))
]

def check(condition):
    if not condition:
        raise ArithmeticError("geometric hypothesis failed")

def shift(i,s,t):
    u,v,w,x = pieces[i]
    return u*s*t + v*s + w*t + x

if __name__ == '__main__':
    check(abs(g)+abs(e) <= 1)
    for i in range(1,5):
        for t in J:
            check(shift(i-1,knots[i],t) == shift(i,knots[i],t))
    for i,(u,v,w,x) in enumerate(pieces):
        lipschitz = 0
        for s,t in product(knots[i:i+2], J):
            p = shift(i,s,t)
            lipschitz = max(lipschitz,abs(u*t+v)+abs(u*s+w))
            check(0 <= p <= max(0,s-quarter) and p < quarter)
            check(all(J[0] <= y <= J[1] for y in (s,-2*s)))
            # Recover child states from the physical row windows, not endpoint tables.
            seam = half+p
            top = min(3*quarter+p,half+s)
            low_width = min(seam,top)-p
            high_width = max(0,top-seam)
            check(low_width == half+min(0,s))
            check(high_width == min(quarter,max(0,s)))
            for y in (p, p+low_width):
                check(I[0] <= g*s+e*t+a*(2*y-Q(1,3)) <= I[1])
            for y in (seam,seam+high_width):
                check(I[0] <= -2*(g*s+e*t)+a*(Q(8,3)-4*y) <= I[1])
        check(lipschitz <= 1)
        print("strip",i+1,"maximum gradient 1-norm",lipschitz)
    print("PASS continuity, row widths, child domain, ||A||_infinity = 1, Lip_infinity(p) <= 1.")
