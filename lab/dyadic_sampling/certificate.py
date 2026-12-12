"""Exact integer certificate for sparse sampling. Python 3.9+, standard library.

Run `python -B certificate.py` to reproduce the JSON report. No floating-point
decisions or external inputs are used.
"""
from fractions import Fraction
from math import isqrt
import json

L, U, D = 7507322285142, 7507322285149, 10**13
M = 1 << 40
CUTS = [549755813888, 584115552256, 618475290624, 619549032448,
        619683250176, 619683512320, 619683520512, 619683520768,
        619683520784, 619683520785, 1099511627776]


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def weights(t):
    """Return a,b with binary cost a+b*sqrt(2) for an integer capacity t."""
    a = b = 0
    for i in range(t.bit_length()):
        if (t >> i) & 1:
            if i % 2:
                b += 1 << (i//2)
            else:
                a += 1 << (i//2)
    return a, b


def greedy(places):
    """Keep a binary digit exactly when total cost stays strictly below one."""
    require(places > 0 and places % 2 == 0, "positive even precision required")
    n = 0
    marks = []
    for j in range(1, places+1):
        t = n + (1 << (places-j))
        a,b = weights(t)
        gap = (1 << (places//2))-a
        if gap > 0 and gap**2 > 2*b*b:
            n = t
            marks.append(j)
    require(all(v-u >= 3 for u,v in zip(marks,marks[1:])), "spacing")
    return n, marks


def certificate():
    require(CUTS[0] == M//2 and CUTS[-1] == M, "missing endpoints")
    out = []
    for l,h in zip(CUTS,CUTS[1:]):
        require(l<h, "ordering")
        a,b = weights(h)
        residual = l*D**2-L**2*(a*a+2*b*b)
        require(residual > 0 and residual**2 >= 8*a*a*b*b*L**4, "cover price")
        out.append([l,h,a,b])
    x, chosen = greedy(40)
    require(x == CUTS[-2] and x*D**2 > L**2*M, "lower endpoint")
    require((x+1)*D**2 < U**2*M, "upper endpoint")
    t, digits = greedy(256)
    scale = 10**36
    low = isqrt(t*scale**2//(1<<256))
    require((low+1)**2 * (1<<256) >= (t+1)*scale**2, "rounding cell")
    require(Fraction(117,160) > Fraction(9,14), "second half")
    require(Fraction(2,7)*Fraction(11,6)*Fraction(9,16) > Fraction(8,7)/4, "first half")
    return dict(cuts=out, digits40=chosen, digits256=digits,
                price_numerator=L, price_denominator=D,
                sqrt_T_lower="0."+str(low), sqrt_T_upper="0."+str(low+1))


def control():
    # Independent dynamic program over all multisets of dyadic lengths.
    # To reach i, take one piece and cover the remaining length.
    limit = 4096

    def less(z, w):
        """Exact comparison in Z[sqrt(2)]."""
        a,b = z[0]-w[0], z[1]-w[1]
        if b >= 0:
            return a < 0 and a*a > 2*b*b
        return a < 0 or a*a < 2*b*b

    # A larger coin than limit cannot improve any of these covers.
    coins = [(2**j, (0, 2**(j//2)) if j%2 else (2**(j//2), 0)) for j in range(13)]
    dp = [(0,0)]
    for i in range(1,limit+1):
        best = (limit+1,0)
        for t,(a,b) in coins:
            u,v = dp[max(0,i-t)]
            if less((a+u,b+v),best):
                best = a+u,b+v
        dp.append(best)
        if i%2 == 0:
            a,b = dp[i//2]
            require(best == (2*b,a), "doubling")
        a,b=best
        diff = i*D*D-L*L*(a*a+2*b*b)
        require(diff>=0 and diff*diff>=8*L**4*a*a*b*b, "DP lower check")
    for prec in range(2,13,2):
        x,_ = greedy(prec)
        require(less(dp[x], (1<<(prec//2),0)), "left of threshold")
        require(dp[x+1] == (1<<(prec//2),0), "right of threshold")
    return limit


if __name__ == "__main__":
    data = certificate()
    data["dp_through"] = control()
    print(json.dumps(data, indent=2))
