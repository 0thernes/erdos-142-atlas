"""Exact log bounds and a margin corollary for the step-61 witness.

Input to the corollary is the reported minimum rounded nodal margin 4
after a uniform allowance of 20. This file does not check the node integrals.
Source for the operator and the input data:
https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367
"""
from fractions import Fraction as F
from math import isqrt


def log2_bounds(x, bits=112):
    """Enclose log_2(x) by extracting binary digits with outward rounding."""
    q = 2 ** (2 * bits + 10)
    low = x.numerator * q // x.denominator
    high = -(-x.numerator * q // x.denominator)
    if not q <= low <= high < 2*q:
        raise ArithmeticError("expected 1 <= x < 2")
    digits = 0
    for _ in range(bits):
        if low*low >= 2*q*q:
            bit = 1
        elif high*high < 2*q*q:
            bit = 0
        else:
            raise ArithmeticError("ambiguous digit")
        digits = 2*digits + bit
        scale = q << bit
        low, high = low*low // scale, -(-high*high // scale)
    return F(digits, 2**bits), F(digits+1, 2**bits)


def ln2_bounds():
    # ln(2) = ln(4/3) + ln(3/2). Alternating power series at 1.
    def partial(x, n):
        return -sum((-x)**i / i for i in range(1, n+1))
    return [sum(partial(x, n) for x in (F(1, 3), F(1, 2))) for n in (112, 113)]


def report(rate):
    low, high = log2_bounds(1 / rate)
    u, v = ln2_bounds()
    p = 24
    q = 10**p
    print("rate", rate)
    for tag, bottom, top in [("base two", 8*low, 8*high), ("natural", 8*low*u, 8*high*v)]:
        a, b = isqrt(int(q*q*bottom)), 1 + isqrt(int(q*q*top))
        if not F(a,q)**2 < bottom <= top < F(b,q)**2 or b != a+1:
            raise ArithmeticError(tag)
        print(f"{tag}  {a//q}.{a%q:0{p}d} < expression < {b//q}.{b%q:0{p}d}")


if __name__ == "__main__":
    rate = F(58050963, 10**8)
    report(rate)
    report(rate + F(4, 10**10))
