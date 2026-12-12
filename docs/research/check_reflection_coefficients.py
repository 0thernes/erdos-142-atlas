"""Bound logarithms and compare coefficients using rational arithmetic."""
from fractions import Fraction as Q


def log_bounds(x):
    if not x > 1:
        raise ValueError("x must exceed 1")
    z = (x-1)/(x+1)
    terms = 48
    lower = 2*sum(z**j/j for j in range(1, 2*terms, 2))
    tail = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lower, lower+tail


def check(rate, lo, hi):
    # C^2 = 8 ln(1/rate)/ln(2).
    a, b = log_bounds(1/Q(rate))
    c, d = log_bounds(Q(2))
    if not (0 < Q(lo)**2 < 8*a/d and 8*b/c < Q(hi)**2):
        raise ArithmeticError(rate)
    print(rate, lo, "< C(rate) <", hi)


if __name__ == "__main__":
    check("0.580509532383", "2.50536757", "2.50536760")
    check("0.580509532000", "2.50536757", "2.50536761")
    check("0.58050957", "2.5053674285", "2.5053674286")
    check("0.58050963", "2.5053671905", "2.5053671906")
    print("Only the logarithmic conversions were checked here.")
