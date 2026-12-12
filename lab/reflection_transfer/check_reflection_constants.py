"""Rational interval test for conversions only. No tower, lattice or witness assumptions checked."""
from fractions import Fraction as Q


def log_bounds(x):
    """For x > 1, expand 2 atanh((x-1)/(x+1)) with a geometric tail."""
    t = (x - 1) / (x + 1)
    if not Q(0) < t < Q(1):
        raise ValueError("x must exceed 1")
    s = sum(2 * t**j / j for j in range(1, 65, 2))
    return s, s + 2 * t**65 / (65 * (1 - t*t))


def interval(rate, c2, ce):
    # C2^2 = 8 ln(1/rate)/ln(2), Ce^2 = 8 ln(1/rate).
    a, b = log_bounds(1 / Q(rate))
    l, u = log_bounds(Q(2))
    for name, value, low, high in (("C2", c2, 8*a/u, 8*b/l), ("Ce", ce, 8*a, 8*b)):
        decimal = Q(value)
        precision = 10 ** len(value.split(".")[1])
        if not decimal**2 < low < high < (decimal + Q(1, precision))**2:
            raise ArithmeticError((rate, name, value, "outside interval"))
        integer, remainder = divmod(int(decimal * precision) + 1, precision)
        digits = len(value.split(".")[1])
        print(f"{rate}  {name} in ({value}, {integer}.{remainder:0{digits}d})")


if __name__ == "__main__":
    if Q("0.58050963") - Q("0.580509588166") != Q("0.000000041834"):
        raise ArithmeticError("rate comparison")
    if not Q("0.580509532383") < Q("0.58050957") < Q("0.580509588166"):
        raise ArithmeticError("step 57 comparison")
    for rate, cap in (("0.58002", "2.50735"), ("0.580036", "2.50725")):
        if 8 * log_bounds(1 / Q(rate))[1] >= Q(cap)**2 * log_bounds(Q(2))[0]:
            raise ArithmeticError((rate, cap))
        print(f"{rate}  C2 < {cap}")
    interval("0.580509532383", "2.505367577844", "2.08585532957")
    interval("0.58050957", "2.505367428586", "2.085855205314")
    interval("0.58050963", "2.5053671905", "2.085855007107")
