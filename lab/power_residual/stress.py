"""Finite cross-checks only. No extrapolation to the extremal sequence."""
from fractions import Fraction
from math import exp, isclose, log, pi, sin, sqrt


def require(flag, message):
    if not flag:
        raise ValueError(message)


def brute(k, size):
    forbidden = [sum(1 << (a+i*b) for i in range(k))
                 for b in range(1, (size-1)//(k-1)+1)
                 for a in range(size-(k-1)*b)]
    best = [0]*(size+1)
    for s in range(1 << size):
        n = s.bit_length()
        c = s.bit_count()
        if c > best[n] and not any(s & mask == mask for mask in forbidden):
            best[n] = c
    for n in range(1, size+1):
        best[n] = max(best[n], best[n-1])
    return best


def stress():
    checked = 0
    for k in range(3, 9):
        r = brute(k, 17)
        require(r[k-1:k+1] == [k-1, k-1], "positive-step convention")
        for n in range(1, len(r)):
            for m in range(1, n+1):
                require(r[n] <= r[m] + r[n-m], "subadditivity")
                require(m*r[n] <= (n+m)*r[m], "block inequality")
                checked += 1
    print("Exhaustive interval tests passed for k = 3 to 8 and n = 1 to 17.", checked, "pairs.")
    # n=2, k=512. The only prohibited set at size 512 is the whole interval.
    n, r, r4, r9 = 2, 2, 16, 511
    ratio = Fraction(r4**3 * r9**2, n**18 * r**12)
    require(ratio == Fraction(511, 512)**2, "integer identity")
    residual = 12*log(n/r) - 3*log(n**4/r4) - 2*log(n**9/r9)
    require(isclose(exp(residual), float(ratio), rel_tol=1e-14), "exponential identity")
    print("Exact k = 512, n = 2 ratio", ratio)

    # Work in x = log n so the large descendants need never be materialized.
    def d(f, x):
        return 12*f(x)-3*f(4*x)-2*f(9*x)
    for x in (log(2), 1, 10, 100, 1000):
        for c in (0, .001, 2.1, 10):
            for b in (-4, 0, 1.75):
                require(abs(d(lambda y: c*sqrt(y)+b, x)-7*b) < 1e-10, "annihilation")
        for t in (1/7, 1/4, 1/3, 1/2):
            require(abs(d(lambda y: y**t, x)/x**t-(12-3*4**t-2*9**t)) < 1e-11,
                    "power weight")
        for p in (1, .1, .001, 1e-6):
            err = lambda y: (y/x)**(-p)
            require(d(err, x) >= 7*err(x), "tail bound")
    # A log-periodic model passes one scaling law and fails the second.
    f = lambda x: sqrt(x)*(1+sin(pi*log(x)/log(2))/16)
    require(abs(f(4)-2*f(1)) < 1e-12 and abs(d(f, 1)) > 0.01, "single-power control")
    print("Model checks passed, including a negative control for fourth powers alone.")


if __name__ == "__main__":
    stress()
