"""Exact finite checks of the digit construction and numerical controls for the two tests."""
from functools import lru_cache
from itertools import combinations,product
from math import log, pi, sin, isclose


def check(cond, name):
    if not cond:
        raise ValueError(name)


def free(s, k):
    return not any(x + (k-1)*(y-x) <= max(s) and
                   all(x + j*(y-x) in s for j in range(2, k))
                   for x, y in combinations(sorted(s), 2))


@lru_cache(None)
def maximum(k, n):
    for t in range(n, 0, -1):
        for subset in combinations(range(n), t):
            trial = set(subset)
            if free(trial, k):
                return trial
    raise ValueError("no singleton")


def test_digits():
    count = 0
    for k in range(3, 7):
        for n in range(2, 12):
            high = maximum(k, n)
            low = maximum(k, (n+1)//2)
            for p in (1, 2, 3):
                points = {sum(d*n**i for i, d in enumerate(digits))
                          for digits in product(*([low]*(p-1)+[high]))}
                check(max(points) < n**p, "length")
                check(len(points) == len(high)*len(low)**(p-1), "injective")
                check(len(high)**p <= 2**(p-1)*len(points), "cardinality")
                check(free(points, k), "progression")
                count += 1
    print(count, "digit constructions passed direct progression and cardinality checks.")


def error(f, p, x):
    # x denotes log n. Child arguments are px and p²x.
    return f(p*p*x)-f(p*x)**2/f(x)


def models():
    count = 0
    for p, t, c, x in product((2, 3), (.05, .2, 1/3, .5, .83), (.2, 1., 3.), (1., 10., 1000.)):
        f = lambda y: c*y**t
        check(abs(error(f, p, x)) < 1e-9, "pure power")
        g = lambda y: f(y)+1
        check(isclose(error(g, p, x), (p**t-1)**2*f(x)/g(x),
                      abs_tol=1e-9, rel_tol=1e-9), "wrong additive offset")
        count += 1
    # Multiplicative oscillation can be invisible to squares alone.
    h = lambda x: x**.5*(1+.01*sin(2*pi*log(x, 2)))
    check(abs(error(h, 2, 1)) < 1e-12 and abs(error(h, 3, 1)) > .01, "two powers")
    # Log-log growth has both errors small without the fixed-factor jumps.
    for p in (2, 3):
        x = 1e100
        check(isclose(error(log, p, x), -log(p)**2/log(x), abs_tol=1e-10), "slow growth")
    print(count, "power models and offset controls passed. Both negative controls passed.")


if __name__ == "__main__":
    test_digits()
    models()
