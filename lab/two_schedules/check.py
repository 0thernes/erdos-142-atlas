"""Deterministic independent checks. No Lean or external Python packages required."""
from fractions import Fraction
from random import Random

def contradiction():
    # x_i / x_{i+1} > L. From 13*(x_i+x_{i+2}) < 30*x_{i+1}
    # the next ratio exceeds 1/(30/13-L).
    bound = Fraction(26, 15)
    limit = Fraction(30, 13)
    for step in range(6):
        print("ratio", step, "strict lower bound", bound)
        if bound >= limit:
            assert step == 5
            return
        bound = 1/(limit-bound)
    raise ValueError("no contradiction")

def schedule(m, t, rng, geometric=False):
    out = []
    while 2*m <= t:
        g = 2*m if geometric else rng.randint(2*m, 5*m)
        b = 3*m if geometric else rng.randint(g, 2*g-m)
        assert 2*m <= g <= b and b+m <= 2*g
        out.append((g, b))
        m = b
    return out

def length(blocks, x):
    return sum(max(0, min(x, b)-g) for g,b in blocks)

def sample():
    rng = Random(142)
    count = 0
    for n in (1, 43, 10**4, 10**10, 10**20):
        t = 4374*n
        for i in range(200):
            a = schedule(1, t, rng, i%3 == 0)
            b = schedule(rng.randint(1, 20), t, rng, i%7 == 0)
            # Piecewise affine on each interval. The ratio is monotone or flat.
            cuts = sorted({n,t} | {v for block in a+b for v in block if n<=v<=t})
            assert any(60*(length(a,x)+length(b,x))<=41*x for x in cuts)
            count += 1
    print("windows tested",count)
    # Deliberate negative control. A single scale need not give a low point.
    full = schedule(1, 27, rng, True)
    assert 60*2*length(full,27)>41*27
    print("pointwise negative control at 27 passed")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    contradiction()
    sample()
