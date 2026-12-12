# SPDX-License-Identifier: Apache-2.0
"""Pointwise subsolution check for a five-stage Behrend tower.

No third-party libraries. Every pass/fail decision uses integers or Fraction.
A unit of horizontal length is h = 1/(4N). There are 3N cells and
3N+2 vertices, counting the two one-sided traces at 1/4 separately.
"""
from fractions import Fraction as Q
from pathlib import Path
import lzma
import sys

N = 98304
H = 4*N
DEN = 10**6
CUTS = ((-238015, 1446816), (-238297, 1447348), (-239234, 1450021),
        (-237238, 1451892), (-206626, 1369039), (-125007, 1165520))
P, R = 5603029833, 10**10
BASE2, NATURAL = 2585685086402, 2152724041685
SCALE = 10**15


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Primitive:
    """Integral of the piecewise affine density, zero to the left of zero."""
    def __init__(self, b, free=None):
        if free is None:
            left = b[:N] + b[N+1:-1]
            right = b[1:N+1] + b[N+2:]
        else:
            left = b[:N] + [free]*(2*N)
            right = b[1:N+1] + [free]*(2*N)
        self.left, self.right = left, right
        self.area = [0]
        self.start, self.end = [], []
        tv = prev = 0
        for a, d in zip(left, right):
            self.area.append(self.area[-1] + a + d)
            tv += abs(a-prev)
            self.start.append(tv)
            tv += abs(d-a)
            self.end.append(tv)
            prev = d

    def numerator(self, x, den=DEN):
        # Returns 2 H SCALE den^2 times the integral to x/(H den).
        if x <= 0:
            return 0
        i, r = divmod(x, den)
        a = self.area[i]*den*den
        if r:
            a += r*((2*den-r)*self.left[i] + r*self.right[i])
        return a

    def oscillation(self, x, y):
        # Cover every whole cell touched by [x,y], including any jumps.
        if y < 0:
            return 0
        return self.end[y//DEN] - (self.start[x//DEN] if x >= 0 else 0)


def lift(b, free, cut):
    """A lower chord on every cell, after paying for slope variation."""
    c, s = cut
    out = []
    for low in (True, False):
        a = Primitive(b, free if low else None)
        total = a.area[-1]*DEN**2
        points, losses = [], [0]
        start = H*c + (N*s if low else 0)
        for j in range((N if low else 2*N)+1):
            x = start + j*s
            v = a.numerator(x)
            points.append(2*(v-a.numerator(x-N*DEN)) if low else total-v)
            if j:
                osc = a.oscillation(x-s, x)
                if low:
                    osc = 2*(osc+a.oscillation(x-s-N*DEN, x-N*DEN))
                losses.append(s*osc)
        losses.append(0)
        # max of the two adjacent losses, one half-open branch at a time.
        for j, val in enumerate(points):
            loss = max(losses[j], losses[j+1])
            out.append((2*val-DEN*loss)//(4*H*DEN**2))
    require(min(out)>0, "nonpositive lift")
    return out


def notch(b, cut, count=65536):
    """Integrate the last notch by two composite midpoint rules.

    On each smooth branch, bound the Lipschitz constant of the derivative
    analytically. Sample values are exact integrals of continuous linear
    interpolants on the low branch. No root solving is needed.
    """
    c, s = (Q(z,DEN) for z in cut)
    beta = c+s/4
    tau = beta+s/8-Q(1,4)
    require(0 < tau < beta <= Q(1,4) and 0 < s < 2, "notch regime")
    # g is a convex combination of beta-s*w and tau.  Both lie in [0,1/4].
    require(beta >= s/8, "negative notch height")
    # For phi>0, (g-phi)(1+8w) = (1-8w)/4.
    pivot = (Q(1,4)-beta)/s
    max_b = Q(max(b[:N+1]), SCALE)
    lip = Q(H*max(abs(b[i+1]-b[i]) for i in range(N)), SCALE)
    d = max(abs(beta-tau), abs(beta-tau-s/8))
    gp, gpp = 16*d+s, 256*d+32*s
    a = Primitive(b, 0)

    def area(x):
        return a.numerator(x.numerator*H, x.denominator)//x.denominator**2

    answer = Q(0)
    for left, right in ((Q(0), pivot), (pivot, Q(1,8))):
        step = (right-left)/count
        value = 0
        for i in range(count):
            w = left + (2*i+1)*step/2
            g = tau + (1-8*w)*(beta-tau-s*w)/(1+8*w)
            phi = max(Q(0), beta+s*w-Q(1,4))
            require(0 <= phi <= g <= Q(1,4), "notch sample")
            value += area(g)-area(phi)-1
        bound = lip*(gp**2 + s**2) + max_b*gpp
        answer += step*value/(2*H*SCALE) - bound*count*step**3/24
    require(answer > 0, "empty notch")
    return answer


def log_bounds(a, b):
    """Enclose log(a/b) from the positive atanh expansion."""
    require(a > b > 0, "log argument")
    t = Q(a-b, a+b)
    lower = sum(2*t**i/i for i in range(1, 49, 2))
    return lower, lower + 2*t**49/(49*(1-t*t))


def constants():
    lo, hi = log_bounds(R, P)
    l2, h2 = log_bounds(2, 1)
    for label, x, y, k in (
        ("C", 8*lo/h2, 8*hi/l2, BASE2),
        ("c", 8*lo, 8*hi, NATURAL),
    ):
        require(Q(k-1,10**12)**2 < x <= y < Q(k,10**12)**2, label+" interval")
        print(f"{k-1}/10^12 < {label} < {k}/10^12")
    require(P*10**8 > 56030279*R, "comparison with Kawane v4")


def check(b):
    require(len(b)==3*N+2 and all(type(x) is int and 0<x<10*SCALE for x in b),
            "profile must consist of bounded positive integers")
    require(len(CUTS) == 6, "expected one main and five side cuts")
    for c, s in CUTS:
        require(s>0 and 0<=4*c+s<=DEN and 4*c+2*s<=2*DEN, "cut outside N0")
    main = lift(b, SCALE, CUTS[0])
    slack, idx = min((R*x-P*y, i) for i,(x,y) in enumerate(zip(main,b)))
    require(slack >= 0, f"main fails at {idx}, numerator {slack}")
    print(f"Main slack >= {slack}/{R*SCALE} at vertex {idx}", flush=True)
    z = b
    for j, cut in enumerate(CUTS[1:]):
        prev = z
        z = lift(z, SCALE*P**j//R**j, cut)
    bonus = notch(prev, CUTS[-1])
    base = Q(Primitive(z).area[-1], 2*H*SCALE)
    gap = base+bonus-Q(P,R)**len(CUTS)
    print("Base, notch lower bound, side slack (floor, units of 10^-15):",
          *(q*10**15//1 for q in (base,bonus,gap)))
    require(gap > 0, "side condition fails")
    constants()
    print(f"PASS: lambda = {P}/{R}, {len(CUTS)-1} side stages, {3*N} cells")


def read_profile(path):
    with lzma.open(path, "rt", encoding="ascii") as f:
        return [int(x) for x in f]


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("profile.txt.xz")
    check(read_profile(path))
