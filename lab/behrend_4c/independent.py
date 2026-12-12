# SPDX-License-Identifier: Apache-2.0
"""Independent exact check of the depth-six lower and fixed depth-four upper profiles.

Input is just a list of integer traces. This checker uses quadratic extrema,
a cubic primitive for the notch, and Python integers. It does not use the
secant/oscillation estimates or intermediate profiles of certify.cjs.
"""
import gzip
import hashlib
from pathlib import Path
import sys

Q, D, Z, R = 32768, 10**6, 10**12, 10**9
N, H = 3 * Q, 4 * Q
E = 2 * H * D**2
A = Q * D
SIX = ((-238013, 1446816), (-238010, 1446754), (-238301, 1447350),
       (-239257, 1450093), (-237231, 1451875), (-206637, 1369053),
       (-125008, 1165542))
FOUR = ((-238300, 1447500), (-239800, 1451300), (-237100, 1451500),
        (-207200, 1370800), (-124900, 1164700))


def require(ok, why):
    if not ok:
        raise ValueError(why)


def floor_min(a, b, c, length):
    """Minimum of a*t²+b*t+c on [0,length], rounded down."""
    if a > 0 and 0 < -b < 2*a*length:
        return c - (b*b + 4*a-1)//(4*a)
    return c + min(0, (a*length+b)*length)


class Primitive:
    """P(y) = E*Z * integral from 0 to y/(HD), with traces in units 1/Z."""

    def __init__(self, u, free):
        require(len(u) == 2*N and min(u) >= 0, "profile domain")
        self.u, self.free = u, free
        self.p = [0]
        for i in range(0, 2*N, 2):
            self.p.append(self.p[-1] + (u[i]+u[i+1])*D*D)

    def poly(self, y, low):
        """Coefficients of P(y+t) up to the next grid knot."""
        if y < 0:
            return 0, 0, 0
        if low and y >= A:
            return 0, 2*D*self.free, self.p[Q] + 2*D*self.free*(y-A)
        if y == 3*A:
            return 0, 0, self.p[N]
        i, r = divmod(y, D)
        v, w = self.u[2*i:2*i+2]
        a, b = w-v, 2*D*v
        return a, b+2*a*r, self.p[i]+r*(b+a*r)

    def row(self, y, low):
        if low:
            a, b, c = self.poly(y, True)
            p, q, t = self.poly(y-A, True)
            return 2*(a-p), 2*(b-q), 2*(c-t)
        a, b, c = self.poly(y, False)
        return -a, -b, self.p[N]-c

    def apply(self, cut, sign, L=None):
        """Main checks lambda*b exactly. Sides shift a chord by its worst defect."""
        c, s = cut
        require(s > 0 and 4*c+s >= 0 and 2*c+s <= D, "cut")
        result = []
        slack = None
        for i in range(N):
            low = i < Q
            start = H*c + s*(i+Q if low else i-Q)
            if L is not None:
                left, right = self.u[2*i:2*i+2]
                left, right, mul = left*L*E, right*L*E, R
            else:
                left = self.row(start, low)[2]
                right = self.row(start+s, low)[2]
                mul = 1
            offset, worst = 0, None
            # The two low integration limits are an integer Q cells apart.
            while offset < s:
                y = start + offset
                length = min(s-offset, D-y % D)
                a, b, p = self.row(y, low)
                v = floor_min(sign*s*mul*a, sign*(s*mul*b+left-right),
                              sign*(s*(mul*p-left)+offset*(left-right)), length)
                worst = v if worst is None else min(v, worst)
                offset += length
            if L is not None:
                require(worst >= 0, f"main row {i} failed")
                slack = worst if slack is None else min(slack, worst)
            else:
                for endpoint in (left, right):
                    result.append(sign*((sign*s*endpoint+worst)//(s*E)))
        return result if L is None else slack

    def notch(self, cut, sign):
        """Enclose H*E times the notch integral by a second antiderivative."""
        c, s = cut
        beta = H*c + Q*s
        require(0 < beta <= A and beta+s*(Q//2) > A, "apex branch")
        # 3 times the integral of P in grid coordinates, extended by 0 at left.
        J = [0]
        for i in range(Q):
            v, w = self.u[2*i:2*i+2]
            J.append(J[-1]+3*D*self.p[i]+(2*v+w)*D**3)

        def cubic(y):
            if y <= 0:
                return 0
            require(y <= A, "notch argument")
            i, r = divmod(y, D)
            v, w = self.u[2*i:2*i+2]
            return J[i]+3*self.p[i]*r+3*D*v*r*r+(w-v)*r**3

        def mean(x, y, direction):
            if x == y:
                return self.poly(x, True)[2]
            return direction*((direction*(cubic(y)-cubic(x)))//(3*(y-x)))

        def top(j):
            # g(w) = U(w) - 4w/(1+8w), w=j/H.
            return beta+s*j + sign*((-sign*4*j*D*H)//(H+8*j))

        # 0 <= g'' <= 64, so g lies at most 8/H² below its chord.
        bend = (8*E*max(self.u[:2*Q])+H*H-1)//(H*H) if sign == 1 else 0
        total = 0
        for j in range(Q//2):
            a = beta+s*j-A
            lo, hi = top(j), top(j+1)
            require(0 <= lo <= A and 0 <= hi <= A, "notch range")
            term = mean(lo, hi, sign) - mean(a, a+s, -sign) - bend
            total += max(term, 0)
        return total


def verify(u, cuts, L, sign):
    require(0 < L < R and sign in (-1, 1) and len(u) == 2*N and min(u) > 0,
            "invalid main data")
    slack = Primitive(u, Z).apply(cuts[0], sign, L)
    depth = len(cuts)-1
    for j, cut in enumerate(cuts[1:]):
        free = sign*((sign*Z*L**j)//R**j)
        block = Primitive(u, free)
        if j+1 == depth:
            notch = block.notch(cut, sign)
        u = block.apply(cut, sign)
    mass = Primitive(u, 0).p[N]
    side = sign*((H*mass+notch)*R**(depth+1)-E*H*Z*L**(depth+1))
    require(side > 0, "side inequality")
    print(f"depth={depth}  min_main_scaled={slack}  side_scaled={side}")


def replay(folder):
    global Q, R, N, H, E, A
    for name, cuts, L, sign in (("six", SIX, 560302983, 1),
                                ("four", FOUR, 560302961, -1),
                                ("fine", SIX, 5603029834, 1)):
        Q, R = (131072, 10**10) if name == "fine" else (32768, 10**9)
        N, H = 3*Q, 4*Q
        E, A = 2*H*D**2, Q*D
        print("Checking", name, "at", L, "/", R)
        if folder is None:
            data = gzip.decompress(Path(__file__).with_name(name+".txt.gz").read_bytes())
            expected = {"fine": "23858b38ed6c86cd82ae3181a4d15567d13da5462987ecca394aaf8e5cb8d8d9",
                        "six": "cba1771d1dd69a6ef38e42b083edbbc40f36ee26608c5bf5a4be8f64a315d3a2",
                        "four": "661b27674dc3874deacae2bcfb3a4989168449c3ae7149558d5a13e3ed27b686"}
            require(hashlib.sha256(data).hexdigest() == expected[name], "trace hash mismatch")
        else:
            data = (folder / (name+".txt")).read_bytes()
        traces = list(map(int, data.decode("ascii").split()))
        verify(traces, cuts, L, sign)
        # A genuine interior failure even though both endpoints are positive.
        require(floor_min(2, -6, 4, 3) == -1, "quadratic minimum")
        bad = traces.copy()
        bad[0] = 10*Z if sign == 1 else 1
        try:
            verify(bad, cuts, L, sign)
        except ValueError as exc:
            require("main row 0 failed" in str(exc), "wrong rejection")
        else:
            raise ValueError("corrupt first trace accepted")
    print("Three continuous profiles passed. Three corrupt profiles rejected.")


if __name__ == "__main__":
    replay(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
