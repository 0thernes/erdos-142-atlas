"""Independent integer replay of the 555tery two-state certificate (Python 3.10+)."""
from array import array
from fractions import Fraction as F
from hashlib import sha256
from itertools import accumulate
from math import ceil, floor, isqrt, lcm
from pathlib import Path
import sys

N, M, Q = 32768, 128, 1 << 22
STRIDE = N + 1
COUNT = STRIDE * (M + 1)
HASH = "e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2"
TARGET = F(58050963, 10**8)
S0, S1, T0, T1 = F(-3, 8), F(5, 8), F(-5, 4), F(3, 4)
a, k = F(336557, 500000), F(4679, 16384)
g, r = a * (1 / (2 * k) - 2), k + F(1, 256)
e, h, c, d0 = (F(x, 10**6) for x in (-1711, 1723, 916, -26))
CUTS = [S0, F(0), F(1, 4), k, r, S1]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def endpoints(s, t):
    # The middle ramp interpolates linearly between the two adjacent pieces.
    if s <= F(1, 4):
        v = g*s + e*t
    elif s <= k:
        v = a*s/(2*k) - a/2 + e*t
    elif s <= r:
        v = e*t + (s-k)/(r-k) * (h*t + c*r + d0)
    else:
        v = (e+h)*t + c*s + d0
    low = v - a/3
    high = -2*low
    return (low, low + a*(1+2*min(0, s)),
            high - 4*a*min(F(1, 4), max(0, s)), high)


def corner_bounds():
    require((g+2*a)*k == a/2 and (r-k)*256 == 1, "piece continuity")
    for s in CUTS:
        require(((s-S0)*N).denominator == 1, "unaligned breakpoint")
        require(T0 <= s <= T1 and T0 <= -2*s <= T1, "child domain")
        for t in T0, T1:
            A, B, E, D = endpoints(s, t)
            p = (A + a/3 - g*s - e*t)/(2*a)
            require(0 <= p <= max(0, s-F(1, 4)) and p < F(1, 4), "displacement")
            require(S0 <= A <= B <= S1 and S0 <= E <= D <= S1, "integration domain")
    bounds = []
    for left, right in zip(CUTS, CUTS[1:]):
        # On the first strip E == D identically. Omit that zero integral.
        end = 2 if right <= 0 else 4
        ss, st, tt = [], [], []
        for s in left, right:
            dt = [(y-x)/(T1-T0) for x, y in zip(endpoints(s, T0), endpoints(s, T1))][:end]
            tt.append((2*sum(x*x for x in dt[:2]) + sum(x*x for x in dt[2:]))/(4*a))
        for t in T0, T1:
            ds = [(y-x)/(right-left) for x, y in zip(endpoints(left, t), endpoints(right, t))][:end]
            ss.append((2*sum(x*x for x in ds[:2]) + sum(x*x for x in ds[2:]))/(4*a))
            st.append(sum(map(abs, ds))/a)
        bounds.append((max(ss), max(st), max(tt)))
    coeff = tuple(map(max, zip(*bounds)))
    require(all(x <= y for x, y in zip(coeff, (7, 11, F(14, 10**6)))), "derivative bounds")
    return bounds


def local_errors(bounds, ls, lt):
    result = [F(0)] * STRIDE
    for left, right, (ss, st, tt) in zip(CUTS, CUTS[1:], bounds):
        error = (ss*ls+st*lt)/(8*N*N) + tt*ls/(2*M*M)
        print("strip", left, right, "error", error)
        for i in range(int((left-S0)*N), int((right-S0)*N)+1):
            result[i] = max(result[i], error)
    require(min(result) > 0, "missing allowance")
    return result


def signed_errors(w, lt):
    # At a fixed s-cell, f_s is affine in the second coordinate on each
    # child t-cell. Take extrema over all child t-nodes, then over exactly
    # the s-cells met by a strip's endpoint range.
    plus, minus = [0]*N, [0]*N
    for i in range(1, COUNT):
        col = i % STRIDE
        if col:
            change = w[i]-w[i-1]
            if change > plus[col-1]:
                plus[col-1] = change
            if -change > minus[col-1]:
                minus[col-1] = -change
    print("max positive and negative s slope magnitude", max(plus)*N, max(minus)*N)
    result = [F(0)] * STRIDE
    cells = [int((s-S0)*N) for s in CUTS]
    # Subdivide strips into bands of at most 256 whole s-cells.
    for start, stop in zip(cells, cells[1:]):
        for lo in range(start, stop, 256):
            hi = min(lo+256, stop)
            x0, x1 = S0+F(lo, N), S0+F(hi, N)
            n = 2 if x1 <= 0 else 4
            a0, a1, b0, b1 = (endpoints(s,t)[:n] for s in (x0, x1) for t in (T0, T1))
            weights = []
            for j, corners in enumerate(zip(a0,a1,b0,b1)):
                i0 = max(0, ceil((min(corners)-S0)*N)-1)
                i1 = min(N, floor((max(corners)-S0)*N)+1)
                slopes = minus if j%2 == 0 else plus
                weights.append(F(N*max(slopes[i0:i1]), (2 if j < 2 else 4)*a))

            def bound(left, right, width, cross):
                derivatives = [(y-x)/width for x,y in zip(left, right)]
                return (sum(wt*u*u for wt,u in zip(weights, derivatives))
                        + cross*sum(map(abs, derivatives))/a)

            ms = max(bound(a0,b0,x1-x0,lt), bound(a1,b1,x1-x0,lt))
            mt = max(bound(a0,a1,T1-T0,0), bound(b0,b1,T1-T0,0))
            error = ms/(8*N*N) + mt/(2*M*M)
            for i in range(lo, hi+1):
                result[i] = max(result[i], error)
    print("signed allowance first max", result[0], max(result))
    return result


def read_witness(path):
    require(path.stat().st_size == 8*COUNT, "wrong length")
    data = path.read_bytes()
    require(sha256(data).hexdigest() == HASH, "witness hash")
    vals = array("Q")
    vals.frombytes(data)
    if sys.byteorder != "little":
        vals.byteswap()
    require(len(vals) == COUNT and min(vals) > 0 and max(vals) <= 10**10, "range")
    return vals


def columns(i, exact):
    s = S0 + F(i, N)
    parts = [((x-S0)*N, (y-x)*N/M)
             for x, y in zip(endpoints(s, T0), endpoints(s, T1))]
    den = lcm(*(z.denominator for pair in parts for z in pair))
    cols = []
    for side, (start, step) in enumerate(parts):
        base, delta = int(start*den), int(step*den)
        if exact:
            cols.append([base+j*delta for j in range(M+1)])
        else:
            bias = den - 1 if side % 2 == 0 else 0
            cols.append([((base+j*delta)*Q+bias)//den for j in range(M+1)])
    return (den if exact else Q), zip(*cols)


def scan(w, err, tight, errors, exact=False, generate=False):
    # Global inclusive prefix. Subtraction at the row's start cancels earlier rows.
    prefixes = array("Q", accumulate(w))
    if generate:
        require(not exact, "generator needs inward rounding")
        out = array("Q", [0])*COUNT

    def primitive(row, position):
        i, rem = divmod(position, unit)
        at = row + i
        v = w[at]
        total = ((prefixes[at] - prefixes[row])*2 + w[row] - v) * unit*unit
        if rem:
            total += rem * (2*v*unit + rem*(w[at+1]-v))
        return total

    def numerator(start, end, row, frac):
        if start >= end:
            return 0
        total = (512-frac)*(primitive(row, end)-primitive(row, start))
        if frac:
            row += STRIDE
            total += frac*(primitive(row, end)-primitive(row, start))
        return total*a.denominator

    min_margin, ties, count = 10**15, 0, 0
    best_num, best_den = 1, 1
    local_num, local_den = 1, 1
    for i in range(N+1):
        unit, points = columns(i, exact)
        divisor = 512 * (2*N*unit*unit) * (2*a.numerator)
        first, u = divmod(56*512 + i, 512)
        second, v = divmod(128*512 - 2*i, 512)
        p, q = errors[i].numerator, errors[i].denominator
        degree = 2*divisor*q
        offset = 2*divisor*p
        for j, (A, B, E, D) in enumerate(points):
            require(0 <= A <= N*unit and 0 <= B <= N*unit and
                    0 <= E <= N*unit and 0 <= D <= N*unit, "endpoint range")
            if exact:
                require(A <= B and E <= D, "endpoint order")
            raw_l = numerator(A, B, first*STRIDE, u)
            raw_r = numerator(E, D, second*STRIDE, v)
            left, right = raw_l//divisor, raw_r//(2*divisor)
            if generate:
                out[j*STRIDE+i] = left + right
                continue
            value = w[j*STRIDE+i]
            rhs = (TARGET.numerator*value + TARGET.denominator - 1)//TARGET.denominator
            margin = left + right - err - rhs
            require(margin >= 0, (i, j, margin))
            if margin < min_margin:
                min_margin, ties = margin, 0
                first_min = i, j, value, left, right, rhs
            ties += margin == min_margin
            if (left+right-tight)*best_den < best_num*value:
                best_num, best_den = left+right-tight, value
                minimum = i, j, value, left, right
            num, den = (2*raw_l+raw_r)*q-offset, degree*value
            if num*local_den < local_num*den:
                local_num, local_den = num, den
                local_minimum = i, j, value, left, right
            count += 1
    if generate:
        require(min(out) > 0, "empty iterate")
        peak = max(out)
        return array("Q", (val*10**10//peak for val in out))
    require(count == COUNT, "incomplete grid")
    require((min_margin, ties) == (4, 5 if exact else 6), "margin regression")
    print("exact" if exact else "inward", "nodes", count, "min_margin", min_margin, "ties", ties)
    print("first_min i j f left right ceil_lambda_f", *first_min)
    print("tight_min i j f left right", *minimum)
    print("local_min i j f left right", *local_minimum, "allowance", errors[local_minimum[0]])
    return F(best_num, best_den), F(local_num, local_den)


def log_bounds(x):
    require(x > 1, "log domain")
    z = (x-1)/(x+1)
    partial = sum(2*z**i/i for i in range(1, 80, 2))
    return partial, partial + 2*z**81/(81*(1-z*z))


def show_constant(lam):
    lo, hi = log_bounds(1/lam)
    lower2, upper2 = log_bounds(F(2))
    print("lambda", lam)
    for key, bottom, top in (("log2", 8*lo/upper2, 8*hi/lower2), ("ln", 8*lo, 8*hi)):
        scale = 10**17
        x, y = isqrt(int(bottom*scale**2)), isqrt(int(top*scale**2))+1
        print(key, f"{x//scale}.{x%scale:017d} < B < {y//scale}.{y%scale:017d}")
        if key == "log2":
            require(top < F(25053671906, 10**10)**2, "strict logarithm bound")


def main(path):
    bounds = corner_bounds()
    ss, st, tt = map(max, zip(*bounds))
    print("corners 12", "coefficients", ss, st, tt)
    w = read_witness(path)
    print("sha256", HASH, "min", min(w), "max", max(w))
    ls = N*max(abs(w[ix]-w[ix-1]) for ix in range(1, COUNT) if ix % STRIDE)
    lt = (M//2)*max(abs(w[ix]-w[ix-STRIDE]) for ix in range(STRIDE, COUNT))
    err = ceil(F(7*ls+11*lt, 8*N*N)) + ceil(F(14*ls, 2*M*M*10**6))
    tight = ceil((ss*ls+st*lt)/(8*N*N) + tt*ls/(2*M*M))
    print("Ls", ls, "Lt", lt, "err", err, "tight", tight)
    improved, local = scan(w, err, tight, local_errors(bounds, ls, lt))
    require(local >= improved >= TARGET, "lambda regression")
    show_constant(TARGET)
    show_constant(improved)
    show_constant(local)
    _, signed = scan(w, err, tight, signed_errors(w, lt), exact=True)
    require(signed >= local, "signed lambda regression")
    show_constant(signed)
    print("rounded-down lambda * 10^14", int(signed*10**14))
    require(signed == F(75773871377542234122479514115609093,
                        130529908515272887009031277772800000), "exact minimum")
    print("PASS")


if __name__ == "__main__":
    main(Path(sys.argv[1] if len(sys.argv) > 1 else "new_witness.bin"))
