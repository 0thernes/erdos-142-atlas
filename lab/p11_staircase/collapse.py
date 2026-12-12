"""P11. Binary-log estimates of explicit integer lower bounds, not predictions.
Logarithms, dimension selection and fits are numerical. See paper.tex.
"""
import csv
import io
import math
import sys
from functools import lru_cache
from pathlib import Path
from statistics import mean
from windows import WINDOWS, density

ROOT = Path(__file__).resolve().parent
QUAD = 12, [(0,4), (0,3), (0,3), (0,3)]
ACTIVE = {12: (0,1,2,4,10), 16: (0,1,2,3,4,5,9,10,13)}


def levels(k):
    return (k-1).bit_length()


def window(k, degree, upgraded):
    if upgraded and degree == 1 and k >= 5:
        return WINDOWS[k]
    if upgraded and degree == 2 and k >= 8:
        if k >= 12:
            active = ACTIVE[16 if k == 16 else 12]
            return 12, [(0, 4 if j in active else 3) for j in range(16)]
        return QUAD
    return None


def cost(k, degree, upgraded):
    W = window(k, degree, upgraded)
    return -math.log2(density(W)) if W else degree


def leading(k, upgraded=True, degree=1):
    steps = []
    while 2*degree < k:
        steps.append(cost(k, degree, upgraded))
        degree *= 2
    n = 1 + len(steps)
    return n * (2**(n-1) * math.prod(steps))**(1/n)


def radix(k, D, b, upgraded):
    W = window(k, D, upgraded)
    if W:
        M, bands = W
        period = len(bands)*M
        t = ((1 << b) + period - 2)//period
        q = period*t + 1
        count = t * sum(u-l for l, u in bands) + int(bands[0][0] == 0)
        return q, count, q-1
    q = 1 << b
    count = (q-1)//(1 << D) + 1
    return q, count, count-1


@lru_cache(None)
def experiment(k, D, L, upgraded):
    # At this level the input interval has length 2^L.
    depth = levels(k) - (D.bit_length()-1)
    alpha = cost(k, D, upgraded)
    center = round(leading(k, upgraded, D) * L**(1/depth)/(depth*alpha))
    options = []
    for d in range(max(1, center-3), center+4):
        b = (L+d-1)//d
        q, h, cap = radix(k, D, b, upgraded)
        # Partition [0,q^d) into ceil(q^d / 2^L) intervals, losing at
        # most one bit of density. Exact tilings have no penalty.
        cover = 0 if (b*d == L and q == 1 << b) else 1
        loss = d*math.log2(q/h) + cover
        E = d*cap**2
        path = (d,)
        if 4*D >= k:
            loss += math.log2(E+1)
        else:
            # Shift an inner set in [0,2^ell) against [0,E].
            ell = max(1, E.bit_length())
            rec, subpath = experiment(k, 2*D, ell, upgraded)
            loss += rec + math.log2(1 + E/(1 << ell))
            path += subpath
        options.append((loss, path))
    return min(options)


def fit(points, power):
    xs = [x**power for x, y in points]
    ys = [y for x, y in points]
    return sum(x*y for x,y in zip(xs,ys))/sum(x*x for x in xs)


def rmse(points, power, slope):
    return math.sqrt(mean(((slope*x**power-y)/y)**2 for x, y in points))


def analyze():
    data = {k: [] for k in range(3,17)}
    rows = [["k","log2_N","n","dimensions","bound_loss_bits","plain_loss_bits",
             "normalized","leading","plain_leading"]]
    for k in data:
        n = levels(k)
        for j in range(8, 21):
            L = 1 << j
            plain = experiment(k,1,L,False)
            improved = experiment(k,1,L,True)
            loss, dims = min(plain, improved)
            data[k].append((L, loss))
            rows.append([k,L,n,"/".join(map(str,dims)),loss,plain[0],loss/L**(1/n),
                         leading(k),leading(k,False)])
    finite = {k: [] for k in data}
    with (ROOT/"finite.csv").open(encoding="ascii") as f:
        for row in csv.DictReader(f):
            k, N, r = (int(row[s]) for s in ("k","N","size"))
            finite[k].append((math.log2(N), math.log2(N/r)))
    fits = [["sample","k","n","training_slope","group_slope","own_rmsre",
             "group_rmsre","sqrt_rmsre","cube_rmsre","fourth_rmsre","linear_rmsre"]]
    for name, sample, cut in [("construction", data, 9), ("finite", finite, 33)]:
        for k, pts in sample.items():
            if len(pts) != (13 if name == "construction" else 49):
                raise ValueError((name, k, len(pts)))
            train, test = pts[:cut], pts[cut:]
            n = levels(k)
            group = [xy for other in sample if levels(other) == n for xy in sample[other][:cut]]
            own, pooled = fit(train,1/n), fit(group,1/n)
            err = [rmse(test,p,fit(train,p)) for p in (1/2,1/3,1/4,1)]
            fits.append([name,k,n,own,pooled,rmse(test,1/n,own),rmse(test,1/n,pooled),*err])
        block = [r for r in fits if r[0] == name]
        print(name, "pooled RMSRE (own, group, half, third, quarter, one)",
              [round(math.sqrt(mean(r[j]**2 for r in block)),6) for j in range(5,11)])
    for name, table in [("bounds", rows), ("fits", fits)]:
        stream = io.StringIO()
        writer = csv.writer(stream, lineterminator="\n")
        for row in table:
            writer.writerow([f"{x:.9f}" if isinstance(x,float) else x for x in row])
        path = ROOT/(name+".csv")
        if sys.argv[1:] == ["--write"]:
            path.write_bytes(stream.getvalue().encode("ascii"))
        elif path.read_text("ascii") != stream.getvalue():
            raise ValueError("different output in " + name)
    for k in data:
        print(k, "leading %.7f  final normalized %.7f" %
              (leading(k), data[k][-1][1]/data[k][-1][0]**(1/levels(k))))


if __name__ == "__main__":
    analyze()
