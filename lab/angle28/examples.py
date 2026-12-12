"""Finite illustrations only. Decimal calculations here are not proof certificates."""
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, localcontext


def raw(n, scale):
    t = D(n).ln()
    total = (1 + t).sqrt() - 1
    start = 2
    while start < t:
        total += min(D(1), t - start)
        start *= 2
    return n * (-scale * total).exp()


def count(n, scale=D("0.01"), rounding=ROUND_CEILING):
    return int(raw(n, scale).to_integral_value(rounding=rounding))


def check():
    for scale in (D("0.3"), D("0.01")):
        floor = [0] + [count(n, scale, ROUND_FLOOR) for n in range(1, 121)]
        ceil = [0] + [count(n, scale) for n in range(1, 121)]
        if (floor[2], floor[4], ceil[2], ceil[4]) != (1, 3, 2, 4):
            raise ValueError("rounding control failed")
        pairs = [(m, n) for m in range(1, 120) for n in range(1, 121-m)]
        if any(ceil[m+n] > ceil[m]+ceil[n] for m, n in pairs):
            raise ValueError("subadditivity failure")
        if any(v-u not in (0, 1) for u, v in zip(ceil, ceil[1:])):
            raise ValueError("increment failure")
        print(f"a=b={scale}: floor(4)=3 > 2*floor(2)=2, ceiling passes {len(pairs)} pairs")
    print("i   overlap/log(2)    U(2n)/(2U(n))   target")
    for i in (4, 6, 8):
        for frac in (D(0), D("0.5"), D(1)):
            z = 2**i + 1 - frac*D(2).ln()
            n = int(z.exp().to_integral_value(rounding=ROUND_CEILING))
            ratio = D(count(2*n)) / (2*count(n))
            target = (-frac*D(2).ln()/100).exp()
            print(f"{i}   {frac:>8}          {ratio:.9f}   {target:.9f}")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 160
        check()
