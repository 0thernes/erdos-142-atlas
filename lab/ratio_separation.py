#!/usr/bin/env python3
"""Check the exponent arithmetic behind the r3/r_j separation note.

The separation is asymptotic: the exponent
    E(N) = -c (log N / log log N)^(1/6) + C (log N)^(1/7)
tends to -infinity because (log N)^(1/6) beats (log N)^(1/7), but the
crossover can be astronomically far out.  This script reports both the
thresholds and the crossover for c = C = 1, so the note cannot pretend the
inequality is visible at small N.
"""
from __future__ import annotations

import math

def threshold(exponent: float) -> int:
    # need 1/ceil(log2 m) < exponent  =>  ceil(log2 m) > 1/exponent
    k = math.ceil(1 / exponent)
    return 2 ** k + 1

print("== thresholds ==")
for name, e in [("Kelley-Meka 1/12", 1/12), ("Bloom-Sisask 1/9", 1/9), ("Raghavan 1/6", 1/6)]:
    m = threshold(e)
    print(f"{name}: ceil(log2 m) = {math.ceil(math.log2(m))} > {1/e:.1f}; m >= {m}")

# E as a function of u = log log N (so log N = e^u, avoiding overflow).
def E(u: float, c: float = 1.0, C: float = 1.0) -> float:
    x = math.exp(u)                      # x = log N
    return -c * (x / math.log(x)) ** (1 / 6) + C * x ** (1 / 7)

def bisect(lo: float, hi: float) -> float:
    for _ in range(200):
        mid = (lo + hi) / 2
        if E(lo) * E(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2

print("\n== crossover for c = C = 1 ==")
print(f"E(u) at u=1:  {E(1):+.4f}   (negative: no separation yet)")
print(f"E(u) at u=5:  {E(5):+.4f}   (positive)")
print(f"E(u) at u=20: {E(20):+.4f}   (positive)")
print(f"E(u) at u=25: {E(25):+.4f}   (negative)")
u1 = bisect(1.0, 5.0)      # small crossover, N ~ 27
u2 = bisect(20.0, 25.0)    # the relevant one
print(f"small root: u = log log N = {u1:.4f}  -> log N = {math.exp(u1):.3f}  -> N ~ {math.exp(math.exp(u1)):.1f}")
print(f"large root: u = log log N = {u2:.4f}  -> log N = {math.exp(u2):.4e}  -> N ~ exp({math.exp(u2):.4e})")
print(f"So E(N) > 0 for 26 < N < exp({math.exp(u2):.4e}): the ratio is NOT yet decaying;")
print("the separation is only asymptotic and cannot be numerically witnessed.")

print("\n== sample exponents (c = C = 1) ==")
for N in [10**6, 10**12, 10**50, 10**200]:
    x = math.log(N)
    e = -(x / math.log(x)) ** (1 / 6) + x ** (1 / 7)
    print(f"N=1e{int(math.log10(N))}: E={e:+.4f}")
