# SPDX-License-Identifier: Apache-2.0
"""Standalone exact checks for the P9 draft. Python 3.9+, no dependencies."""
from fractions import Fraction as Q
from math import comb


def check(name, condition):
    if not condition:
        raise ArithmeticError(name)
    print("PASS", name)


def conv(f, g):
    return [sum(v * g[(x - y) % len(g)] for y, v in enumerate(f))
            for x in range(len(g))]


def power(f, k):
    z = [1] + [0] * (len(f) - 1)
    for _ in range(k):
        z = conv(z, f)
    return z


def witness():
    # Singleton uniform probability masses. The counting convention cancels
    # the normalized expectations and density factors in the original.
    for k in (1, 2, 9, 18):
        n = 2 * k + 1
        zero = [1] + [0] * (n - 1)
        x = [0, 1] + [0] * (n - 2)
        nx = x[:1] + x[:0:-1]
        f = conv(conv(zero, zero), zero)
        wrong = conv(power(x, k), f)
        right = conv(power(conv(x, nx), k), f)
        check(f"order {n}, power {k}, ordinary error 1 and balanced error 0",
              max(abs(a - b) for a, b in zip(wrong, f)) == 1 and right == f)


def budgets():
    # Each check is a rational comparison, never a real logarithm evaluation.
    # Use 1/2 <= ln 2 <= 1 and exp(1) < 3 in the coarse majorants.
    c = Q(1, 2**24)
    check("regularity and lift", 6 * Q(3, 50) < Q(1, 2)
          and 1 / (1 + 600*c) - Q(1, 2) >= Q(3, 8)
          and 1200*c < Q(1, 32))
    check("even moment", Q(comb(32, 4), 8**4) > Q(17, 16)**32)
    check("common dense slices", 2 / (1 + 100*c) > 2 - Q(1, 4096)
          and Q(2047, 2048)**3 > Q(1, 2))
    check("first sift", 4 * Q(127, 128)**1024 < Q(1, 128)
          and Q(127, 128)**2 * Q(33, 32) > Q(129, 128))
    check("terminal sift", 4 * Q(1023, 1024)**(2**14) < Q(1, 4096))
    check("sifting cost", max(2**11 + 2, 2) + 2 * 2**15 + 2**14 + 2 < 2**18)
    r = 2**18 + 4
    m = 2**53
    D = 2**76
    check("sample and spectrum", 4 + 2**18 <= r
          and (18 * 4096)**2 * 6 * r + 1 <= m
          and 16 * (3 + m * (1 + 2**18)) + 1 <= D)
    def tail(q):
        return 256 * max(Q(1, 2**17), Q(2, 2**(2*q)))
    check("Fourier budget with failing q=8 control", tail(9) == Q(1, 512) < tail(8))
    a = Q(255, 256) * Q(2047, 2048)
    check("increment", Q(1023, 1024) * Q(2047, 2048) >= Q(511, 512)
          and a * Q(129, 128) >= Q(1025, 1024)
          and a**4 * Q(129, 128)**3 > 1)
    check("rank and radius", 320000 * 2**17 < 2**36
          and 1 + 4097 * D < 2**89
          and 8 * 122 + 36 + 2 * 96 + 82 == 1286
          and 1286 * 4097 + 366 * 8 + 244 < 2**23)
    check("terminal majorants and coefficient",
          8 + 2 * 2**89 * (2**23 + 3) < 2**114
          and 2**114 * 6**6 * 3 < 2**132 == 2**(22*6)
          and Q(11,4) * Q(33,16) < Q(17,12)**5)


def scales():
    check("dyadic boundary including a failing m=5 control",
          7*5 >= 2**5 and all(7*m * 2**(6*u) < 2**m
                              for u in range(100) for m in (7*u+6, 7*u+7)))
    check("Rankin length classes",
          [(k-1).bit_length() for k in (32, 33, 64, 65)] == [5, 6, 6, 7])
    for depth in range(1, 9):
        e = 1  # C = 0
        for _ in range(depth - 1):
            e = 1 + 2*e
        if e != 2**depth - 1:
            raise ArithmeticError("scalar dimension recurrence")
    check("scalar degree at D=3, C=0", 2**3 - 1 > 6)


if __name__ == "__main__":
    witness()
    budgets()
    scales()
    print("Scope: finite arithmetic and witness checks only.")
