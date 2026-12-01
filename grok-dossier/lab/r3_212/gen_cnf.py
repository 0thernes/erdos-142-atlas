#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""DIMACS CNF: is there a 3-AP-free S subset of [1,N] with |S| >= T?

Encoding: x_i (i in S); order-encoded prefix counters C[i][v] <-> |S cap [1,i]| >= v (exact, both
directions); every interval [i+1,j] has at most r_3(j-i) elements (r_3 from OEIS A003002 b-file
values for lengths < N, used as already-established exact values); total >= T; reflection symmetry
broken by |S cap [1,floor(N/2)]| <= floor(T/2). Valid: if some 3-AP-free S has >= T elements, a T-element
subset does too; [1,floor(N/2)] and its mirror image are disjoint, so one of them holds <= floor(T/2) of
those T elements, and reflecting x -> N+1-x preserves 3-AP-freeness and all interval bounds.
Usage: gen_cnf.py N T bfile out.cnf"""
import sys

def main():
    N, T = int(sys.argv[1]), int(sys.argv[2])
    r = {0: 0}
    for line in open(sys.argv[3]):
        p = line.split()
        if len(p) == 2: r[int(p[0])] = int(p[1])
    x = lambda i: i  # 1..N
    nv = N
    C = {}
    for i in range(1, N + 1):
        for v in range(1, min(i, T) + 1):
            nv += 1; C[i, v] = nv
    cl = []
    def c(i, v):  # literal for count_i >= v ; None means constant
        if v <= 0: return True
        if v > i or v > T: return False
        return C[i, v]
    def add(lits):
        out = []
        for l in lits:
            if l is True or (isinstance(l, tuple) and l[1] is False): return
            if l is False or (isinstance(l, tuple) and l[1] is True): continue
            out.append(-l[0] if isinstance(l, tuple) else l)
        cl.append(out)
    neg = lambda l: (l, l) if isinstance(l, bool) else (l, None)
    def N_(l):  # negation helper
        if l is True: return False
        if l is False: return True
        return -l
    for i in range(1, N + 1):
        for v in range(1, min(i, T) + 1):
            a, b, z = c(i - 1, v), c(i - 1, v - 1), C[i, v]
            # z <- a ; z <- b & x_i ; z -> a | x_i ; z -> a | b
            add2 = lambda ls: _add(cl, ls)
            _add(cl, [N_(a), z]); _add(cl, [N_(b), -x(i), z])
            _add(cl, [-z, a, x(i)]); _add(cl, [-z, a, b])
    for d in range(1, (N - 1) // 2 + 1):
        for a in range(1, N - 2 * d + 1):
            cl.append([-a, -(a + d), -(a + 2 * d)])
    for i in range(0, N):
        for j in range(i + 1, N + 1):
            L = j - i
            if L >= N: continue  # r_3(N) itself is the unknown
            rr = r[L]
            for v in range(0, T + 1):
                if v + rr + 1 > T: break
                _add(cl, [N_(c(j, v + rr + 1)), c(i, v + 1)])
    _add(cl, [c(N, T)])
    _add(cl, [N_(c(N // 2, T // 2 + 1))])
    with open(sys.argv[4], "w") as f:
        f.write(f"p cnf {nv} {len(cl)}\n")
        for k in cl: f.write(" ".join(map(str, k)) + " 0\n")
    print(f"N={N} T={T} vars={nv} clauses={len(cl)}")

def _add(cl, lits):
    out = []
    for l in lits:
        if l is True: return
        if l is False: continue
        out.append(l)
    cl.append(out)

if __name__ == "__main__":
    main()
