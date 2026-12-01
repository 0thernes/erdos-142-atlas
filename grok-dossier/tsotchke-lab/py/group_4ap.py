#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Grok seat check of MC25: maximum 4-AP-free density in groups of order 64.
A 4-AP is the set {x, xg, xg^2, xg^3} of 4 DISTINCT elements (right progressions; g of order >= 4).
Compares the Heisenberg group H(Z_4) with abelian groups of the same order (Z_4^3, Z_8^2, Z_64, ...)
and with Z_4 itself.  Exact MILP (HiGHS)."""
import itertools, json, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
def heis(m):
    E = list(itertools.product(range(m), repeat=3))
    mul = lambda x, y: ((x[0]+y[0]) % m, (x[1]+y[1]) % m, (x[2]+y[2]+x[0]*y[1]) % m)
    return E, mul
def abel(mods):
    E = list(itertools.product(*[range(q) for q in mods]))
    mul = lambda x, y: tuple((a+b) % q for a, b, q in zip(x, y, mods))
    return E, mul
def solve(name, E, mul):
    ix = {e: i for i, e in enumerate(E)}; aps = set()
    for x in E:
        for g in E:
            p = [x]
            for _ in range(3): p.append(mul(p[-1], g))
            if len(set(p)) == 4: aps.add(frozenset(ix[e] for e in p))
    n = len(E); A = lil_matrix((len(aps), n))
    for r, s in enumerate(aps):
        for j in s: A[r, j] = 1
    res = milp(-np.ones(n), constraints=LinearConstraint(A.tocsr(), -np.inf, 3), integrality=np.ones(n), bounds=Bounds(0, 1), options={"time_limit": 900})
    v = int(round(-res.fun))
    return dict(group=name, order=n, distinct_4AP_sets=len(aps), max_4AP_free=v, density=v/n, status=int(res.status))
for name, (E, mul) in [("Z_4", abel([4])), ("H(Z_4) Heisenberg", heis(4)), ("Z_4^3", abel([4,4,4])), ("Z_8^2", abel([8,8])),
                       ("Z_2^2xZ_16", abel([2,2,16])), ("Z_64", abel([64])), ("Z_2xZ_4xZ_8", abel([2,4,8])), ("H(Z_3) Heisenberg", heis(3))]:
    print(json.dumps(solve(name, E, mul)), flush=True)
