# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Independent machinery for the bounded-difference density function.

DEFINITION
    alpha_{k,D} := max{ |A| / N : A subset of [N], A contains no non-trivial
                    k-term arithmetic progression with common difference in {1..D} }.

The supremum over all subsets of Z equals the maximum density over *periodic* sets,
because the admissible sets form a shift of finite type and the maximal symbol
frequency of an SFT is attained at a periodic orbit (Raff--Zeilberger, arXiv:0907.2831).

CYCLIC REFORMULATION (proved here, used as an independent computation route)
    alpha_{k,D} = max_{p >= 1} cap_{k,D}(Z_p) / p,
    cap_{k,D}(Z_p) := max{ |B| : B subset of Z_p, no r and d in [1,D] with
                                  r, r+d, ..., r+(k-1)d all in B }.
A p-periodic set of integers with residue set B is admissible for {1..D} exactly when B
is admissible in Z_p, so the identity is just "periodic sets suffice".

THREE MUTUALLY INDEPENDENT COMPUTATION ROUTES
    M1  max-plus (tropical) cycle mean on the (k-1)*D constraint graph, numpy.
    M2  integer program over Z_p solved by HiGHS MILP (scipy.optimize.milp).
    M3  linear-programming relaxation over Z_p solved by HiGHS (scipy.optimize.linprog).
M3 upper-bounds M2, which lower-bounds alpha_{k,D}; M1 claims equality and ships a
machine-checkable potential certificate.

CERTIFICATE FORMAT (independently checkable)
    upper bound: potential h on states with h[v] >= h[u] + q*w(u,v) - p for every edge
                 (u,v), w(u,v) the bit appended at v; then every admissible periodic set
                 has density <= p/q.
    lower bound: an explicit periodic word, re-checked by brute force on a long
                 segment without touching the constraint graph.
"""

from __future__ import annotations

import hashlib
from fractions import Fraction

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

BIG = np.int64(1) << np.int64(60)


# --------------------------------------------------------------------------------------
# M1: constraint graph + max-plus cycle mean
# --------------------------------------------------------------------------------------
def build_graph(k: int, steps: tuple[int, ...]):
    """Return (states, pred1, pred2, bits).

    A state records the last (k-1)*max(steps) bits of the indicator sequence.  Appending
    bit 1 is forbidden when the window already completes a k-term progression of one of
    the allowed differences.
    """
    width = (k - 1) * max(steps)
    mask = (1 << width) - 1
    forbidden = [sum(1 << (j * d - 1) for j in range(1, k)) for d in steps]
    states = [0]
    index = {0: 0}
    preds: list[list[int]] = [[]]
    for source, state in enumerate(states):
        for bit in (0, 1):
            if bit and any(state & f == f for f in forbidden):
                continue
            nxt = ((state << 1) | bit) & mask
            if nxt not in index:
                index[nxt] = len(states)
                states.append(nxt)
                preds.append([])
            preds[index[nxt]].append(source)
    n = len(states)
    p1 = np.full(n, -1, dtype=np.int64)
    p2 = np.full(n, -1, dtype=np.int64)
    for v, ps in enumerate(preds):
        if len(ps) == 1:
            p1[v] = ps[0]
        elif len(ps) == 2:
            p1[v], p2[v] = ps
        else:
            raise AssertionError("state " + str(v) + " has " + str(len(ps)) + " predecessors")
    bits = np.fromiter((s & 1 for s in states), dtype=np.int64, count=n)
    return states, p1, p2, bits


def _step(scores, p1, p2, bits, scale: int = 1):
    cand = np.full(scores.shape, -BIG, dtype=np.int64)
    m1 = p1 >= 0
    cand[m1] = scores[p1[m1]]
    m2 = p2 >= 0
    # cand[m2] is a COPY under boolean indexing: assign back, do not write via an out= view.
    cand[m2] = np.maximum(cand[m2], scores[p2[m2]])
    return cand + scale * bits


def max_cycle_mean(states, p1, p2, bits, max_iter: int = 400000):
    """Exact maximum cycle mean of the 1-weight graph, via tropical power iteration.

    The normalised score vector is eventually periodic; the mean of one period is the
    maximum cycle mean.  Signatures are hashed so memory stays O(1) in the state count.
    """
    scores = np.zeros(len(states), dtype=np.int64)
    seen: dict[bytes, tuple[int, int]] = {}
    step = 0
    while step < max_iter:
        base = int(scores.min())
        sig = hashlib.blake2b((scores - base).tobytes(), digest_size=32).digest()
        if sig in seen:
            last_step, last_base = seen[sig]
            return Fraction(base - last_base, step - last_step)
        seen[sig] = (step, base)
        scores = _step(scores, p1, p2, bits)
        step += 1
    raise RuntimeError("tropical power iteration did not cycle")


def potential(states, p1, p2, bits, ratio: Fraction, limit: int | None = None):
    """h[v] = max over walks ending at v of (q*#ones - p*length), floored at 0.

    Then h[v] >= h[u] + q*w(u,v) - p for every edge (u,v); that inequality is the
    upper-bound certificate for density <= p/q.
    """
    p, q = ratio.numerator, ratio.denominator
    n = len(states)
    h = np.zeros(n, dtype=np.int64)
    limit = limit or min(n + 1, 50000)
    for _ in range(limit):
        new = _step(h, p1, p2, bits, scale=q) - p
        np.maximum(new, 0, out=new)
        if np.array_equal(new, h):
            return h
        h = new
    raise RuntimeError("potential did not stabilise")


def tight_cycle_word(states, p1, p2, bits, h, ratio: Fraction):
    """Extract an explicit periodic witness from the tight subgraph of the certificate."""
    p, q = ratio.numerator, ratio.denominator
    n = len(states)
    succ: list[list[int]] = [[] for _ in range(n)]
    rev: list[list[int]] = [[] for _ in range(n)]
    for v in range(n):
        for u in (p1[v], p2[v]):
            if u < 0:
                continue
            if h[u] + q * int(bits[v]) - p == h[v]:
                succ[u].append(v)
                rev[v].append(u)
    live = np.array([len(s) for s in succ], dtype=np.int64)
    stack = [v for v in range(n) if live[v] == 0]
    while stack:
        v = stack.pop()
        for u in rev[v]:
            live[u] -= 1
            if live[u] == 0:
                stack.append(u)
    start = next((v for v in range(n) if live[v] > 0), None)
    if start is None:
        raise RuntimeError("no tight cycle")
    seen_at: dict[int, int] = {}
    path: list[int] = []
    cur = start
    while cur not in seen_at:
        seen_at[cur] = len(path)
        path.append(cur)
        nxt = [v for v in succ[cur] if live[v] > 0]
        if not nxt:
            raise RuntimeError("tight walk dead-ends")
        cur = nxt[0]
    cycle = path[seen_at[cur]:]
    word = "".join(str(states[v] & 1) for v in cycle)
    rotations = [word[i:] + word[:i] for i in range(len(word))]
    return min(rotations)


def certificate_holds(states, p1, p2, bits, h, ratio: Fraction) -> bool:
    """Re-check the upper-bound inequality on every edge (independent of the search)."""
    p, q = ratio.numerator, ratio.denominator
    for v in range(len(states)):
        for u in (p1[v], p2[v]):
            if u < 0:
                continue
            if h[u] + q * int(bits[v]) - p > h[v]:
                return False
    return True


# --------------------------------------------------------------------------------------
# direct (graph-free) word checks
# --------------------------------------------------------------------------------------
def word_avoids(word: str, k: int, steps) -> bool:
    """Brute force on the infinite periodic word: no k-AP of an allowed difference."""
    p = len(word)
    for d in steps:
        for start in range(p):
            for j in range(k):
                if word[(start + j * d) % p] != "1":
                    break
            else:
                return False
    return True


def long_segment_avoids(word: str, k: int, steps, periods: int = 3) -> bool:
    """Same statement checked on a long finite segment, without modular reasoning."""
    seg = word * periods
    n = len(seg)
    for d in steps:
        for start in range(n - (k - 1) * d):
            if all(seg[start + j * d] == "1" for j in range(k)):
                return False
    return True


# --------------------------------------------------------------------------------------
# M2 / M3: cyclic integer and linear programs
# --------------------------------------------------------------------------------------
def _cyclic_matrix(k: int, steps, p: int):
    rows, cols, data = [], [], []
    row = 0
    for d in steps:
        for r in range(p):
            for j in range(k):
                rows.append(row)
                cols.append((r + j * d) % p)
                data.append(1.0)
            row += 1
    matrix = coo_matrix((data, (rows, cols)), shape=(row, p)).tocsr()
    return matrix, row


def cyclic_cap_milp(k: int, steps, p: int, time_limit: float = 120.0):
    """Exact cap_{k,steps}(Z_p) by HiGHS MILP.  Returns (cap, message)."""
    matrix, row = _cyclic_matrix(k, steps, p)
    constraints = LinearConstraint(matrix, -np.inf, np.full(row, float(k - 1)))
    res = milp(
        c=-np.ones(p),
        constraints=constraints,
        integrality=np.ones(p),
        bounds=Bounds(0, 1),
        options={"time_limit": time_limit},
    )
    if res.status != 0:
        return None, res.message
    return int(round(-res.fun)), res.message


def cyclic_cap_lp(k: int, steps, p: int):
    """Linear relaxation of the same program: an upper bound on cap_{k,steps}(Z_p)."""
    from scipy.optimize import linprog

    matrix, row = _cyclic_matrix(k, steps, p)
    res = linprog(
        c=-np.ones(p),
        A_ub=matrix,
        b_ub=np.full(row, float(k - 1)),
        bounds=(0, 1),
        method="highs",
    )
    if not res.success:
        return None
    return float(-res.fun)
