# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Independent machinery for the bounded-difference density function.

DEFINITION
    alpha_{k,D} := lim_{N -> infinity} f_{k,D}(N)/N, where f_{k,D}(N)
    is the greatest cardinality of a subset of [N] avoiding k-term
    arithmetic progressions with common difference in {1,...,D}.

This limiting interval density equals the maximum density over periodic
admissible sets. They attain the maximal symbol frequency of the corresponding
shift of finite type (Raff--Zeilberger, arXiv:0907.2831).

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
At a fixed period p, the LP bounds the integer optimum from above. Dividing
the integer optimum by p gives a lower bound for alpha_{k,D}. A periodic
witness and matching graph potential establish equality in M1.

CERTIFICATE FORMAT (independently checkable)
    upper bound: potential h on states with h[v] >= h[u] + q*w(u,v) - p for every edge
                 (u,v), w(u,v) the bit appended at v; then every admissible periodic set
                 has density <= p/q.
    lower bound: an explicit periodic word, re-checked by brute force on a long
                 segment without touching the constraint graph.
"""

from __future__ import annotations

import hashlib
from array import array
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
    # Each binary window has at most two predecessors. Flat signed arrays
    # avoid allocating a separate list and Python integers for every row.
    first = array("q", [-1])
    second = array("q", [-1])
    for source, state in enumerate(states):
        for bit in (0, 1):
            if bit and any(state & f == f for f in forbidden):
                continue
            nxt = ((state << 1) | bit) & mask
            target = index.get(nxt)
            if target is None:
                target = index[nxt] = len(states)
                states.append(nxt)
                first.append(-1)
                second.append(-1)
            if first[target] < 0:
                first[target] = source
            else:
                second[target] = source
    p1 = np.frombuffer(first, dtype=np.int64)
    p2 = np.frombuffer(second, dtype=np.int64)
    bits = np.fromiter((s & 1 for s in states), dtype=np.int64, count=len(states))
    return states, p1, p2, bits


def _step(scores, following, p1, p2, weights):
    # The final slot in both buffers holds -BIG. A missing predecessor (-1)
    # consequently contributes exactly the sentinel without boolean gathers.
    target = following[:-1]
    np.maximum(scores[p1], scores[p2], out=target)
    target += weights


def max_cycle_mean(states, p1, p2, bits, max_iter: int = 400000):
    """Exact maximum cycle mean of the 1-weight graph, via tropical power iteration.

    The normalised score vector is eventually periodic; the mean of one period is the
    maximum cycle mean. Only a fixed-size digest of each past vector is retained.
    """
    scores = np.zeros(len(states) + 1, dtype=np.int64)
    scores[-1] = -BIG
    following = scores.copy()
    seen: dict[bytes, tuple[int, int]] = {}
    step = 0
    while step < max_iter:
        values = scores[:-1]
        base = int(values.min())
        normalized = values - base
        # Lossless narrowing shortens the hash input on small-spread graphs.
        dtype = np.min_scalar_type(int(normalized.max()))
        sig = hashlib.blake2b(normalized.astype(dtype, copy=False), digest_size=32).digest()
        if sig in seen:
            last_step, last_base = seen[sig]
            return Fraction(base - last_base, step - last_step)
        seen[sig] = (step, base)
        _step(scores, following, p1, p2, bits)
        scores, following = following, scores
        step += 1
    raise RuntimeError("tropical power iteration did not cycle")


def potential(states, p1, p2, bits, ratio: Fraction, limit: int | None = None):
    """h[v] = max over walks ending at v of (q*#ones - p*length), floored at 0.

    Then h[v] >= h[u] + q*w(u,v) - p for every edge (u,v); that inequality is the
    upper-bound certificate for density <= p/q.
    """
    p, q = ratio.numerator, ratio.denominator
    n = len(states)
    h = np.zeros(n + 1, dtype=np.int64)
    h[-1] = -BIG
    following = h.copy()
    weights = q * bits - p
    limit = limit or min(n + 1, 50000)
    for _ in range(limit):
        _step(h, following, p1, p2, weights)
        np.maximum(following[:-1], 0, out=following[:-1])
        if np.array_equal(following, h):
            return h[:-1]
        h, following = following, h
    raise RuntimeError("potential did not stabilise")


def tight_cycle_word(states, p1, p2, bits, h, ratio: Fraction):
    """Extract an explicit periodic witness from the tight subgraph of the certificate."""
    p, q = ratio.numerator, ratio.denominator
    n = len(states)
    p1, p2, bits, h = map(np.asarray, (p1, p2, bits, h))
    weights = q * bits - p
    # Reuse the incoming edge tables. Deleting tight edges into dead ends
    # leaves exactly the states from which an infinite tight walk is possible.
    tight_edges = [(parent, (parent >= 0) & (h[parent] + weights == h)) for parent in (p1, p2)]
    live = np.zeros(n, dtype=np.int64)
    for parent, tight in tight_edges:
        live += np.bincount(parent[tight], minlength=n)
    dead = np.flatnonzero(live == 0)
    while dead.size:
        parents = np.concatenate([parent[dead[tight[dead]]] for parent, tight in tight_edges])
        np.subtract.at(live, parents, 1)
        dead = np.unique(parents[live[parents] == 0])
    surviving = live > 0
    if not surviving.any():
        raise RuntimeError("no tight cycle")
    # The original adjacency traversal chooses the first surviving target
    # in increasing state-index order. Preserve its exact periodic witness.
    successor = np.full(n, n, dtype=np.int64)
    for parent, tight in tight_edges:
        targets = np.flatnonzero(tight & surviving)
        np.minimum.at(successor, parent[targets], targets)
    seen_at: dict[int, int] = {}
    path: list[int] = []
    cur = int(np.argmax(surviving))
    while cur not in seen_at:
        seen_at[cur] = len(path)
        path.append(cur)
        cur = int(successor[cur])
    cycle = path[seen_at[cur]:]
    word = "".join(str(states[v] & 1) for v in cycle)
    return min(word[i:] + word[:i] for i in range(len(word)))


def certificate_holds(states, p1, p2, bits, h, ratio: Fraction) -> bool:
    """Re-check the upper-bound inequality on every edge (independent of the search)."""
    p, q = ratio.numerator, ratio.denominator
    if (isinstance(h, np.ndarray) and h.dtype == np.int64 and h.size
            and isinstance(bits, np.ndarray) and np.all((bits == 0) | (bits == 1))):
        bounds = np.iinfo(np.int64)
        # Include the weights themselves, since two large signed values
        # can cancel in a sum even when one cannot be stored in int64.
        low, high = -p, q - p
        if (bounds.min <= low and high <= bounds.max
                and bounds.min <= int(h.min()) + low and int(h.max()) + high <= bounds.max):
            weights = np.where(bits == 1, high, low)
            for parent in (p1, p2):
                parent = np.asarray(parent)
                valid = parent >= 0
                if np.any(h[parent[valid]] + weights[valid] > h[valid]):
                    return False
            return True
    for v in range(len(states)):
        for u in (p1[v], p2[v]):
            if u < 0:
                continue
            # Python integers keep the independent checker exact even when an
            # invalid int64 certificate would wrap in the upper inequality.
            source = h[u].item() if isinstance(h[u], np.generic) else h[u]
            target = h[v].item() if isinstance(h[v], np.generic) else h[v]
            if not source + q * int(bits[v]) - p <= target:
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
    """Unroll a complete period of starts and look far enough to see every last term."""
    if not word:
        return True
    size = len(word)
    # A whole period added to a step leaves every sampled bit unchanged.
    # Reduce each step once so even very large differences require at most
    # k periods of lookahead. All later indexing is on the unrolled string.
    steps = {d % size for d in steps}
    last_span = (k - 1) * max(steps, default=0)
    copies = max(periods, 1 + (last_span + size - 1) // size)
    seg = word * copies
    for d in steps:
        # One complete period of starting sites suffices, provided the
        # unrolled segment includes the last term from every starting site.
        for start in range(size):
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
