"""Independent re-derivation of the finite-range densities delta_k(D).

delta_k(D) = sup density of an infinite 0/1 word with no k ones at positions
x, x+d, ..., x+(k-1)d for any integer step 1 <= d <= D.

Written for the Opus cross-model audit WITHOUT reusing any code from
finite_range.py.  Differences from the Codex implementation:
  * window encoding: bit 0 = OLDEST position, bit W-1 = newest (Codex: LSB = newest)
  * vertex set built by DFS enumeration of all k-AP-free windows of length
    W=(k-1)D (Codex: BFS from the zero state); reachability is then checked.
  * exact max-mean-cycle by Howard policy iteration in max-plus algebra with
    integer-scaled biases (Codex: max-plus value iteration until a normalized
    repeat, then Bellman-Ford style potential).
  * an independent "future-value" potential X with X(v) - X(u) >= q*b - p on
    every edge v -> u (opposite orientation to the Codex potential) is
    produced and checked on every edge.
  * Karp's theorem (exact, integer cross-multiplication) for graphs with
    at most KARP_LIMIT vertices.
  * exhaustive periodic-word search (max independent set in the residue
    hypergraph) for small periods.
Everything is exact integer / Fraction arithmetic.  Python >= 3.8.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from fractions import Fraction
from math import gcd
from pathlib import Path

KARP_LIMIT = 5000


# --------------------------------------------------------------------------
# graph
# --------------------------------------------------------------------------
def ap_free_windows(k, D):
    """All 0/1 windows of length W=(k-1)D (bit i = position i, oldest first)
    containing no k-AP of ones (every AP inside such a window has step < D).
    Enumerated by DFS over positions 0..W-1."""
    W = (k - 1) * D
    out = []

    def rec(pos, mask):
        if pos == W:
            out.append(mask)
            return
        rec(pos + 1, mask)  # 0 at pos
        # 1 at pos: check APs whose largest term is pos
        ok = True
        for d in range(1, pos // (k - 1) + 1):
            if all((mask >> (pos - j * d)) & 1 for j in range(1, k)):
                ok = False
                break
        if ok:
            rec(pos + 1, mask | (1 << pos))

    rec(0, 0)
    return W, out


def build(k, D):
    W, verts = ap_free_windows(k, D)
    index = {s: i for i, s in enumerate(verts)}
    top = W - 1
    succ0 = [0] * len(verts)
    succ1 = [-1] * len(verts)
    for i, s in enumerate(verts):
        succ0[i] = index[s >> 1]
        # appending 1 at new position W-1; earlier AP terms at old positions W - j d
        bad = False
        for d in range(1, D + 1):
            if all((s >> (W - j * d)) & 1 for j in range(1, k)):
                bad = True
                break
        if not bad:
            t = (s >> 1) | (1 << top)
            succ1[i] = index[t]  # KeyError here would be a bug: window must be AP-free
    return verts, index, succ0, succ1


def reachable_from(start, succ0, succ1):
    seen = [False] * len(succ0)
    seen[start] = True
    stack = [start]
    while stack:
        v = stack.pop()
        for u in (succ0[v], succ1[v]):
            if u >= 0 and not seen[u]:
                seen[u] = True
                stack.append(u)
    return sum(seen)


def reverse_reachable(target, succ0, succ1):
    n = len(succ0)
    pred = [[] for _ in range(n)]
    for v in range(n):
        pred[succ0[v]].append(v)
        if succ1[v] >= 0:
            pred[succ1[v]].append(v)
    seen = [False] * n
    seen[target] = True
    stack = [target]
    while stack:
        v = stack.pop()
        for u in pred[v]:
            if not seen[u]:
                seen[u] = True
                stack.append(u)
    return sum(seen)


# --------------------------------------------------------------------------
# Howard policy iteration (max-plus), exact
# --------------------------------------------------------------------------
def howard(succ0, succ1, max_iter=100000):
    n = len(succ0)
    pol = [1 if succ1[v] >= 0 else 0 for v in range(n)]  # greedy start
    iters = 0
    while True:
        iters += 1
        if iters > max_iter:
            raise RuntimeError("Howard did not terminate")
        nxt = [succ1[v] if pol[v] else succ0[v] for v in range(n)]
        # ---- evaluation: eta = (p, q) reduced, X = q * bias (integer)
        P = [0] * n
        Q = [0] * n
        X = [0] * n
        state = [0] * n  # 0 new, 1 on current path, 2 done
        for s in range(n):
            if state[s]:
                continue
            path = []
            v = s
            while state[v] == 0:
                state[v] = 1
                path.append(v)
                v = nxt[v]
            if state[v] == 1:  # new cycle, starting at v inside path
                i0 = path.index(v)
                cyc = path[i0:]
                S = sum(pol[u] for u in cyc)
                L = len(cyc)
                g = gcd(S, L)
                p, q = S // g, L // g
                root = min(cyc)
                r_at = cyc.index(root)
                order = cyc[r_at:] + cyc[:r_at]  # root, nxt(root), ...
                for u in order:
                    P[u], Q[u] = p, q
                X[root] = 0
                # walk backwards around cycle from the vertex preceding root
                for u in reversed(order[1:]):
                    X[u] = q * pol[u] - p + X[nxt[u]]
                # sanity: root consistency
                if q * pol[root] - p + X[nxt[root]] != X[root]:
                    raise AssertionError("cycle bias inconsistent")
                for u in cyc:
                    state[u] = 2
                path = path[:i0]
            # tree part of path, backwards
            for u in reversed(path):
                w = nxt[u]
                P[u], Q[u] = P[w], Q[w]
                X[u] = Q[u] * pol[u] - P[u] + X[w]
                state[u] = 2
        # ---- improvement 1: eta
        changed = False
        for v in range(n):
            pv, qv = P[v], Q[v]
            best_b = pol[v]
            bp, bq = pv, qv
            for b, u in ((0, succ0[v]), (1, succ1[v])):
                if u < 0:
                    continue
                if P[u] * bq > bp * Q[u]:
                    bp, bq, best_b = P[u], Q[u], b
            if best_b != pol[v]:
                pol[v] = best_b
                changed = True
        if changed:
            continue
        # ---- improvement 2: bias within equal eta
        for v in range(n):
            pv, qv = P[v], Q[v]
            cur = X[v]
            best_b = pol[v]
            for b, u in ((0, succ0[v]), (1, succ1[v])):
                if u < 0 or b == pol[v]:
                    continue
                if P[u] * qv != pv * Q[u]:
                    continue
                val = qv * b - pv + X[u]
                if val > cur:
                    cur, best_b = val, b
            if best_b != pol[v]:
                pol[v] = best_b
                changed = True
        if not changed:
            return pol, nxt, P, Q, X, iters


def certify(succ0, succ1, p, q, X):
    """Check X(v) - X(u) >= q*b - p on every edge v -(b)-> u."""
    worst = None
    for v in range(len(succ0)):
        for b, u in ((0, succ0[v]), (1, succ1[v])):
            if u < 0:
                continue
            slack = X[v] - X[u] - (q * b - p)
            if slack < 0:
                return False, (v, u, b, slack)
            if worst is None or slack < worst:
                worst = slack
    return True, worst


def optimal_cycle_word(pol, nxt, P, Q, p, q, start_candidates):
    # follow the final policy from a vertex whose eta is optimal
    for s in start_candidates:
        if P[s] * q == p * Q[s]:
            seen = {}
            v = s
            path = []
            while v not in seen:
                seen[v] = len(path)
                path.append(v)
                v = nxt[v]
            cyc = path[seen[v]:]
            return "".join(str(pol[u]) for u in cyc)
    return None


# --------------------------------------------------------------------------
# Karp (exact) for small graphs
# --------------------------------------------------------------------------
def karp(succ0, succ1, source):
    """Karp's theorem for the MAXIMUM cycle mean of a strongly connected graph:
    lambda = max_v min_{0<=j<n} (F_n(v)-F_j(v))/(n-j), F_j(v) = max weight of a
    walk with exactly j edges from `source` to v (undefined walks ignored).
    Integer cross-multiplication only; F stored as array('i') rows, -1 = undefined
    (weights are 0/1 so defined values are >= 0)."""
    from array import array
    n = len(succ0)
    pred0 = [[] for _ in range(n)]
    for v in range(n):
        pred0[succ0[v]].append((v, 0))
        if succ1[v] >= 0:
            pred0[succ1[v]].append((v, 1))
    F = [array("i", [-1]) * n for _ in range(n + 1)]
    F[0][source] = 0
    for j in range(n):
        Fj, Fn = F[j], F[j + 1]
        for v in range(n):
            best = -1
            for u, b in pred0[v]:
                fu = Fj[u]
                if fu >= 0 and fu + b > best:
                    best = fu + b
            Fn[v] = best
    bnum, bden = None, None
    Fl = F[n]
    for v in range(n):
        fn = Fl[v]
        if fn < 0:
            continue
        mnum, mden = None, None
        for j in range(n):
            fj = F[j][v]
            if fj < 0:
                continue
            num, den = fn - fj, n - j
            if mnum is None or num * mden < mnum * den:
                mnum, mden = num, den
        if mnum is not None and (bnum is None or mnum * bden > bnum * mden):
            bnum, bden = mnum, mden
    return Fraction(bnum, bden)


# --------------------------------------------------------------------------
# periodic words
# --------------------------------------------------------------------------
def periodic_avoids_integer(word, k, D):
    """Check the infinite periodic word directly on integer positions: every AP
    with step d<=D in the bi-infinite word is a translate of one starting in
    [0, p).  Positions are reduced mod p only for lookup."""
    p = len(word)
    bits = [c == "1" for c in word]
    for d in range(1, D + 1):
        for x in range(p):
            if all(bits[(x + j * d) % p] for j in range(k)):
                return False, (x, d)
    return True, None


def primitive_period(word):
    p = len(word)
    for t in range(1, p + 1):
        if p % t == 0 and word == word[:t] * (p // t):
            return t
    return p


def canonical_rotation(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def best_periodic(k, D, p, need_at_least=0):
    """Max ones in a length-p word whose periodic extension avoids k-APs with
    steps 1..D.  Branch and bound over residues 0..p-1 (fix residue 0 = 1 by
    rotation if any one exists)."""
    # hyperedges as residue sets
    edges = set()
    for d in range(1, D + 1):
        for x in range(p):
            e = frozenset((x + j * d) % p for j in range(k))
            edges.add(e)
    if any(len(e) == 1 for e in edges):
        return 0, ""
    # for each residue r, list of masks of the OTHER residues of edges containing r
    by_max = [[] for _ in range(p)]  # edges indexed by their largest residue
    for e in edges:
        mx = max(e)
        by_max[mx].append(sum(1 << r for r in e if r != mx))
    best = [0, 0]

    def rec(pos, mask, size):
        if size + (p - pos) <= best[0]:
            return
        if pos == p:
            if size > best[0]:
                best[0], best[1] = size, mask
            return
        # try 1
        if all(mask & m != m for m in by_max[pos]):
            rec(pos + 1, mask | (1 << pos), size + 1)
        if pos > 0:  # residue 0 forced to 1 (rotation), unless empty optimum
            rec(pos + 1, mask, size)

    best[0] = max(need_at_least - 1, 0)
    rec(0, 0, 0)
    if best[1] == 0:
        return 0, ""
    word = "".join("1" if (best[1] >> r) & 1 else "0" for r in range(p))
    return best[0], word


# --------------------------------------------------------------------------
def run_case(k, D, codex_record=None, periodic_max=0):
    t0 = time.perf_counter()
    verts, index, succ0, succ1 = build(k, D)
    n = len(verts)
    E = n + sum(1 for x in succ1 if x >= 0)
    zero = index[0]
    reach = reachable_from(zero, succ0, succ1)
    coreach = reverse_reachable(zero, succ0, succ1)
    pol, nxt, P, Q, X, iters = howard(succ0, succ1)
    # strongly connected -> all eta equal
    etas = {Fraction(P[v], Q[v]) for v in range(n)}
    lam = max(etas)
    p, q = lam.numerator, lam.denominator
    ok, worst = certify(succ0, succ1, p, q, X)
    word = optimal_cycle_word(pol, nxt, P, Q, p, q, range(n))
    avoid, bad = periodic_avoids_integer(word, k, D)
    rec = {
        "k": k, "D": D, "vertices": n, "edges": E,
        "reachable_from_zero": reach, "coreachable_to_zero": coreach,
        "density_howard": str(lam), "howard_iterations": iters,
        "distinct_eta_values_at_end": len(etas),
        "future_potential_certificate_ok": ok,
        "potential_span_X": max(X) - min(X),
        "howard_word_canonical": canonical_rotation(word),
        "howard_word_length": len(word),
        "howard_word_primitive_period": primitive_period(word),
        "howard_word_density": str(Fraction(word.count("1"), len(word))),
        "howard_word_avoids_steps_1_to_D": avoid,
    }
    if n <= KARP_LIMIT:
        rec["density_karp"] = str(karp(succ0, succ1, zero))
    if periodic_max:
        best = Fraction(0)
        table = {}
        for per in range(1, periodic_max + 1):
            ones, w = best_periodic(k, D, per)
            table[per] = ones
            if per and Fraction(ones, per) > best:
                best = Fraction(ones, per)
        rec["periodic_search_max_period"] = periodic_max
        rec["periodic_search_best_density"] = str(best)
        rec["periodic_search_ones_by_period"] = table
        first = next((per for per in range(1, periodic_max + 1)
                      if table[per] and Fraction(table[per], per) == lam), None)
        rec["smallest_period_attaining_density"] = first
    if codex_record is not None:
        cw = codex_record["periodic_word"]
        cav, _ = periodic_avoids_integer(cw, k, D)
        rec["codex_density"] = codex_record["density"]
        rec["codex_vertices"] = codex_record["vertices"]
        rec["codex_edges"] = codex_record["edges"]
        rec["match_density"] = codex_record["density"] == str(lam)
        rec["match_vertices_edges"] = (codex_record["vertices"], codex_record["edges"]) == (n, E)
        rec["codex_word_avoids_independent_check"] = cav
        rec["codex_word_density"] = str(Fraction(cw.count("1"), len(cw)))
        rec["codex_word_primitive_period"] = primitive_period(cw)
        rec["same_word_up_to_rotation"] = canonical_rotation(cw) == canonical_rotation(word)
    rec["seconds"] = round(time.perf_counter() - t0, 2)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--codex", type=Path, help="certificates.json (read-only input)")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--cases", default="3:13,4:6,5:5")
    ap.add_argument("--periodic", type=int, default=0,
                    help="exhaustive periodic search up to this period for small graphs")
    args = ap.parse_args()
    codex = {}
    if args.codex:
        for r in json.loads(args.codex.read_text(encoding="utf-8")):
            codex[(r["k"], r["cutoff"])] = r
    rows = []
    for part in args.cases.split(","):
        k, top = map(int, part.split(":"))
        for D in range(1, top + 1):
            per = args.periodic if (k - 1) * D <= 16 else 0
            rec = run_case(k, D, codex.get((k, D)), per)
            rows.append(rec)
            print(json.dumps({key: rec[key] for key in rec
                              if key not in ("periodic_search_ones_by_period", "howard_word_canonical")}),
                  flush=True)
    args.out.write_text(json.dumps(rows, indent=1) + "\n", encoding="utf-8")


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    main()
