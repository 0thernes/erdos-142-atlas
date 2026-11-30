"""Classify ALL optimal periodic orbits for each (k, D), independently of
critical_orbit.py.

Uses the Howard 'future' potential X from independent_density.py (a different
potential from the Codex one).  Every cycle of mean p/q is tight for ANY valid
potential, so the optimal periodic words are exactly the closed walks of the
tight subgraph.  We compute the strongly connected components of the tight
subgraph (iterative Tarjan).  If every non-trivial SCC is a simple cycle, the
optimal periodic words are exactly the rotations/repetitions of those cycles
(finitely many orbits); otherwise some SCC branches and there are infinitely
many optimal periodic words.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from independent_density import build, canonical_rotation, howard  # noqa: E402


def tarjan_scc(n, adj):
    index = [0] * n
    low = [0] * n
    onstack = [False] * n
    seen = [False] * n
    stack, comps = [], []
    counter = 1
    for root in range(n):
        if seen[root]:
            continue
        work = [(root, 0)]
        seen[root] = True
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        onstack[root] = True
        while work:
            v, i = work[-1]
            if i < len(adj[v]):
                work[-1] = (v, i + 1)
                w = adj[v][i]
                if not seen[w]:
                    seen[w] = True
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    onstack[w] = True
                    work.append((w, 0))
                elif onstack[w]:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    u = work[-1][0]
                    low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        onstack[w] = False
                        comp.append(w)
                        if w == v:
                            break
                    comps.append(comp)
    return comps


def classify(k, D):
    verts, index, succ0, succ1 = build(k, D)
    n = len(verts)
    pol, nxt, P, Q, X, it = howard(succ0, succ1)
    lam = max(Fraction(P[v], Q[v]) for v in range(n))
    p, q = lam.numerator, lam.denominator
    adj = [[] for _ in range(n)]
    bit_of = {}
    for v in range(n):
        for b, u in ((0, succ0[v]), (1, succ1[v])):
            if u >= 0 and X[v] - X[u] == q * b - p:
                adj[v].append(u)
                bit_of[(v, u)] = b
    comps = tarjan_scc(n, adj)
    orbits, branching = [], 0
    for comp in comps:
        cs = set(comp)
        if len(comp) == 1 and comp[0] not in adj[comp[0]]:
            continue
        inside = {v: [u for u in adj[v] if u in cs] for v in comp}
        if all(len(inside[v]) == 1 for v in comp):
            # simple cycle: read the word
            start = comp[0]
            word, v = [], start
            while True:
                u = inside[v][0]
                word.append(str(bit_of[(v, u)]))
                v = u
                if v == start:
                    break
            orbits.append(canonical_rotation("".join(word)))
        else:
            branching += 1
    return {"k": k, "D": D, "density": str(lam), "tight_edges": sum(map(len, adj)),
            "nontrivial_tight_sccs": len(orbits) + branching,
            "branching_sccs": branching,
            "finitely_many_optimal_orbits": branching == 0,
            "orbit_lengths": sorted(len(w) for w in orbits),
            "orbits": sorted(orbits)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", default="3:13,4:6,5:5")
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    rows = []
    for part in args.cases.split(","):
        k, top = map(int, part.split(":"))
        for D in range(1, top + 1):
            rec = classify(k, D)
            rows.append(rec)
            short = dict(rec)
            if len(short["orbits"]) > 6 or any(len(w) > 40 for w in short["orbits"]):
                short["orbits"] = [w if len(w) <= 40 else w[:20] + "...(%d)" % len(w) for w in short["orbits"][:6]]
            print(json.dumps(short), flush=True)
    args.out.write_text(json.dumps(rows, indent=1) + "\n", encoding="utf-8")


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    main()
