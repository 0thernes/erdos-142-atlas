"""Independent check of the Codex constraint_cores.json classification:
for every subset S of {1,...,8}, the exact maximum density of a 0/1 word with no
3-AP of ones whose step lies in S.  Uses Howard policy iteration from
independent_density.py on a window graph built here for arbitrary step sets
(window = oldest-first bits, width 2*max(S)), plus the edge-by-edge check of the
resulting 'future' potential.  Claim under test: exactly 54 of the 256 families
force density 4/9 and 202 allow more.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from independent_density import certify, howard  # noqa: E402


def build_steps(steps, k=3):
    D = max(steps)
    W = (k - 1) * D
    top = W - 1
    # enumerate reachable windows from the zero window (BFS), oldest-first encoding
    index = {0: 0}
    verts = [0]
    succ0, succ1 = [], []
    i = 0
    while i < len(verts):
        s = verts[i]
        t0 = s >> 1
        if t0 not in index:
            index[t0] = len(verts)
            verts.append(t0)
        ok = not any(all((s >> (W - j * d)) & 1 for j in range(1, k)) for d in steps)
        if ok:
            t1 = (s >> 1) | (1 << top)
            if t1 not in index:
                index[t1] = len(verts)
                verts.append(t1)
        succ0.append(index[t0])
        succ1.append(index[t1] if ok else -1)
        i += 1
    return succ0, succ1


def main():
    out = Path(sys.argv[1])
    rows = []
    target = Fraction(4, 9)
    for mask in range(256):
        steps = tuple(d for d in range(1, 9) if mask >> (d - 1) & 1)
        if not steps:
            rows.append({"steps": [], "density": "1"})
            continue
        succ0, succ1 = build_steps(steps)
        pol, nxt, P, Q, X, it = howard(succ0, succ1)
        # the BFS graph from the zero window is strongly connected (append zeros to return)
        lam = max(Fraction(P[v], Q[v]) for v in range(len(succ0)))
        ok, _ = certify(succ0, succ1, lam.numerator, lam.denominator, X)
        if not ok:
            raise SystemExit(f"certificate failure for {steps}")
        rows.append({"steps": list(steps), "density": str(lam)})
    n_target = sum(1 for r in rows if Fraction(r["density"]) == target)
    n_above = sum(1 for r in rows if Fraction(r["density"]) > target)
    n_below = sum(1 for r in rows if Fraction(r["density"]) < target)
    summary = {"families": len(rows), "density_equal_4/9": n_target,
               "density_above_4/9": n_above, "density_below_4/9": n_below}
    print(json.dumps(summary))
    out.write_text(json.dumps({"summary": summary, "rows": rows}, indent=1) + "\n", encoding="utf-8")


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    main()
