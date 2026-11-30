"""Independent re-computation of the Codex 'half extension' experiment.

For k-AP-free sets (k-term APs with positive step) in [0, 2m):
  r(n)               : max size of a k-AP-free subset of an interval of length n
  optimal halves     : all k-AP-free subsets of [0, m) of size r(m)
  c(L)               : max |R|, R in [m, 2m), with L u R k-AP-free (L fixed)
  histogram          : multiset of r(m) + c(L) over optimal halves L
Extensions not in the Codex file:
  * all globally optimal sets of [0, 2m): distribution of their left-half sizes
  * price of commitment r(2m) - max_L (r(m) + c(L))
  * reflection symmetry check of the optimal family
Algorithmically different from half_extension.py: positions are decided from
RIGHT TO LEFT with binary branching, and a progression is tested at the moment
its SMALLEST undecided term is set (Codex: next selected site, increasing order,
test by LARGEST term).  The AP checker used for witnesses is a third, direct
set-based routine.  Exact integers only.  Python >= 3.8 (no int.bit_count).
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from pathlib import Path


def popcount(x):
    return bin(x).count("1")


def has_ap(points, k):
    """Direct check on a set of integers: any k-AP with positive step?"""
    s = set(points)
    pts = sorted(s)
    for i, a in enumerate(pts):
        for b in pts[i + 1:]:
            d = b - a
            if all(a + j * d in s for j in range(2, k)):
                return True
    return False


def smallest_term_masks(k, n):
    """For each x in [0,n): list of masks of the k-1 LARGER terms of APs whose
    smallest term is x (all inside [0,n))."""
    out = []
    for x in range(n):
        lst = []
        for d in range(1, (n - 1 - x) // (k - 1) + 1):
            lst.append(sum(1 << (x + j * d) for j in range(1, k)))
        out.append(lst)
    return out


class Solver:
    def __init__(self, k, nmax):
        self.k = k
        self.nmax = nmax
        self.r = {0: 0}
        for n in range(1, nmax + 1):
            self.r[n] = self._r_interval(n)

    # ---- r(n): decide positions n-1 .. 0, test APs by smallest term
    def _r_interval(self, n):
        k = self.k
        masks = smallest_term_masks(k, n)
        r = self.r
        best = [0]

        def rec(pos, mask, size):
            # positions pos..0 undecided -> at most r(pos+1) more (translation)
            if pos < 0:
                if size > best[0]:
                    best[0] = size
                return
            cap = r.get(pos + 1, pos + 1)
            if size + cap <= best[0]:
                return
            if all(mask & mm != mm for mm in masks[pos]):
                rec(pos - 1, mask | (1 << pos), size + 1)
            rec(pos - 1, mask, size)

        rec(n - 1, 0, 0)
        return best[0]

    def all_optimal(self, n):
        """All k-AP-free subsets of [0,n) of size r(n) (as bit masks)."""
        k = self.k
        masks = smallest_term_masks(k, n)
        r = self.r
        target = r[n]
        out = []

        def rec(pos, mask, size):
            if pos < 0:
                if size == target:
                    out.append(mask)
                return
            if size + r[pos + 1] < target:
                return
            if all(mask & mm != mm for mm in masks[pos]):
                rec(pos - 1, mask | (1 << pos), size + 1)
            rec(pos - 1, mask, size)

        rec(n - 1, 0, 0)
        return out

    def best_completion(self, left, m):
        """max |R|, R subset of [m,2m), left|R k-AP-free.  Decide right positions
        from 2m-1 down to m; when x is set, test every AP in [0,2m) whose smallest
        RIGHT-half term is x (its smaller terms lie in [0,m), all fixed)."""
        k, n = self.k, 2 * m
        r = self.r
        cache = self.__dict__.setdefault("_checks", {})
        if m not in cache:
            # APs through x whose terms >= m are all >= x : enumerate by (x, d, j0)
            built = []
            for x in range(n):
                lst = []
                if x >= m:
                    for d in range(1, n):
                        for j0 in range(k):  # x is the (j0)-th term (0-based)
                            a = x - j0 * d
                            last = a + (k - 1) * d
                            if a < 0 or last >= n:
                                continue
                            terms = [a + j * d for j in range(k)]
                            # all terms before x must be in the left half
                            if any(m <= t < x for t in terms):
                                continue
                            lst.append(sum(1 << t for t in terms if t != x))
                built.append(lst)
            cache[m] = built
        checks = cache[m]
        best = [-1, 0]

        def rec(pos, mask, size):
            if pos < m:
                if size > best[0]:
                    best[0], best[1] = size, mask
                return
            if size + r[pos - m + 1] <= best[0]:
                return
            if all(mask & mm != mm for mm in checks[pos]):
                rec(pos - 1, mask | (1 << pos), size + 1)
            rec(pos - 1, mask, size)

        rec(n - 1, left, 0)
        return best[0], best[1]


def sites(mask):
    return [i + 1 for i in range(mask.bit_length()) if (mask >> i) & 1]


def analyse(solver, m):
    k = solver.k
    rm, r2m = solver.r[m], solver.r[2 * m]
    halves = solver.all_optimal(m)
    hist = Counter()
    for L in halves:
        c, full = solver.best_completion(L, m)
        assert not has_ap(sites(full), k) and popcount(full) == rm + c
        hist[rm + c] += 1
    glob = solver.all_optimal(2 * m)
    lower = (1 << m) - 1
    left_sizes = Counter(popcount(A & lower) for A in glob)
    refl = {sum(1 << (2 * m - 1 - i) for i in range(2 * m) if (A >> i) & 1) for A in glob}
    return {
        "k": k, "m": m, "r_m": rm, "r_2m": r2m,
        "doubling_defect_2r_m_minus_r_2m": 2 * rm - r2m,
        "optimal_left_count": len(halves),
        "completion_histogram": dict(sorted((str(a), b) for a, b in hist.items())),
        "best_completion_total": max(hist),
        "price_of_commitment": r2m - max(hist),
        "worst_commitment_loss": r2m - min(hist),
        "global_optimum_count": len(glob),
        "global_optimum_left_size_distribution": dict(sorted((str(a), b) for a, b in left_sizes.items())),
        "global_optima_closed_under_reflection": refl == set(glob),
        "some_global_optimum_has_optimal_left_half": left_sizes.get(rm, 0) > 0,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--codex", type=Path, help="half_extension.json (read-only input)")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--cases", default="3:20,4:16,5:14")
    args = ap.parse_args()
    codex = {}
    if args.codex:
        for row in json.loads(args.codex.read_text(encoding="utf-8")):
            codex[(row["k"], row["m"])] = row
    rows = []
    for part in args.cases.split(","):
        k, top = map(int, part.split(":"))
        t0 = time.perf_counter()
        solver = Solver(k, 2 * top)
        for m in range(1, top + 1):
            rec = analyse(solver, m)
            c = codex.get((k, m))
            if c is not None:
                rec["codex_match"] = {
                    "half_optimum": c["half_optimum"] == rec["r_m"],
                    "full_optimum": c["full_optimum"] == rec["r_2m"],
                    "optimal_left_count": c["optimal_left_count"] == rec["optimal_left_count"],
                    "completion_histogram": c["completion_histogram"] == rec["completion_histogram"],
                }
                w = c["full_witness"]
                rec["codex_full_witness_ok"] = (len(w) == rec["r_2m"] and not has_ap(w, k)
                                                and all(1 <= x <= 2 * m for x in w))
                okw = True
                for total, pair in c["witness_per_total"].items():
                    full, left = pair["full"], pair["left"]
                    okw &= (len(full) == int(total) and not has_ap(full, k)
                            and [x for x in full if x <= m] == left and len(left) == rec["r_m"])
                rec["codex_witness_per_total_ok"] = okw
                if "template_test" in c:
                    tw = c["template_test"]["witness"]
                    rec["codex_template_witness_ap_free"] = not has_ap(tw, k)
                    rec["codex_template_value"] = c["template_test"]["best_from_two_templates_after_any_deletions"]
            rows.append(rec)
            print(json.dumps(rec), flush=True)
        print(f"# k={k} done in {time.perf_counter() - t0:.1f}s; r values:",
              [solver.r[n] for n in range(1, 2 * top + 1)], flush=True)
    args.out.write_text(json.dumps(rows, indent=1) + "\n", encoding="utf-8")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
