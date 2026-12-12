# SPDX-License-Identifier: Apache-2.0
"""Exhaustive checks on actual progression-free subsets. Python 3.10+, stdlib.

Run python -B check.py > check.json. All comparisons use exact rationals, with
bit i denoting site i in [0,n). No numerical optimizer or precomputed table.
"""
import json
import sys
from collections import Counter
from fractions import Fraction


def require(condition, *witness):
    if not condition:
        raise ValueError(witness)


def enumerate_free(k, n, totals):
    edges = [sum(1 << (a + i*d) for i in range(k))
             for d in range(1, n) for a in range(n - (k-1)*d)]
    totals["masks"] += 1 << n
    totals["progressions"] += len(edges)
    best, winners = -1, []
    for mask in range(1 << n):
        if any(mask & edge == edge for edge in edges):
            continue
        totals["free_masks"] += 1
        size = mask.bit_count()
        if size > best:
            best, winners = size, [mask]
        elif size == best:
            winners.append(mask)
    require(winners and 0 <= best <= n, k, n)
    totals["extremizers"] += len(winners)
    return best, winners


def partitions(n):
    """Every residue partition and every two-interval cut, deduplicated."""
    seen = set()
    for step in range(1, n+1):
        cells = tuple(sum(1 << i for i in range(a, n, step))
                      for a in range(step))
        seen.add(cells)
        yield cells
    for cut in range(1, n):
        cells = ((1 << cut)-1, (1 << n)-(1 << cut))
        if cells not in seen:
            yield cells


def pearson(n, r, mask, cells):
    """Compute sum(v_i^2/u_i)-1 using the actual nonempty cells."""
    return sum(Fraction(n*(mask & c).bit_count()**2, r*r*c.bit_count())
               for c in cells) - 1


def variation(k, n, r, winners, primes, totals):
    totals["extremizers_for_partitions"] += len(winners)
    for cells in partitions(n):
        require(sum(cells) == (1 << n)-1 and
                sum(c.bit_count() for c in cells) == n and
                all(u & v == 0 for j, u in enumerate(cells) for v in cells[:j]),
                "partition", n, cells)
        for mask in winners:
            totals["partition_instances"] += 1
            deviations = [n*(mask & c).bit_count() - r*c.bit_count() for c in cells]
            require(sum(deviations) == 0, "mass", k, n, cells, mask)
            # Total variation = sum absolute deviations divided by 2*n*r.
            l1 = sum(map(abs, deviations))
            chi = pearson(n, r, mask, cells)
            require(chi == sum(Fraction(d*d, n*r*r*c.bit_count())
                               for d, c in zip(deviations, cells)), "Pearson identity", n, mask, cells)
            for p in primes:
                if p >= 3:
                    bound = Fraction(1, p-1) + Fraction(6*len(cells), (p-1)**2)
                    require(chi <= bound, "Pearson bound", k, n, mask, cells, p)
                    totals["pearson"] += 1
                for q in range(4):
                    b = (p-1)**(q+1)
                    rhs = p**q * (p-1) - b + len(cells)
                    require(l1*b <= 2*n*r*rhs, "variation", k, n, mask, cells, p, q)
                    totals["total_variation"] += 1


def check_cell(p, n, x, mass, hits):
    # (p-1)^2 v^2/u <= p(p-1) v + 6, with u=x/n and v=hits/mass.
    require((p-1)**2*n*hits**2 <= p*(p-1)*hits*x*mass + 6*x*mass**2,
            "cell moment", p, n, x, mass, hits)


def main():
    totals, rows, exact, rejected = Counter(), [], [], []
    pearson_endpoints = []
    for k in range(3, 13):
        primes = [p for p in range(2, k+1) if all(p % d for d in range(2, p))]
        table = [enumerate_free(k, n, totals) for n in range(17)]
        r = [best for best, _ in table]
        rows.append({"k": k, "r": r, "multiplicities": [len(w) for _, w in table]})
        for n in range(1, 13):
            variation(k, n, r[n], table[n][1], primes, totals)
        prefix = (1 << (k-1))-1
        require(prefix in table[k][1], "prefix is extremal", k)
        chi = pearson(k, r[k], prefix, (prefix, 1 << (k-1)))
        require(chi == Fraction(1, k-1), "Pearson witness", k)
        require(chi > Fraction(1, k), "Pearson negative control", k)
        pearson_endpoints.append({"k": k, "chi_squared": str(chi), "rejects": f"1/{k}"})
        for p in primes:
            for x in range(17):
                for q in range(4):
                    y = p**q*x
                    if y <= 16:
                        require((p-1)**q*r[x] <= r[y], "lift_pow", k, p, q, x)
                        totals["lift_pow"] += 1
                for n in range(1, 17):
                    if p >= 3 and x > 0:
                        check_cell(p, n, x, r[n], r[x])
                        totals["cell_moment"] += 1
                        if p*p*x < n:
                            lifted = (p-1)*r[x]
                            require(lifted <= r[p*x], "tiny lift", k, n, p, x)
                            check_cell(p, n, p*x, r[n], lifted)
                            totals["tiny_cell_lifts"] += 1
                    diff = n*r[x] - x*r[n]
                    require((p-1)*diff <= n*r[n], "discrepancy", k, p, n, x)
                    totals["discrepancy"] += 1
                    if k == p == n and x == p-1:
                        require(r[x] == r[n] == p-1 and p*diff == n*r[n],
                                "endpoint", p, r[x], r[n])
                        exact.append({"p": p, "r(p-1)": r[x], "r(p)": r[n],
                                      "discrepancy": f"1/{p}"})
                        # Incorrect replacement of 1/(p-1) by 1/(p+1).
                        require((p+1)*diff > n*r[n], "negative control", p)
                        rejected.append({"k": k, "p": p, "n": n, "x": x,
                                         "lhs": (p+1)*diff, "rhs": n*r[n]})
                    for q in range(4):
                        left = (p-1)**(q+1)*n*r[x]
                        require(left <= (p**q*(p-1)*x+n)*r[n],
                                "comparison", k, p, q, n, x)
                        totals["comparison"] += 1
                        # Here n is m in the relative inequality, x is n.
                        if n <= p**q*x:
                            require(left <= p**(q+1)*x*r[n],
                                    "relative", k, p, q, n, x)
                            totals["relative"] += 1
    require([e["p"] for e in exact] == [3, 5, 7, 11] and len(rejected) == 4,
            "coverage")
    require(totals["pearson"] == totals["total_variation"]//4 - totals["partition_instances"]
            and totals["tiny_cell_lifts"] == 70, "Pearson coverage")
    result = {
        "scope": {"k": [3, 12], "n": [0, 16], "x": [0, 16], "q": [0, 3],
                  "p": "all primes through k", "partition_lengths": [1, 12],
                  "pearson": "each partition instance and prime 3 <= p <= k, independent of q",
                  "partitions": "all residue classes for each modulus 1..n and all two-interval cuts",
                  "table_order": "positions n=0 through 16 inclusive",
                  "ratios": "positive denominator length only"},
        "counts": dict(totals), "tables": rows, "endpoints": exact,
        "pearson_endpoints": pearson_endpoints,
        "false_bound_rejections": rejected,
        "false_bound": "(p+1)*(n*r_k(x)-x*r_k(n)) <= n*r_k(n)",
    }
    sys.stdout.buffer.write((json.dumps(result, indent=2, sort_keys=True)+"\n").encode())


if __name__ == "__main__":
    main()
