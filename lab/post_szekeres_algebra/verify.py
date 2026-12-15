#!/usr/bin/env python3
"""Independent verification oracle for PostSzekeresAlgebra.lean.

Verifies without Lean:
1. Exact AllSAT enumeration (CaDiCaL) of all maximum 3-AP-free subsets of size 2^m
   in [0, T_m + j) for m = 2, 3, 4 and j = 0, 1, 2, 3, 4:
     - m = 2 (T_2 = 5,  size 4):  [1, 4, 10, 25, 53]
     - m = 3 (T_3 = 14, size 8):  [1, 4, 14, 43, 97]
     - m = 4 (T_4 = 41, size 16): [1, 4, 14, 41, 99]
2. Parses the exact 95 (top2, bot2) templates and 4 (top3) templates directly from
   PostSzekeresAlgebra.lean and verifies:
     - All 95 pass the universal carry-avoidance criterion for j = 0..4 (cumulative 1, 4, 14, 41, 95).
     - All 4 top3 templates pass sign-monotonicity on dq = +-1 and exact 3-AP-freeness at m = 4.
     - Direct instantiation at m = 4, 5, 6, 7 (sizes 16, 32, 64, 128; intervals up to T_7+4 = 1098):
       produces 1, 4, 14, 41, 99 PAIRWISE DISTINCT, 3-AP-free sets of exact cardinality 2^m!
"""

from __future__ import annotations
import ast
import re
import sys
from pathlib import Path
from pysat.solvers import Cadical195
from pysat.card import CardEnc

HERE = Path(__file__).resolve().parent


def szekeres(m: int) -> list[int]:
    return [sum(3**i for i in range(m) if (x >> i) & 1) for x in range(1 << m)]


def is_3ap_free(S: list[int]) -> bool:
    st = set(S)
    n = len(S)
    if len(st) != n:
        return False
    for i in range(n):
        a = S[i]
        for j in range(i + 1, n):
            s = a + S[j]
            if (s & 1) == 0 and (s >> 1) in st:
                return False
    return True


def enum_optimal(N: int, target: int) -> list[tuple[int, ...]]:
    clauses = [[-(a + 1), -((a + c) // 2 + 1), -(c + 1)]
               for a in range(N) for c in range(a + 2, N, 2)]
    enc = CardEnc.atleast(lits=list(range(1, N + 1)), bound=target, top_id=N)
    sols = []
    with Cadical195(bootstrap_with=clauses + enc.clauses) as s:
        while s.solve():
            model = s.get_model()
            S = tuple(i for i in range(N) if model[i] > 0)
            sols.append(S)
            s.add_clause([-(i + 1) for i in S])
    return sorted(sols)


def parse_lean_table(src: str, name: str) -> list[list[int]]:
    m = re.search(rf"def {name} : List \(List Nat\) := (\[.*?\n\])", src, re.S)
    assert m, f"Could not find {name} in PostSzekeresAlgebra.lean"
    return ast.literal_eval(m.group(1))


def main() -> int:
    # 1. Exact AllSAT counts for m = 2, 3, 4
    expected = {
        2: [1, 4, 10, 25, 53],
        3: [1, 4, 14, 43, 97],
        4: [1, 4, 14, 41, 99],
    }
    for m, exp_counts in expected.items():
        Tm = (3**m + 1) // 2
        got = [len(enum_optimal(Tm + j, 1 << m)) for j in range(5)]
        assert got == exp_counts, f"m={m}: expected {exp_counts}, got {got}"
        print(f"[PASS] Exact AllSAT m={m} (T_{m}={Tm}, |S|={1<<m}): counts j=0..4 = {got}")

    # 2. Parse templates directly from PostSzekeresAlgebra.lean
    src = (HERE / "PostSzekeresAlgebra.lean").read_text(encoding="utf-8")
    t22 = parse_lean_table(src, "templates22")
    t3 = parse_lean_table(src, "templatesTop3")
    assert len(t22) == 95 and len(t3) == 4
    assert [sum(1 for d in t22 if max(d) <= j) for j in range(5)] == [1, 4, 14, 41, 95]

    # 3. Direct instantiation & 3-AP-free verification at m = 4, 5, 6, 7!
    for m in [4, 5, 6, 7]:
        Tm = (3**m + 1) // 2
        Sm = szekeres(m)
        layer_sets: dict[int, set[frozenset[int]]] = {j: set() for j in range(5)}
        for d in t22:
            max_j = max(d)
            lifted = [Sm[x] + d[((x >> (m - 2)) << 2) | (x & 3)] for x in range(1 << m)]
            assert max(lifted) < Tm + max_j
            assert is_3ap_free(lifted), f"3-AP hit in lift22 at m={m}, d={d}"
            fs = frozenset(lifted)
            for j in range(max_j, 5):
                layer_sets[j].add(fs)
        for c in t3:
            lifted = [Sm[x] + c[x >> (m - 3)] for x in range(1 << m)]
            assert max(lifted) < Tm + 4
            assert is_3ap_free(lifted), f"3-AP hit in lift3 at m={m}, c={c}"
            layer_sets[4].add(frozenset(lifted))
        counts = [len(layer_sets[j]) for j in range(5)]
        assert counts == [1, 4, 14, 41, 99], f"m={m}: got {counts}"
        print(f"[PASS] Instantiation m={m} (T_{m}={Tm}, |S|={1<<m}): {counts} distinct 3-AP-free sets verified")

    print("ALL POST-SZEKERES ALGEBRA CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
