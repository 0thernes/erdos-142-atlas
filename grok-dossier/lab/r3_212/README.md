# r₃(212) ∈ {43, 44} — time-boxed SAT attempt (Grok lane, round 4)

`gen_cnf.py N T bfile out.cnf` encodes "a 3-AP-free S ⊆ [1, N] with |S| ≥ T" with exact order-encoded
prefix counters, the interval bounds |S ∩ [i+1, j]| ≤ r₃(j−i) for every proper sub-interval (values from
OEIS A003002, `../bA003002.txt`), and a reflection symmetry break.

Calibration with kissat (box, 30 Nov 2026 PT): N=100: T=27 SAT, T=28 UNSAT; N=150: T=35 SAT, T=36 UNSAT
(r₃(100)=27, r₃(150)=35). N=211, T=43 (known SAT) did not finish within the interactive window.

Observation (exact, from the b-file): min over 1 ≤ a ≤ 211 of r₃(a) + r₃(212−a) is 44, attained only at
a = 1 and a = 211, so the split bound cannot decide r₃(212). Status of r₃(212): **open** (unchanged).

## Direct model replay at 211 and 212

**R3_43_MODEL · gap · computer-assisted.** Mehmet Ergezer's [archived 43 occupied sites](../../../lab/witness211/README.md)
give a complete satisfying assignment to both target-43 formulas. The replay reflects the support when the
left half exceeds the symmetry bound, computes each prefix count directly from the sorted sites, and
evaluates the actual DIMACS file clause by clause. The table gives the number of false clauses for
this assignment after rebuilding all prefix counters at each threshold.

| Interval length | Target | Variables | Clauses | False clauses |
|---:|---:|---:|---:|---:|
| 211 | 43 | 8,381 | 549,147 | 0 |
| 212 | 43 | 8,425 | 552,951 | 0 |
| 212 | 44 | 8,594 | 575,257 | 1 |

The last row rejects this particular assignment. Satisfiability at target 44 is open. The
[receipt](model-replay.json) records SHA-256 digests for the input files, each LF-encoded
DIMACS file, and each total assignment serialized as one byte per variable in DIMACS order
(0 for false, 1 for true). The [Lean proof](../../../lab/witness211/Witness211.lean) checks
the original witness in the interval model. The DIMACS assignment replay runs in Python.

```sh
python -B grok-dossier/lab/r3_212/check_model.py
python -B -m unittest discover -s lab/tests -p test_r3_frontier_model.py
```

**Reflection at target zero · bug · verified.** The encoder previously dropped its reflection
constraint at target zero because the positive prefix counters were absent. Direct negative
unit clauses now enforce an empty left half at that threshold. The empty set remains a
satisfying assignment. The [regression tests](../../../lab/tests/test_r3_frontier_model.py)
enumerate all 27,794 total assignments across every threshold for lengths 1 through 4. They
also compare 254 exact-size supports at lengths 1 through 7 with an independent midpoint
test, and reject malformed DIMACS files and a flipped counter bit.
