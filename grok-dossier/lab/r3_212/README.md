# r₃(212) ∈ {43, 44} — time-boxed SAT attempt (Grok lane, round 4)

`gen_cnf.py N T bfile out.cnf` asks whether a 3-AP-free subset of $[1,N]$ has size at least $T$.
Write $P_i=|S\cap[1,i]|$. The auxiliary variables encode thresholds of $P_i$ up to $T$.
On a proper subinterval $[i+1,j]$, the emitted clauses impose
$\min(P_j,T)\le P_i+r_3(j-i)$ using [OEIS A003002](https://oeis.org/A003002).
For a witness of exactly $T$ elements this reduces to the usual interval bound.
Any larger witness has a $T$-element subset. Reflection can place the smaller of its two
outer halves first, satisfying the symmetry constraint even when $N$ is odd.

**proof-checked.** For arbitrary primary bits and interval tables,
`SatPrefixCounter.exists_extension_iff` characterizes exactly when the logical clause
families admit auxiliary bits. The characterization covers the counters, triple
exclusions, proper-interval bounds, final threshold and reflection constraint, including
the primary unit clauses at $T=0$. Replay with `lake build SatPrefixCounter VerifyFiniteAxioms`
and `lake env leanchecker SatPrefixCounter` from `lean/`.
[Lean source](../../../lean/SatPrefixCounter.lean)

**verified.** A separate regression parses the actual generator's DIMACS and compares
4,092 primary assignments across 84 instances for $1\le N\le7$ and $0\le T\le N+1$.
It includes both exact tables computed by enumeration and deliberately restrictive tables.
Replay with `python -m unittest discover -s lab/tests -p test_r3_prefix_dimacs.py` from
the repository root. General correctness of Python serialization remains outside the Lean proof.
[Regression](../../../lab/tests/test_r3_prefix_dimacs.py)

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

## Cube-and-conquer attempt, 2 Dec 2026 · unchecked

A 2 h kissat run on a sound endpoint-unit strengthening and a 3 h 128-cube `march_cu` farm both left r₃(212) undecided: 0 of 128 cubes solved, no witness, no proof. The cube cover itself is LRAT-checked. Status stays **open**. [Receipts and replay commands](cnc-20261202/README.md).
