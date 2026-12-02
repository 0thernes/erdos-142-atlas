# Four-term saturation on integer intervals

**Computer-assisted.** Let \(s_4(n)\) be the smallest size of an inclusion-maximal subset of \(\{1,\ldots,n\}\) avoiding every four-term arithmetic progression with positive integer difference. An \(m\)-site maximal witness gives an upper bound on \(s_4(n)\). Excluding every smaller maximal set gives the matching lower bound. In contrast, the interval extremum \(r_4(n)\) maximizes size over all admissible sets.

| \(n\) | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(s_4(n)\) | 13 | 14 | 14 | 15 | 15 | 16 | 16 | 16 | 16 | 16 |

These ten rows continue [Neon's Rust census through 44](../../neon4-dossier/lab/results/saturation_s4_1_44.jsonl). At an uncovered site its branch-and-bound solver branches on selecting that site or completing a blocking triple. Every maximal extension must satisfy one of those choices. The [ten witnesses](intervals.json) passed independent checks for avoidance and for a progression upon adding each omitted site. A separate SAT encoding excluded size at most 12 on 45 sites and at most 13 on 46 and 47 sites with CaDiCaL 1.9.5. The same two-million-conflict budget expired at length 48, cap 14. The [solver receipt](independent-decisions.json) distinguishes the three decisions from the inconclusive run. None of these four runs produced an archived proof trace. Historical priority for the numerical results is unverified.

## Multiplicity and reflection

| \(n\) | \(s_4(n)\) | Labelled minimizers | Fixed by reflection | Reflection orbits |
|---:|---:|---:|---:|---:|
| 25 | 9 | 1 | 1 | 1 |
| 26 | 10 | 29 | 3 | 16 |
| 27 | 10 | 2 | 0 | 1 |
| 28 | 11 | 218 | 0 | 109 |
| 29 | 11 | 92 | 6 | 49 |
| 30 | 11 | 42 | 0 | 21 |
| 31 | 11 | 16 | 2 | 9 |
| 32 | 11 | 6 | 0 | 3 |
| 33 | 11 | 1 | 1 | 1 |
| 34 | 12 | 155 | 1 | 78 |
| 35 | 12 | 66 | 2 | 34 |

A labelled support retains its positions in the interval. Reflection sends \(x\) to \(n+1-x\). Each orbit consists of one fixed support or two distinct supports. Projected SAT enumeration gave all eleven rows. Astra's block-bitset search agreed on minima, labelled counts and least binary masks at lengths 25–30. An independent enumeration of symmetric supports checked all eleven fixed counts. [Full rows and witnesses](counts.json) · [Earlier scalar and bitset checks](../../seats/astra-saturation4.md)

The unique witnesses at lengths 25 and 33 are respectively \(\{7,8,9,12,13,14,17,18,19\}\) and \(\{6,10,12,14,15,17,19,20,22,24,28\}\). Uniqueness holds before quotienting by reflection. At 27 the two minimizers form a reflected pair.

## What the five proofs certify

For each four-term progression \(E\), include \(\bigvee_{x\in E}\neg X_x\). For each triple \(T=E\setminus\{x\}\), introduce one variable \(z_T\) and clauses \(z_T\Rightarrow X_y\) for each \(y\in T\). Reuse variables for repeated triples. For each \(x\), require \(X_x\) or some \(z_{E\setminus\{x\}}\) for a progression through \(x\). A sequential counter bounds \(\sum X_x\) **from above**. A model projects to a free set for which each omitted site is blocked. Conversely, any such set extends to a model by marking every fully occupied triple. The enumerator blocks each physical support across all assignments of auxiliary variables. Exhaustive projection tests cover every site assignment and every cap at lengths 0–8. [Lean proof of the maximality criterion](../../lean/SaturationCensusCriterion.lean) · [Projection tests](../tests/test_saturation4_projection.py)

Three refutations exclude sizes at most 8, 9 and 9 at lengths 25, 26 and 27. The other two formulas allow size at most 9 at length 25 and at most 11 at length 33, with **only the displayed witness excluded** in each. Unsatisfiability establishes both uniqueness and the absence of smaller maximal sets. For each case drat-trim accepted the DRUP proof and CakeML's HOL4-verified checker accepted the translated LRAT proof. The [receipts](receipts.json) give byte lengths and SHA-256 digests for all three files of each case. The Python CNF generator supplies the executable link to the mathematical model.

## Extension theorem

**Proof-checked.** Given a maximal free set on \([0,N)\), keep it if it already blocks the next site; otherwise adjoin that site. Every previously blocked site stays blocked. Iteration yields a maximal superset on \([0,N+m)\) with at most \(m\) extra points. Taking a minimizing witness gives \(s_k(N+m)\le s_k(N)+m\) whenever the minimum exists. The formal declarations `maximal_one_site_extension` and `maximal_finite_extension` belong to namespace `Erdos142Patched.Saturation`. Lean 4.35.0 reports only `propext`, `Classical.choice` and `Quot.sound` for each. [Lean source](../../lean/SaturationEndpoints.lean)

The growth rate of \(s_4(n)\) and the asymptotic formula in Erdős #142 remain open. The three-term saturation literature also distinguishes inclusion-maximality from maximum cardinality. [Csajbók and Nagy](https://arxiv.org/abs/2401.06283)

## Replay

Use Python 3.12 and python-sat 1.9.dev25. Run from the repository root. The Rust output also reports wall time, which varies by machine.

~~~sh
rustc -O neon4-dossier/rust/wave3_sat4_games.rs -o wave3
./wave3 sat4 45 54
python lab/saturation4_certificates/check_data.py --recount
python lab/saturation4_certificates/verify.py decide 47 13 --conflicts 2000000
python lab/saturation4_certificates/replay.py --drat-trim /path/to/drat-trim --cake-lpr /path/to/cake_lpr
python -m unittest discover -s lab/tests -p test_saturation4_projection.py
(cd lean && lake build SaturationEndpoints && lake env leanchecker SaturationEndpoints)
~~~

With no arguments the replay checks CNF and trace digests. Full replay requires both checkers and their affirmative verdicts. The executables used here have SHA-256 `d1305faad4d8944e28125d543e6a5319b55637e245fef0d1ee229aaa8f6b355a` (drat-trim) and `29e02af756c1f0fc4ccac78e9a908e0d8ef01201786f257f1b27b26603390798` (cake_lpr). To generate a fresh lower-bound trace, run `python lab/saturation4_certificates/verify.py prove 26 9 --out work`. For a uniqueness case pass its cap and the exact site list with `--except-witness`.
