# Line-free sets in affine three-space

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](AG3QFarkasRecords.pdf) · [LaTeX](AG3QFarkasRecords.tex) · [Lean theorem](Order19.lean) · [Axiom report](AXIOMS.txt) · [Checksums](SHA256SUMS)

**For every field of order 19, a subset of three-space containing no complete affine line has at most 6,125 points.** The complement meets every line. If it had at most 733 points, enlarging it to 733 points would give a blocker excluded by the certificate. Therefore the original set has size at most $19^3-734=6125$. The theorem gives an upper bound. Equality remains a separate question.

This is an AI-assisted, unrefereed finite-geometry study. The integer-interval asymptotic formula in Erdős problem #142 remains open. The comparisons below use a specified source and make no priority claim.

## What changed at order 19

The earlier [parity-affine proof](FiniteFieldBridge.lean) gives 6,126. The [integer certificate](dp_cert_q19_b733.json) for 6,125 previously had a separate computational check. [Order19.lean](Order19.lean) now proves `AG3Q.r_ag3_19_le_6125` for every field of order 19, and `AG3Q.concrete_fin19_le_6125` for the explicit field on `Fin 19`. Both start with the predicate `IsLineFree3` on a Boolean subset. The [field bridge](FiniteFieldBridge.lean) constructs the incidence data used in the blocker argument.

To check the expensive partition inequalities, [ResidueEnvelope.lean](ResidueEnvelope.lean) bounds the weight of each list by its length, its total excess over the minimum plane size 37 and a correction indexed by the remainder of that excess. Its theorem `AG3Q.Residue.check_sound` implies acceptance by the original dynamic-programming checker in [ParityFarkasCerts.lean](ParityFarkasCerts.lean). The 20 tables contain 214 offsets. The [Python verifier](verify_ag3q_records.py) also computes the full dynamic programs, checks the Lean literals against the JSON and obtains the strictly negative dual value $-23{,}686{,}266{,}408$.

## Finite bounds

Each row excludes a blocker of size $b$. The Lean upper bound is $q^3-b-1$. The last two numerical columns give the integer comparison and the difference between that comparison and the Lean bound.

| Field order | Excluded size | Lean bound | Comparison | Difference | Lean theorem in `AG3Q` |
|---:|---:|---:|---:|---:|---|
| 5 | 52 | 72 | 73 | 1 | [`r_ag3_5_le_72`](FiniteFieldBridge.lean) |
| 7 | 101 | 241 | 242 | 1 | [`r_ag3_7_le_241`](FiniteFieldBridge.lean) |
| 9 | 166 | 562 | — | — | [`r_ag3_9_le_562`](FiniteFieldBridge.lean) |
| 11 | 247 | 1083 | 1085 | 2 | [`r_ag3_11_le_1083`](FiniteFieldBridge.lean) |
| 13 | 344 | 1852 | 1855 | 3 | [`r_ag3_13_le_1852`](FiniteFieldBridge.lean) |
| 17 | 587 | 4325 | 4329 | 4 | [`r_ag3_17_le_4325`](FiniteFieldBridge.lean) |
| 19 | 732 | 6126 | 6130 | 4 | [`r_ag3_19_le_6126`](FiniteFieldBridge.lean) |
| 19 | 733 | 6125 | 6130 | 5 | [`r_ag3_19_le_6125`](Order19.lean) |
| 23 | 1070 | 11096 | 11100 | 4 | [`r_ag3_23_le_11096`](FiniteFieldBridge.lean) |
| 25 | 1263 | 14361 | — | — | [`r_ag3_25_le_14361`](FiniteFieldBridge.lean) |

For $q=5,7$ the strict inequalities in Theorems 1.5 and 1.6 of [Elsholtz et al.](https://arxiv.org/pdf/2310.03382v2#page=2) give 73 and 242. For the remaining primes the verifier takes the floor of the first inequality in Corollary 1.4 using an integer square root. At $q=19$ this gives 6,130. The simplified inequality gives 6,131. Dashes indicate orders outside the prime-field comparison. At $q=5$ the [separate computer-assisted result](../h5_five/README.md) gives 70. The theorem here gives 72.

## Large fields

For an arbitrary finite field of order $q$, [FiniteFieldBridge.lean](FiniteFieldBridge.lean) proves $|A|\le q^3-2q^2-\lfloor cq\rfloor-1$ under the following hypotheses.

| Coefficient $c$ | Minimum $q$ | Lean theorem |
|---:|---:|---|
| $7/12$ | 300 | `AG3Q.r_ag3_le_7_12` |
| $59/100$ | 600 | `AG3Q.r_ag3_le_059` |
| $119/200$ | 15,000 | `AG3Q.r_ag3_le_0595` |

The limiting coefficient $0.595901014827307\ldots$ is **paper-only**. It is the root of $x^4-8x^3+2x^2+35x-20=0$ in $(0,1)$. The verifier checks a rational bracket for the root. The limiting argument depends on the two cubic plane estimates in the paper.

## Reproduce the checks

Use Python 3.10 or later and Lean 4.35.0 with `leanchecker` available on the path. No Mathlib installation is needed. From this directory run

~~~sh
python -I -B -X utf8 replay.py
~~~

The script checks the file manifest and the exact arithmetic, compiles seven modules in a new temporary directory with warnings treated as errors, compares 55 named axiom reports with [AXIOMS.txt](AXIOMS.txt) and runs `leanchecker --fresh` on each module. The only permitted dependencies in those reports are `propext`, `Classical.choice` and `Quot.sound`. The manifest detects byte changes. Cite the repository commit to identify the source.

For the arithmetic checks alone, use `python -I -B -X utf8 replay.py --arithmetic-only`. The verifier rejects a missing or malformed certificate and runs seven negative controls. For the paper, run `tectonic --untrusted AG3QFarkasRecords.tex` in a separate copy. PDF metadata can vary across builds.

The underlying geometry is in [Affine3DGeom.lean](Affine3DGeom.lean) and [JamisonBrouwerSchrijver.lean](JamisonBrouwerSchrijver.lean). [AsymptoticBound.lean](AsymptoticBound.lean) supplies the rational threshold certificates. [VerifyAxioms.lean](VerifyAxioms.lean) lists the exact declarations audited.
