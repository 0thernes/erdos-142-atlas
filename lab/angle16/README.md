# Angle 16 · Level three versus level two

[Research note (PDF)](angle16.pdf) · [TeX](angle16.tex) · [Lean statements](Angle16Interval.lean) · [Clean replay output](replay.txt)

**Eight is the shortest interval with a strict separation.** The table uses the Boolean progression ideal. At level r, squares of polynomials of degree at most r have nonnegative expectation. Products use the union of supports, and every moment containing a three-term progression vanishes. The positive variant also bounds moments between zero and the normalization. The base model imposes no symmetry and no additional localizing inequalities.

| Domain | Upper bound at level 3 | Feasible value at level 2 | Evidence |
|---|---:|---:|---|
| Ordinary interval of length 8 | 4, attained even with positive moments | 200152/50000 = 4.00304 with positive moments | proof-checked in Lean 4.35.0 |
| Cyclic group of order 23 | 6.025724 with positive moments | 6.9208495 with positive moments | computer-assisted |
| Cyclic group of order 29 | 8.010331 with positive moments | 8.4286180 with positive moments | computer-assisted |

**Kernel update, 26 December 2026.** The [new proofs](../angle16_kernel/README.md) certify strict cyclic gaps at both orders. They use the same level-two witnesses and upper bounds below 6.901 and 8.391. The cyclic rows above retain the sharper executable bounds. See the [paper](../angle16_kernel/CyclicGaps.pdf) for the correction about integer floors and the complete input tables.

## Interval proof

The gap of at least 19/6250 persists even when level three allows signed moments and level two requires positive moments. The integer model clears denominators. The paper proves the real statement directly. For the shorter lengths 0 through 7 the four optima agree at 0, 1, 2, 2, 3, 4, 4, 4 respectively.

* [IntervalEightUpper.lean](IntervalEightUpper.lean) checks the polynomial identities on free assignments. Triangular elimination extends them to arbitrary moments with the forbidden zeros. It also proves the upper bounds through length seven. Restricting the free set {0,1,3,4} to a prefix gives the matching lower bounds.
* [IntervalEightLower.lean](IntervalEightLower.lean) gives the rational 37 by 37 moment matrix and an integer Gram factor. [Angle16Primal.lean](Angle16Primal.lean) handles all degree-two polynomials, including repeated monomials.
* [Angle16Interval.lean](Angle16Interval.lean) proves `Angle16.strict_interval_eight` and `Angle16.minimal_interval`. Both use only `propext`, `Classical.choice`, and `Quot.sound`. An independent [integer check](verify_interval.py) recomputes the minimum scaled residual margin of 27,788,768,512 and rejects two corruptions.

## Cyclic evidence and remaining work

[CYCLIC.md](CYCLIC.md) gives the full-matrix primal verification and the sharper dual inequalities. [ANCHORS.md](ANCHORS.md) proves a second pair of upper bounds using two squares per prime, each supported on monomials containing the origin. The reduced products have degree at most five.

The [Lean implication](Angle16Cyclic.lean) uses the same [Atlas theory](../../lean/Lasserre3Theory.lean) as the order-13 proof. The [driver](RunCyclic.lean) evaluates `accepts` on the large inputs produced from the two compressed primals and the [existing cyclic data](../lasserre3_agl/l3_exact_certs.json). A Python implementation recomputes the inequalities independently. The original `accepts` evaluations for the sharper bounds still lack closed kernel proofs. The [new unconditional theorems](../angle16_kernel/README.md) use a different upper certificate to prove the requested strict inequalities. No exact cyclic optimum or three-way integrality gap is claimed here.

## Reproduction

For the closed cyclic theorems use `python -I -B -X utf8 lab/angle16_kernel/replay.py` with Python 3.10 or newer. The following commands reproduce the earlier study.

Run from the Atlas root with Python 3.9 or newer and Lean 4.35.0. The first command builds from source in a temporary directory, runs the interval proofs, verifies the cyclic inputs in Python and runs both Lean evaluations. The second is the independent interval check.

```sh
python -B lab/angle16/replay.py
python -B lab/angle16/verify_interval.py
```

Use `python -B lab/angle16/replay.py --interval-only` for just the kernel interval replay. Python-only cyclic replays use `verify.py` and `verify_anchors.py --self-test` in this directory. Search with NumPy is optional. All certificate checks use integers.

## Provenance

Alexander Stephen Donahue and the collaborative Erdős #142 project, with OpenAI Codex assistance, 11 December 2026. The existing Atlas contributors supplied the cyclic dual data, order-13 proof and the base Lean checker. This contribution adds the shortest-interval proof, rational cyclic level-two witnesses, the anchored alternatives, and the combined replay. It corrects a rounding and evidence issue in the earlier order-23 summary. Priority is unverified. These finite results leave the asymptotic question in [Erdős #142](https://www.erdosproblems.com/142) open.
