# Attack 25 · Slow variation and exceptional cutoffs

[Working paper](cutoffs.pdf) · [LaTeX](cutoffs.tex) · [Exact ratios and enclosures](ratios.tsv) · [Lean and computation log](checks.txt)

**Status on 11 December 2026.** D2, P3 and the asymptotic formula in [Erdős #142](https://www.erdosproblems.com/142) remain open. The paper is unrefereed and priority is unverified.

For fixed `k ≥ 3`, let `βₖ(D)` be the limiting maximum density when differences from 1 through D are forbidden in k-term arithmetic progressions. Let `δ(n) = rₖ(n)/n` denote the unrestricted interval density. The two questions ask whether `βₖ(⌊cD⌋)/βₖ(D) → 1` for each fixed positive c (D2) and whether `δ((k−1)D+1)/βₖ(D) → 1` at every sufficiently large scale in the limit (P3).

## Results and scope

| Finding | Status | Evidence |
|---|---|---|
| The infimum of the doubling ratios for triples is exactly **2/3** over all positive integer cutoffs. The bound still holds at `3D+2`. | derived | Theorem 1 and [CyclicLift.lean](CyclicLift.lean) |
| A persistent doubling loss would force the upper natural densities of bad starts to approach at least **1/2** as the loss threshold goes to zero. | derived | Theorem 2 and [Burst.lean](Burst.lean) |
| One weighted sum controls all shell error sizes. Each block of H consecutive dyadic shells has at most `Oₖ,η(H^α)` shells with error at least a fixed η > 0, where `α = 1/⌈log₂ k⌉`. | paper-only | Theorem 3 and [Packing.lean](Packing.lean) |
| The scalar inequalities allow persistent losses and a logarithmic cost for small errors. The examples have real interval sizes and supply no progression-free counterexample. | paper-only | Section 5 and [SparseDips.lean](SparseDips.lean) |

The construction for triples replaces each occupied site by the block `110` and each empty site by `000`. A triple with step indivisible by three would visit the missing residue. Dividing any other step by three recovers a forbidden triple in the original word. At D = 2 the original density is 2/3. Both cutoffs 4 and 8 have density 4/9. At 9 the density is 2/5, so the ratio falls to 3/5. This proves sharpness at a finite cutoff. A persistent dip would need a fixed loss at infinitely many growing cutoffs.

For the weighted estimate, take the largest log comparison error M in each dyadic shell. Sum `M/log(2/M)` with value zero at zero. The order bound is `Oₖ(H^α)` uniformly in the starting shell. It yields all moments of order greater than one at that rate. The unweighted first moment can still cost an extra logarithm in the scalar model.

## Reproduce locally

Run these commands in this folder using Python 3.9 or later and the pinned Lean toolchain. Tectonic is needed only to typeset the paper.

```text
python -B ratios.py --check
lean -DwarningAsError=true CyclicLift.lean
lean -DwarningAsError=true Burst.lean
lean -DwarningAsError=true Packing.lean
lean -DwarningAsError=true SparseDips.lean
tectonic cutoffs.tex
```

The proof-checked statements are finite. They cover admissibility, periodicity and weight of the cyclic product, its three-residue instance, a run of bad starts under a finite dip hypothesis, the integer interval packing lemma with constant two and a square-root staircase on logarithmic indices. The real-variable and limiting steps are in the paper. The modules use Lean's bundled library and are separate from either repository's main Lean targets.

`ratios.py` recomputes cutoffs 1–11 using a normalized path-weight recurrence. It exhausts 14,176 pairs of admissible nonempty words in the stated ranges, with negative controls for a half-turn and for the next step after the guaranteed lift. It calculates 42 exact ratios and three enclosures with rational arithmetic. For higher cutoffs it uses earlier certificates as inputs. The v0.24.3 interactive lab already displayed the 42 exact rows. In particular the older enclosure at D = 26 resolves to **189/260**, and D = 43–45 have bounds **[17/21, 5/6]** in this snapshot. See the [script](ratios.py) for input sources.

## Prior work and next test

The [Atlas comparison](https://github.com/0thernes/erdos-142-atlas/blob/354577d/SCALE_COMPARISON.md) gives the uniform unweighted estimate. The [Astra doubling note](https://github.com/0thernes/erdos-142-atlas/blob/354577d/seats/astra-cutoff-doubling.md) already reduces D2 to doubling, bounds the frequency along dyadic chains and illustrates sparse jumps. The analysis here draws on those arguments, the [Raff–Zeilberger model](https://arxiv.org/abs/0907.2831), the [O’Bryant construction bound](https://arxiv.org/abs/0811.3057) and the collective [cutoff register](https://github.com/0thernes/erdos-142-atlas/blob/354577d/BOUND_ZOO.csv).

The unresolved test is to rule out nearly complete intervals of bad doubling starts near `[x/2,x]` for a fixed positive loss that may depend on the required interval coverage. A small logarithmic density alone permits these intervals at widely separated scales.
