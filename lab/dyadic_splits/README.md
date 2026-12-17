# Dyadic sampling and sharp bounds for interval splits in progression-free sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Proof replay](replay.txt) · [Intrinsic identifiers](IDENTIFIERS.md) · [Evidence audit for items 8–28](STATUS.md) · [Zenodo DOI `10.5281/zenodo.25120419`](https://doi.org/10.5281/zenodo.25120419) (Concept `10.5281/zenodo.25120418`)

**12 December 2026 · proof-checked · unrefereed.** Erdős problem 142 remains open. The asymptotic equivalent and the pointwise doubling limit remain unknown. AI assistance included exploration, proof engineering, checking and drafting. Priority is unverified.

## Versions and follow-up

The [December 12 release](https://github.com/0thernes/erdos-142-atlas/releases/tag/dyadic-splits-v1.0.0) preserves v1.0.0. The PDF matches the [v1.0.1 deposit](https://zenodo.org/records/25120419) published on December 15. The TeX has identical text with LF in Git and CRLF in the deposit. The title page predates DOI registration. The identifiers in this directory refer to Git blob bytes, so a Windows checkout that converts LF to CRLF can give different file hashes. The original release and its checksums remain distinct.

The [three-part argument](https://github.com/0thernes/erdos-142-frontier-dossier/blob/main/lab/three_part_splits/Endpoint.lean) proves the upper bound $9/5+7\Delta$ for the same block sum. The [later universal cut study](https://github.com/0thernes/erdos142-universal-cut-split-sa3) gives $L_j\le31/40$ under the interval laws. Its rational telescoping theorem uses that cap, a recurrence and the charge $2d/(4-d)$. Relating the charge to logarithmic loss and instantiating the recurrence are separate steps. [Dossier issue 2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2) tracks the least additive constant at slope 14. [Atlas issue 9](https://github.com/0thernes/erdos-142-atlas/issues/9) records the broader question.

**17 December 2026 · proof-checked.** The [simultaneous rounded cuts proof](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/rounded_cuts) gives $L_j\le18/25$ and $\sum_{j=a}^{a+H-1}L_j\le43/25+(168/25)\Delta$ for every $k\ge3$ and $a,H\ge0$. It instantiates the integer bound at the actual maximum and uses a linear potential with the tighter cap. At slope 14 the least additive constant is in $[3/5,43/25]$. The optimal value and the pointwise limit remain open.

## How expensive is a cut?

Let $r_k(n)$ be the largest size of a subset of $[0,n)$ containing no nonconstant $k$-term arithmetic progression. For each fixed $k\ge3$, define $F_j=r_k(2^j)$, $D_j=2F_j-F_{j+1}$ and $E_j=\sum_{i<j}D_i$. At a cut $x+y=n$, separate optimization can overestimate the true maximum. For example, $r_3(5)+r_3(5)=8$ but $r_3(10)=5$. The doubling from 8 to 16 is exact in the same shell.

**DSC1 · gap · proof-checked.** For every $x+y\le2^{j+1}$,

$$
0\le r_k(x)+r_k(y)-r_k(x+y)\le 2E_j+D_j.
$$

The [finite argument](Cuts.lean) works for any subadditive function on the nonnegative integers taking nonnegative integer values and vanishing at zero. [Two equality cases](Sharp.lean) force the coefficients 2 and 1 separately even with monotonicity. Sharpness is for this general class.

**DSC2 · gap · proof-checked.** Let $L_j$ be the largest ratio $(r_k(x)+r_k(y))/r_k(x+y)-1$ over all $2^j\le x+y\le2^{j+1}$. For every starting index $a$ and block length $H$, [Energy.bound](Energy.lean) gives

$$
\Delta\le\sum_{j=a}^{a+H-1}L_j\le 8+14\Delta,\qquad
\Delta=\log\frac{2^HF_a}{F_{a+H}}.
$$

The [exceptional count](EverySplit.lean) for $H\ge1$ bounds the number of these indices with $L_j\ge\varepsilon>0$ by $(8+14(\log 2+4\sqrt{(H-1)\log 2}))/\varepsilon$. Thus the proportion of bad scales tends to zero uniformly in $a$. Sparse exceptions remain possible. Optimality of 8 and 14 is open.

**DSC3 · gap · proof-checked.** The following three statements are [equivalent for the actual interval maximum](Interval.lean).

- $\limsup_{j\to\infty} F_jF_{j+2}/F_{j+1}^2\le1$.
- $L_j\to0$, uniformly controlling every cut at every sufficiently large length.
- $r_k(2n)/r_k(n)\to2$ through all positive integers.

The test in the first bullet only uses powers of two. It is also equivalent to testing the analogous three-scale inequality at all starting lengths. For any certificates $0<w_j\le F_j\le U_j$, the mixed test $\limsup U_jU_{j+2}/w_{j+1}^2\le1$ holds exactly when both $L_j\to0$ and $U_j/w_j\to1$. No finite list of certificate values establishes the required tail.

## Proof map and provenance

- [Extremal](Extremal.lean) defines the maximum, proves equivalence with positive-step progressions and establishes the separated-digit product. [Blocks](Blocks.lean) uses Mathlib's Behrend sphere estimate for the uniform lower growth rate.
- [Cuts](Cuts.lean) proves the finite bound, then handles accumulated losses. [Curvature](Curvature.lean), [Envelopes](Envelopes.lean) and [Sampling](Sampling.lean) establish the abstract criterion. [Interval](Interval.lean) removes the structural hypotheses using the actual maximum.
- [LogBudget](LogBudget.lean) controls dyadic log losses. [Moment](Moment.lean) sums the two terms of the finite error. [EverySplit](EverySplit.lean) and [Energy](Energy.lean) maximize over the closed shells and cover all cuts, including zero-length parts.
- [RampCriterion](RampCriterion.lean) is the unmodified [Angle 28 file](https://github.com/0thernes/erdos-142-atlas/blob/330c4caeb50f80bd4de83d88c0cdbae0157d4e8c/lab/angle28/RampCriterion.lean). Its private slack argument is reproduced in Curvature. The companion [dyadic regularity study](https://github.com/0thernes/erdos-142-atlas/tree/765b2ecfdb27d0e1ab3d16424b42b190cacf1747/lab/dyadic_regularity) develops the accumulated-loss recurrence and bounds within-shell density oscillation. The cut statistic measures the cost of optimizing the two pieces separately.
- The formal results use Lean's standard principles of propositional extensionality, classical choice and quotient soundness or a subset. The modules are separate from the Dossier's core theorem counts.

## Replay

Use Python 3.10 or newer, Lean 4.35.0 via elan, and a clean checkout of [Mathlib 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with its dependencies. Run the first command in the Mathlib checkout and the remaining commands in this directory.

~~~sh
lake exe cache get Mathlib.Combinatorics.Additive.AP.Three.Behrend Mathlib.Analysis.SpecificLimits.Normed
python -B verify.py --mathlib /path/to/mathlib4
python -B Finite.py
tectonic paper.tex
~~~

The verifier builds all 13 modules in an empty temporary directory, treats warnings as errors, checks 44 dependency reports and runs the independent finite checks. The [recorded run](replay.txt) includes SHA-256 of the compiled sources. The [exact Python enumeration](Finite.py) tests 1,657,173 ordered splits for 7,567 normalized functions and 393,213 subsets for $k=3,4,5$ through length 16. Those tests are finite controls. The universal statements rest on the proofs.
