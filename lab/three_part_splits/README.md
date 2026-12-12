# Three-part bounds for interval splits in progression-free sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Article](Splits.pdf) · [LaTeX source](Splits.tex) · [Main Lean theorem](Endpoint.lean) · [Replay](verification.txt) · [Dossier issue 2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2)

**12 December 2026. Lean checked, unrefereed.** AI assistance included proof search, coding, testing and writing. Priority has not been established.

Let $r_k(n)$ be the largest size of a subset of $[0,n)$ with no nonconstant progression of length $k$. For fixed $k\ge3$ take $F_j=r_k(2^j)$. A cut at $x$ in an interval of length $x+y$ can overestimate its maximum if the pieces are optimized independently. Use the [same closed shells and logarithms](../dyadic_splits/Energy.lean) as the earlier study.

$$
L_j=\max_{2^j\le x+y\le2^{j+1}}\left(\frac{r_k(x)+r_k(y)}{r_k(x+y)}-1\right),
\qquad \Delta=\log\frac{2^H F_a}{F_{a+H}} .
$$

For all $a,H\ge0$, including the empty block,

$$
L_j\le\frac45,\qquad
\Delta\le\sum_{j=a}^{a+H-1}L_j\le\frac95+7\Delta .
$$

At coefficient 14 this reduces the upper bound on the least additive constant from 8 to **9/5**. The lower bound **3/5** comes from $k=3$, $a=3$, $H=1$. The split $10=5+5$ gives $8/5-1$ while $r_3(16)=2r_3(8)=8$. The optimum, the pointwise doubling limit and the asymptotic formula in Erdős problem 142 remain open.

## Why the estimate improves

1. [Gluing](Gluing.lean) and [three-part allowances](Three.lean) control the cost at both totals $m$ and $2m$. The allowance increases by at most twice the next doubling loss.
2. [Normalization](Ratios.lean), the [scalar inequality](Charge.lean) and the [logarithm estimate](LogStep.lean) give a [telescoping bound](BlockSeven.lean). The two coefficients 2 and 7 are necessary in that particular linear estimate on the scalar domain. This says nothing about their optimality for actual sets.
3. [SmallSide](SmallSide.lean) reconstructs the [earlier doubling proof](https://github.com/0thernes/erdos-142-atlas/blob/1e074cc720567a8f6304b9e83bd6b4cb2272246d/lab/interval_growth/IntervalGrowth.lean) for the interval maximum used here. [Pair](Pair.lean) combines gluing inequalities at several offsets from the midpoint. Applying the resulting four-fifths bound on the first shell saves another fifth in [Endpoint](Endpoint.lean).

## Reproduction

Use Python 3.10 or newer, Lean 4.35.0 via elan, a clean [Mathlib checkout at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with its dependencies, and the sibling [dyadic splits package](../dyadic_splits). Run the first command from Mathlib and the rest here.

~~~sh
lake exe cache get Mathlib.Combinatorics.Additive.AP.Three.Behrend Mathlib.Analysis.SpecificLimits.Normed
python -B verify.py --mathlib /path/to/mathlib4
python -B check.py
tectonic Splits.tex
~~~

The verifier compiles 12 prerequisite and nine new modules in a fresh directory with warnings treated as errors. It checks named dependency reports against the three standard Lean principles of propositional extensionality, classical choice and quotient soundness. It also runs the original finite check and the [new exact search](check.py). The latter covers 651 blocks through length 32 and every relevant progression length. Both coefficients 7 and 14 have finite maximum intercept 3/5 in this range. The universal upper bound uses the formal proof.
