# An exact coefficient for a five-term lower bound

**Research edition 1.1.0 · 17 December 2026 · proof-checked**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Integer theorem](FiveUniform.lean) · [Real theorem](Asymptotic.lean) · [Dossier question 6](https://github.com/0thernes/erdos-142-frontier-dossier/issues/6)

Write $L=\log_2 N$, $\alpha=\log_2(5/3)$ and $K=257698037760$. For every integer $N\ge 2^{4096}$,

$$r_5(N)\ge (256K)^{-1} N L^{-2/3}2^{-6\alpha^{1/3}L^{1/3}}.$$

The extremum is [Interval.r](../scale_stability/Extremal.lean). The dependency chain goes through [Five.five_bound](../scale_stability/Bound.lean), which uses an odd radix and fits its construction in the requested interval. The proof of the real statement uses no rounded logarithm. The coefficient is exact for this estimate. Optimality among other constructions and the full Erdős #142 asymptotic remain open.

## What changed

The [earlier integer argument](../scale_stability/FiveAsymptotic.lean) uses the rational witnesses $185/251$ and $90331/100000$. Its concrete coefficient is 5.41986 and its general prefactor contains $5^p$ for a denominator $p$. Raising both sides of the desired comparison to the power $p$ replaces that factor by 2. The denominator can then vary with the input.

For $u\ge16$ and $2^{u^3}\le N\le 2^{(u+1)^3}$ take the least $t$ with $5^{u^3}\le3^{u^3}2^{t^3}$. The integer theorem gives $N\le K(u+1)^2 2^{6t}r_5(N)$. The real proof pays at most 64 for rounding the exponent and 4 for replacing $(u+1)^2$ by $4L^{2/3}$. FiveReal.five_asymptotic quantifies both constants.

## Clean replay

Use Python 3.9 or later and elan. The ten local modules include eight from the sibling scale_stability directory. Keep them together. For the last module use a built Mathlib checkout at [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with its dependencies. For example, in a new parent directory on a POSIX shell run

~~~sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib35
cd mathlib35
git checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
lake exe cache get
export MATHLIB_DIR="$PWD"
~~~

In the same shell change to this study directory and run

~~~sh
python -B replay.py
~~~

On Windows set the environment variable MATHLIB_DIR to the absolute path of the built Mathlib repository. The script selects Lean 4.35.0, checks the Mathlib commit, creates fresh local build products, checks the theorem dependencies and invokes leanchecker. Use a clean Mathlib checkout with trusted library builds. The independent [original replay](../scale_stability/replay.py) keeps its December 12 scope.

The stronger polynomial factor $L^{-1/3}$ in the [original preprint](../scale_stability/FiveTerms.pdf) requires a concentration argument. It remains outside this proof. See also the [two-band limit](../prefix_barrier/README.md). Both studies are AI-assisted and unrefereed.
