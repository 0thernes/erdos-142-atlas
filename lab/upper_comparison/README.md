# Three-term upper bounds, independent review

**Study 1.0.0 · 20 December 2026 · verified arithmetic.** [Article source](Review.tex) · [Axiom report](AXIOMS.txt) · [Source hashes](SHA256SUMS)

The [article](Review.pdf) compares specific dated drafts. The numbers describe strict exponent ranges for integer intervals. Source dates and versions matter. The review supplies the inequalities and an independent rational calculation. The underlying unpublished drafts remain outside the distribution.

Run `python -I -B verify.py` to compare the exact fractions and the negative control with the saved results, then check all four Lean reports. A changed exponent ordering, a missing feasible vertex or an unbounded negative direction would invalidate the corresponding comparison. Rebuild the paper with `tectonic Review.tex`. Unrefereed and AI-assisted.

The [review](Review.pdf) covers four local drafts. They are Expansion.tex (December 12 directory, revised source), Alternating.tex, Compression.tex and Mixed.tex (December 17 directory). The last two conclusions depend on analytic hypotheses. See the [exact calculation](expected.json) and [Lean comparison](Ordering.lean).

## Run

~~~sh
python -I -B audit.py
lean +leanprover/lean4:v4.35.0 -j1 -DwarningAsError=true Ordering.lean
~~~

Python 3.11+ suffices, with no external packages. The output contains exact fractions and decimal previews. The scalar test enumerates all feasible intersections of every boundary line, including the extra tail hinge of the mixed-moment expression. The two unbounded rays are checked separately. Lean checks the integer comparisons and algebraic identity. Neither script proves a Fourier or packing theorem.

The Mixed draft raises the [mixed moments](https://github.com/ZachL111/erdos-142/blob/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/mixed-moments/main.tex) threshold from 80/297 to 250000/928121. Lewis's [Conditional columns](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/conditional-columns/main.tex) (blob 659faac41f1f84943116da3807919f50a19c3bab) claims the stronger range s < 10000/37109. These are strict ranges. The later manuscript has partial Lean support. Its analytic dependencies were not independently certified here. The [subquarter Lean statements](https://github.com/c0ldzy17/roth-subquarter/blob/cc026e0360d8784eb2946418d7cdb51074fe3eab/R3/CheckedQuarter.lean) cover each fixed s < 1/4. The earlier replay evidence belongs to the December 15 snapshot.
