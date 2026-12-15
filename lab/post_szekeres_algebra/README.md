# Exact Infinite All-$m$ Post-Szekeres Perturbation Algebra (`1, 4, 14, 41, 99`)

Standalone zero-Mathlib Lean 4.36.0 formalization and AMS-LaTeX white paper resolving the exact algebraic mechanism behind the post-Szekeres optimal-set multiplicity sequence `1, 4, 14, 41, 99` (`Anomaly #26` / `E142-G-1633`) unconditionally for **every $m \ge 4$**.

- **Author:** Alexander Stephen Donahue (ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, Washington)
- **License:** Apache-2.0

## Main Results
1. **Universal $(\mathrm{top}_2, \mathrm{bot}_2)$ Base-9 Zero-Carry Lifting (`lift22_ap3_free`, `lift22_eq_of_same_image`):** Proves for every $m \ge 4$ that any 16-entry shift template passing the finite carry-avoidance predicate `isValid22` lifts to a 3-AP-free subset of $[0, T_m + j)$ of exact cardinality $2^m$, with distinct templates yielding distinct sets. Kernel-verified on `1, 4, 14, 41, 95` stratified templates across $j = 0, 1, 2, 3, 4$.
2. **Sign-Monotone $\mathrm{top}_3$ Lifting & Separation (`lift3_ap3_free`, `lift3_ne_lift22_ge5`):** Proves for every $m \ge 4$ that the 4 piecewise-constant `top3` templates at $j = 4$ (`[0,0,0,0,2,2,3,4]`, `[0,0,0,0,2,3,4,4]`, `[0,0,1,2,4,4,4,4]`, `[0,1,2,2,4,4,4,4]`) lift to 4 further 3-AP-free sets, pairwise distinct from each other and from all 95 `(top2, bot2)` sets.
3. **Master All-$m$ Lower Bounds (`post_szekeres_j0_ge_1` .. `post_szekeres_j4_ge_99`):** Proves unconditionally for every $m \ge 4$ that $\mu(m, j) \ge 1, 4, 14, 41, 99$ for $j = 0, 1, 2, 3, 4$, matching the exact $m = 4$ AllSAT counts with zero slack.

## Verification Commands
```powershell
lean -DwarningAsError=true PostSzekeresAlgebra.lean
python -B verify.py
tectonic paper.tex
```
