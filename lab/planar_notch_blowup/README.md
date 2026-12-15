# Planar Notch Exponential Blowup & Distinct-Endpoint (`x ≠ z`) Resolution

Standalone zero-Mathlib Lean 4.36.0 formalization and AMS-LaTeX white paper resolving the open distinct-endpoint (`x ≠ z`) escape question for the Elsholtz–Roth planar notch midpoint-potential obstruction at $\beta = 1/10$ (`NotchReview142.md`, Anomaly #37).

- **Author:** Alexander Stephen Donahue (ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, Washington)
- **License:** Apache-2.0

## Main Results
1. **Resolution of the Distinct-Endpoint Escape Question (`distinct_endpoint_half_period_le`):** Proves via a 4-line dyadic midpoint-convexity induction (`dyadic_midpoint_convex_right`, `dyadic_midpoint_convex_left`, zero continuity or measurability assumed!) that strictly distinct endpoints (`x ≠ z`) still force the half-period dominance inequality `f(q) ≤ f(p)` for every interior point `p` and half-period shift `2q ≡ 2p (mod Z^2)`.
2. **Exact Rational Planar Notch Blowup:** Kernel-checked proofs of `cyclic_upper_bounds`, `doubling_recurrence`, `uniform_notch_margins` (`1/12 < τ < 9/100`, `4τ^2 > 1/36`, `ν' a < λ G(τ)`), `finite_grid_notch_margin` (`G(τ) - u > 0.23 η` for all `L0 ≥ 14`, yielding `exp(Ω(δ^{-1/2}))`), `yChain_formula`, and `no_bounded_distinct_endpoint_potential_of_all_n`.

## Verification Commands
```powershell
lean -DwarningAsError=true PlanarNotchBlowup.lean
python -B verify.py
tectonic paper.tex
```
