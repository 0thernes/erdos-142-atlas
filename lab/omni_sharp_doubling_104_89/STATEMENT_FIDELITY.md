# Statement Fidelity Audit

Comparison of informal mathematical claims in `paper/main.pdf` against exact machine-checked Lean 4 declarations in `SharpDoublingBarrier` (`autoImplicit = false`).

| Paper Theorem | Lean Declaration | Exact Formal Content & Anti-Vacuity Check | Axioms |
|---|---|---|---|
| Def. 2.1 (`extra_d`, `F_d`) | `SharpDoublingBarrier.Profile.extra`, `Profile.F` | Exact integer-scaled piecewise-linear envelope `F d x = A * (M * x) + extra d (x % (2 * d))` where `extra d u = (d - r) * G q + r * G (q + 1)` for `M * u = q * d + r`, `r < d`. Matches Paper II Definition 2.1 verbatim. | Constructive def |
| Thm. 3.1 (Sharp $104/89$ barrier) | `F104_89_mono`, `F104_89_sub`, `F104_89_glue`, `F104_89_ratio`, `F104_89_lift_universal`, `F104_89_all_stanley_lifts` | Proved universally over all `d > 0` and all `x, y : Nat` (no bounded-domain restriction). | `[propext, Quot.sound]` |
| Table 1 ($48/41$ and $32/27$) | `F48_41_{mono,sub,glue,ratio,lift_universal}`, `F32_27_{mono,sub,glue,ratio,lift_universal}` | Same universal quantification over `d > 0` and `x, y : Nat`. | `[propext, Quot.sound]` |
| Thm. 4.1 ($r_3$ finite tree & lift refutation) | `free3_count_18_le_8`, `meshBarrier_lift_false_for_r3`, `free3_stanley_density_all_ge_8` | Concrete `Fin 18` 3-AP-free cardinality bound proved via kernel-checked branch-and-bound certificate (`decide` without `native_decide`), refuting uniform mesh-barrier lift for $r_3$. | `[propext, Quot.sound]` |

All 18 audited declarations compile under Lean `v4.35.0` with zero `Mathlib`, zero `Classical.choice`, zero `sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool`.
