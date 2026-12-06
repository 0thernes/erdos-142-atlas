# Statement Fidelity Audit — `palomar_frontier_v22`

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero-Mathlib, zero-import `Challenge.lean`)
- **Permitted Axioms:** Strictly standard Lean foundational axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms; integer separation `capset_exponential_gap_exceeds_at_14` is axiom-free `[]` and `capset_exponential_gap_all_ge_14` uses `[propext, Quot.sound]`)
- **Epistemic Boundary:** Erdős Problem #142 on $r_k(N)$ remains OPEN. Every statement below governs Lasserre/SoS relaxations, extraspecial 2-groups, and 3-AP saturation.

## Challenge-to-Theorem Mapping

| Palomar Challenge (`Challenge.lean`) | Discharged Theorem (`Solution.lean`) | Source Module (`lean/*.lean`) | Fidelity Verification |
|---|---|---|---|
| `Challenge_Lasserre3_H4_LinearBarrier` | `solve_lasserre3_H4_linear_barrier` | `Lasserre3H4LinearBarrier.lasserre3_H4_linear_barrier_all_N` | Exact `Row3` / `Has4APList` / `quadL3` / `FeasibleL3H4` correspondence; integral indicator soundness proved in `integral_feasible_L3H4`; non-vacuity instantiated at `N = 1000`. |
| `Challenge_Lasserre2_CapSet_ExponentialBarrier` | `solve_lasserre2_capset_exponential_barrier` | `Lasserre2CapSetBarrier.lasserre2_capset_barrier_all_n`, `capset_exponential_gap_all_ge_14` | Base-3 vector space `f3Add` matches $\mathbb{F}_3^n$ digitwise; `IsAffineLineF3` checks distinct $a+b+c = 0$; exact $D=162$ moment matrix verified against 4-term SoS with zero residual; non-vacuity at $n = 2$ and $n = 14$. |
| `Challenge_Extraspecial_ArfWitt_Exact` | `solve_extraspecial_arf_witt_exact` | `ExtraspecialExactArfWitt.extraspecialPlus_ap4_exact`, `extraspecialMinus_ap4_exact`, `extraspecial_ap3_exact` | Exact bit-encoded cocycle `esCocycle` / `esMul` matches `extraspecialGroup`; distinct-term right-progression `ES_AP4Free` / `ES_AP3Free`; non-vacuity instantiated at $d = 3$ (order 128) and $d = 4$ (order 512). |
| `Challenge_Sat3_Cyclic_And_Interval_ThetaSqrt` | `solve_sat3_cyclic_and_interval_theta_sqrt` | `CsajbokNagySaturation.csajbok_nagy_cyclic_all_m`, `interval_sat3_universal_all_N`, `interval_sat3_universal_lower`, `interval_sat3_sharp_infinitely_often` | Exact literal `Complete3APFreeMod` and `Maximal3APFreeInterval` (duplicate-free, bounded, 3-AP-free, inclusion-maximal); non-vacuity instantiated at $m = 1000$ and $N_5 = 683$. |
