# Statement Fidelity Audit — `lean/palomar_capset_degree6/`

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Toolchain:** `leanprover/lean4:v4.35.0` (Zero Mathlib, Zero Imports in `Challenge.lean`)
- **Axioms:** Strictly within `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

| Paper Claim | Main Repo Symbol | Standalone Zero-Import Palomar Target | Verification Scope |
|---|---|---|---|
| Unrestricted Degree-6 SoS cap-set upper bound & Degree-4 vs. Degree-6 phase transition (`∀ n ≥ 4`, `L_3(H_3(F_3^n)) ≤ (13·3^n + 27)/40 < 3^{n-1} ≤ L_2^{loc+}(H_3(F_3^n))`) | `Lasserre3CapSetPhase.capset_degree4_vs_degree6_phase_transition` (`Lasserre3CapSetPhase.lasserre3_capset_exact_bound_all_n`) | `PalomarCapSetDegree6.solve_degree6_capset_dual_and_separation` | Full unrestricted moment-matrix reduction in main repo (`6/6` kernels); standalone 44-sq PSD + all-`n ≥ 4` arithmetic gap (`14,425,398` at `n = 4`) in Palomar (`6/6` kernels) |
| Exact `F_3^2` cap-set base (`L_3(H_3(F_3^2)) = 4`) & `F_3^3` 9-cap paraboloid | `Lasserre3CapSetPhase.lasserre3_F3_2_exact_4` & `lasserre3_F3_3_paraboloid_9` | `PalomarCapSetDegree6.solve_f3_2_exact_cap_base` | Exhaustive 5-subset line check on `F_3^2` + explicit cap witnesses (`6/6` kernels) |
| Universal least-prime-factor & even-`k` half-split cutoff laws (`β_k(< lpf(k)) = (k-1)/k`, `β_{2m}(2..lpf(2m-1)-1) = (2m-2)/(2m-1)`) | `CompositeCutoffLaws.beta_k_exact_below_lpf` & `beta_even_half_split_exact` | `PalomarCapSetDegree6.solve_composite_even_cutoff_laws` | Literal self-contained universal quantifiers (`∀ k D`, `∀ m D w`, `6/6` kernels) |
| Exact periodic lower bounds closing `β_7(8) = 31/42` (48/48 `k = 7`) and `β_9(9) = 50/63` | `CompositeCutoffLaws.beta_7_lower_D8_31_42` & `beta_9_lower_D9_50_63` | `PalomarCapSetDegree6.solve_exact_periodic_closures_k7d8_k9d9` | Period-84 (`62/84`) & period-63 (`50/63`) constructive lower bounds (`6/6` kernels, `[propext, Quot.sound]` only); matched by 3-language bit-exact Myhill–Nerode upper bounds |
