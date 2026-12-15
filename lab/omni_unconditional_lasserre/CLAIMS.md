# Claims Registry & Verification Evidence

Every mathematical and computational claim in this repository is verified by Lean 4's kernel (`v4.34.1`, Mathlib `d13f23b7`, `autoImplicit = false`) and corroborated by an independent Python exact-rational / exhaustive oracle (`verify_lasserre_small.py`).

## Fresh Lean 4 Kernel Audit (`lake build UnconditionalLasserre UnconditionalLasserre.VerifyAxioms`)
- **Result:** `Build completed successfully (3116 jobs)` (exit code `0`)
- **Axioms verified across all 16 audited declarations:** Strictly `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero custom axioms, zero `Lean.ofReduceBool` (`native_decide`).

| ID | Claim / Theorem | Lean 4 Declaration | Verified Axioms |
| :--- | :--- | :--- | :--- |
| C1 | Explicit rational density `c_r = 3/(16 C_r^2)`, `C_r √(p_r) = 1/2`, and `log(1/c_r) ≤ 84 r log(2r)` for all `r ≥ 1` | `UnconditionalLasserre.log_inv_c_rat_le` (`Constants.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C2 | Dominating frequency law pushforward control (`≤ 2 A_r`) and rational character expectations | `UnconditionalLasserre.domLaw_expect_le`, `domLaw_charProd_rat` (`DominatingLaw.lean`, `CharacterAndOverlap.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C3 | Exact Gram-overlap factorization and `(s, m, l)` masked tuple panel decomposition | `UnconditionalLasserre.gram_overlap_identity`, `masked_tuple_expansion` (`CharacterAndOverlap.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C4 | Earliest-dependent-index short inclusion–exclusion toggle over arbitrary field `K` and crossing 3-AP characterization | `UnconditionalLasserre.lemma_short_ie`, `crossing_iff_exists_triple` (`LinearIndepToggle.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C5 | Lagrange coefficient `L^2` bound, fourth-root phase extraction, `T_{s,m}` extraction, and single-slot Parseval gain `p_r` | `UnconditionalLasserre.lagrange_coeff_sq_le`, `phase_extract_T`, `lemma_extract`, `lemma_gain` (`FourierExtraction.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C6 | Panel assembly `|Q - Q_*| ≤ Q/2` and unconditional PSD + active PD of masked moment matrix | `UnconditionalLasserre.maskedMoment_psd_and_active_pd` (`MainBarrier.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C7 | **Headline Theorem 1.1:** Unconditional all-order finite-field Lasserre barrier over every odd-prime `𝔽_q^n` and every `V ⊆ 𝔽_q^n` | `UnconditionalLasserre.unconditional_lasserre_finite_field` (`MainBarrier.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C8 | **Headline Theorem 1.2:** Unconditional all-order integer interval transfer for `k`-APs (`k ≥ 3`) on `{0, ..., N-1}` | `UnconditionalLasserre.unconditional_lasserre_interval` (`MainBarrier.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C9 | **Headline Theorem 1.3:** Cap-set Lasserre degree lower bound `n log(3/ρ) ≤ 84 r log(2r)` (`r = Ω_ρ(n / log(2n))`) | `UnconditionalLasserre.unconditional_lasserre_capset_degree` (`MainBarrier.lean`) | `[propext, Classical.choice, Quot.sound]` |
| C10 | **Headline Theorem 1.4:** Order-`(r+2) → r` singleton (`X_v`, `1 - X_v`) and 3-AP edge localizing PSD inequalities | `UnconditionalLasserre.unconditional_lasserre_localizing` (`MainBarrier.lean`) | `[propext, Classical.choice, Quot.sound]` |

## Independent Python Oracle (`verify_lasserre_small.py`)
- Exact rational constants & `log(1/c_r) ≤ 84 r log(2r)` verified for `r = 1..25`.
- Lemma 3.3 short IE toggle exhaustively verified on all 81 points of `𝔽_3^4` (39 surviving subsets of 63 nonempty subsets).
- Exact `ℚ`-valued verification of `gram_overlap_identity` and the 3-AP Möbius localizing identity.
