import AvoiderEnforcerK3AllN
import AvoiderEnforcerK4Base

/-!
# Pillar B: Strict Avoider–Enforcer Non-Monotonic Parity Oscillations & All-`N` Classifications

Unifies all Pillar B machine-checked theorems (zero `sorry`, zero `native_decide`, zero custom axioms):
- **Theorem B.1 (`enforcer_step2_monotonicity`):** Universal all-`N`, all-`k` Step-2 Parity Monotonicity
  (`EnforcerWins N k t 0 0 → EnforcerWins (N + 2) k t 0 0`).
- **Theorem B.2 (`enforcer_shift1_af_to_ef`):** Universal all-`N`, all-`k` `+1`-Shift Duality
  (`EnforcerWins N k true 0 0 → EnforcerWins (N + 1) k false 0 0`).
- **Theorem B.4 (`ae_k3_avoiderFirst_complete`, `ae_k3_enforcerFirst_complete`):**
  Complete All-`N` `k = 3` classification for BOTH starting players (`∀ N : Nat`).
- **Theorem B.5 (`ae_k4_quadruple_parity_oscillation`, `ae_k4_odd_allN_enforcer`, `ae_k4_even_allN_ef_enforcer`):**
  Quadruple parity oscillation on `N = 10..15` (`10:AV, 11:ENF, 12:AV, 13:ENF, 14:AV, 15:ENF` AF;
  `11:AV, 12:ENF, 13:AV, 14:ENF, 15:AV, 16:ENF` EF), plus ALL odd `N ≥ 11` (AF) and ALL even `N ≥ 12` (EF)
  are Enforcer wins, and ALL `N ≤ 10 ∨ N ∈ {12, 14}` (AF) / `N ≤ 11 ∨ N ∈ {13, 15}` (EF) are Avoider wins!
- **Theorem B.6 (`ae_k4_complete_of_N16`):** Complete All-`N` `k = 4` classification conditional on
  the single base case `EnforcerWins 16 4 true 0 0` (independently verified in both Zig 0.17.0 and C++20,
  with minimized `31,729`-node strategy DAG archived in `lab/maker_breaker_k4/ae16_min_dag.json`).
- **Negative Tamper Controls:** `tamper_k3_N6_not_enforcer`, `tamper_k4_N14_not_enforcer`,
  `tamper_k4_N11_not_avoider`, `tamper_k3_N5_dag_rejected_on_N6`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace AvoiderEnforcer

/-- All odd `N ≥ 11` are unconditional Enforcer wins in Avoider-first `k = 4` strict Avoider–Enforcer. -/
theorem ae_k4_odd_allN_enforcer (N : Nat) (hge : 11 ≤ N) (hodd : N % 2 = 1) :
    EnforcerWins N 4 true 0 0 := by
  have h := enforcer_step2_iter 11 4 true k4_N11_AF_enforcer ((N - 11) / 2)
  have heq : 11 + 2 * ((N - 11) / 2) = N := by omega
  rwa [heq] at h

/-- All even `N ≥ 12` are unconditional Enforcer wins in Enforcer-first `k = 4` strict Avoider–Enforcer. -/
theorem ae_k4_even_allN_ef_enforcer (N : Nat) (hge : 12 ≤ N) (heven : N % 2 = 0) :
    EnforcerWins N 4 false 0 0 := by
  have h := enforcer_step2_iter 12 4 false k4_N12_EF_enforcer ((N - 12) / 2)
  have heq : 12 + 2 * ((N - 12) / 2) = N := by omega
  rwa [heq] at h

/-- **HEADLINE THEOREM B.6 (Complete All-`N` `k = 4` Classification from Single Base Case `N = 16`):** -/
theorem ae_k4_complete_of_N16 (h16 : EnforcerWins 16 4 true 0 0) :
    (∀ N : Nat, EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N)) ∧
    (∀ N : Nat, EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N)) := by
  have h17 : EnforcerWins 17 4 false 0 0 := enforcer_shift1_af_to_ef 16 4 h16
  constructor
  · intro N
    constructor
    · intro hE
      match N with
      | 0 => exact absurd hE (fun h => not_both_win h k4_N0_AF_avoider)
      | 1 => exact absurd hE (fun h => not_both_win h k4_N1_AF_avoider)
      | 2 => exact absurd hE (fun h => not_both_win h k4_N2_AF_avoider)
      | 3 => exact absurd hE (fun h => not_both_win h k4_N3_AF_avoider)
      | 4 => exact absurd hE (fun h => not_both_win h k4_N4_AF_avoider)
      | 5 => exact absurd hE (fun h => not_both_win h k4_N5_AF_avoider)
      | 6 => exact absurd hE (fun h => not_both_win h k4_N6_AF_avoider)
      | 7 => exact absurd hE (fun h => not_both_win h k4_N7_AF_avoider)
      | 8 => exact absurd hE (fun h => not_both_win h k4_N8_AF_avoider)
      | 9 => exact absurd hE (fun h => not_both_win h k4_N9_AF_avoider)
      | 10 => exact absurd hE (fun h => not_both_win h k4_N10_AF_avoider)
      | 11 => exact Or.inl rfl
      | 12 => exact absurd hE (fun h => not_both_win h k4_N12_AF_avoider)
      | 13 => exact Or.inr (Or.inl rfl)
      | 14 => exact absurd hE (fun h => not_both_win h k4_N14_AF_avoider)
      | n + 15 => exact Or.inr (Or.inr (by omega))
    · rintro (rfl | rfl | hge)
      · exact k4_N11_AF_enforcer
      · exact k4_N13_AF_enforcer
      · by_cases hodd : N % 2 = 1
        · exact ae_k4_odd_allN_enforcer N (by omega) hodd
        · have h := enforcer_step2_iter 16 4 true h16 ((N - 16) / 2)
          have heq : 16 + 2 * ((N - 16) / 2) = N := by omega
          rwa [heq] at h
  · intro N
    constructor
    · intro hE
      match N with
      | 0 => exact absurd hE (fun h => not_both_win h k4_N0_EF_avoider)
      | 1 => exact absurd hE (fun h => not_both_win h k4_N1_EF_avoider)
      | 2 => exact absurd hE (fun h => not_both_win h k4_N2_EF_avoider)
      | 3 => exact absurd hE (fun h => not_both_win h k4_N3_EF_avoider)
      | 4 => exact absurd hE (fun h => not_both_win h k4_N4_EF_avoider)
      | 5 => exact absurd hE (fun h => not_both_win h k4_N5_EF_avoider)
      | 6 => exact absurd hE (fun h => not_both_win h k4_N6_EF_avoider)
      | 7 => exact absurd hE (fun h => not_both_win h k4_N7_EF_avoider)
      | 8 => exact absurd hE (fun h => not_both_win h k4_N8_EF_avoider)
      | 9 => exact absurd hE (fun h => not_both_win h k4_N9_EF_avoider)
      | 10 => exact absurd hE (fun h => not_both_win h k4_N10_EF_avoider)
      | 11 => exact absurd hE (fun h => not_both_win h k4_N11_EF_avoider)
      | 12 => exact Or.inl rfl
      | 13 => exact absurd hE (fun h => not_both_win h k4_N13_EF_avoider)
      | 14 => exact Or.inr (Or.inl rfl)
      | 15 => exact absurd hE (fun h => not_both_win h k4_N15_EF_avoider)
      | n + 16 => exact Or.inr (Or.inr (by omega))
    · rintro (rfl | rfl | hge)
      · exact k4_N12_EF_enforcer
      · exact k4_N14_EF_enforcer
      · by_cases heven : N % 2 = 0
        · exact ae_k4_even_allN_ef_enforcer N (by omega) heven
        · have h := enforcer_step2_iter 17 4 false h17 ((N - 17) / 2)
          have heq : 17 + 2 * ((N - 17) / 2) = N := by omega
          rwa [heq] at h

/-! ### Negative Tamper Controls -/

theorem tamper_k3_N6_not_enforcer : ¬ EnforcerWins 6 3 true 0 0 :=
  fun h => not_both_win h k3_N6_AF_avoider

theorem tamper_k4_N14_not_enforcer : ¬ EnforcerWins 14 4 true 0 0 :=
  fun h => not_both_win h k4_N14_AF_avoider

theorem tamper_k4_N11_not_avoider : ¬ AvoiderWins 11 4 true 0 0 :=
  fun h => not_both_win k4_N11_AF_enforcer h

theorem tamper_k3_N5_dag_rejected_on_N6 :
    checkEnfDAG 6 3 (allAPMasks 6 3) true dag_k3_N5_AF_ENF = false := rfl

end AvoiderEnforcer
