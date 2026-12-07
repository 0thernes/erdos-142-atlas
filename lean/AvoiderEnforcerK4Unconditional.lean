import AvoiderEnforcerOscillation
import AvoiderEnforcerK4N16X0
import AvoiderEnforcerK4N16X1
import AvoiderEnforcerK4N16X2
import AvoiderEnforcerK4N16X3
import AvoiderEnforcerK4N16X4
import AvoiderEnforcerK4N16X5
import AvoiderEnforcerK4N16X6
import AvoiderEnforcerK4N16X7

/-!
# Link 4: Unconditional All-`N` Complete Classification of Strict Avoider–Enforcer 4-AP Games

Closes the single remaining base case `EnforcerWins 16 4 true 0 0` in pure zero-Mathlib Lean 4.35.0
by decomposing Avoider's 16 opening moves into 8 reflection-reduced shards (`x ∈ {0..7}`, verified
independently in `AvoiderEnforcerK4N16X0 .. X7`) plus reflection invariance `enforcer_rev` (`x ∈ {8..15}`),
discharging `AvoiderEnforcer.ae_k4_complete_of_N16` with **ZERO HYPOTHESES**:

- **Avoider-first `k = 4` (`∀ N : Nat`):** `EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N)`.
- **Enforcer-first `k = 4` (`∀ N : Nat`):** `EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N)`.
- **Unconditional exact threshold lock-in:** `N_AF*(4) = 15`, `N_EF*(4) = 16`, with exact quadruple
  parity oscillation on `N ∈ {10..15}` (AF) and `N ∈ {11..16}` (EF).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace AvoiderEnforcer

private theorem rev_bit_16 (x : Nat) (hx : x < 16) :
    revMask 16 (1 <<< x) = 1 <<< (15 - x) ∧ revMask 16 0 = 0 := by
  constructor
  · have h : (List.range 16).all (fun i => revMask 16 (1 <<< i) == 1 <<< (15 - i)) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_range.mpr hx))
  · decide

/-- **BASE LOCK-IN THEOREM (`k4_N16_AF_enforcer`)**:
    Unconditional pure-kernel proof that Enforcer wins strict Avoider–Enforcer 4-AP on `[0..15]`
    even when Avoider moves first! -/
theorem k4_N16_AF_enforcer : EnforcerWins 16 4 true 0 0 := by
  apply EnforcerWins.avMove ⟨0, by decide, by decide, by decide⟩
  intro x ⟨hx16, _, _⟩
  have hor0 : (0 : Nat) ||| (1 <<< x) = 1 <<< x := Nat.zero_or _
  rw [hor0]
  have hrev_x : ∀ y < 8, EnforcerWins 16 4 false (1 <<< y) 0 → EnforcerWins 16 4 false (1 <<< (15 - y)) 0 := by
    intro y hy hEy
    have hr := enforcer_rev hEy
    obtain ⟨h1, h2⟩ := rev_bit_16 y (by omega)
    rwa [h1, h2] at hr
  match x with
  | 0  => exact k4_N16_x0_enforcer
  | 1  => exact k4_N16_x1_enforcer
  | 2  => exact k4_N16_x2_enforcer
  | 3  => exact k4_N16_x3_enforcer
  | 4  => exact k4_N16_x4_enforcer
  | 5  => exact k4_N16_x5_enforcer
  | 6  => exact k4_N16_x6_enforcer
  | 7  => exact k4_N16_x7_enforcer
  | 8  => exact hrev_x 7 (by decide) k4_N16_x7_enforcer
  | 9  => exact hrev_x 6 (by decide) k4_N16_x6_enforcer
  | 10 => exact hrev_x 5 (by decide) k4_N16_x5_enforcer
  | 11 => exact hrev_x 4 (by decide) k4_N16_x4_enforcer
  | 12 => exact hrev_x 3 (by decide) k4_N16_x3_enforcer
  | 13 => exact hrev_x 2 (by decide) k4_N16_x2_enforcer
  | 14 => exact hrev_x 1 (by decide) k4_N16_x1_enforcer
  | 15 => exact hrev_x 0 (by decide) k4_N16_x0_enforcer
  | n + 16 => omega

/-- **HEADLINE LINK-4 THEOREM (`ae_k4_allN_unconditional`)**:
    100% UNCONDITIONAL complete all-`N` classification of strict Avoider–Enforcer 4-AP games
    for EVERY `N : Nat` and BOTH starting players (zero external hypotheses!). -/
theorem ae_k4_allN_unconditional :
    (∀ N : Nat, EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N)) ∧
    (∀ N : Nat, EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N)) :=
  ae_k4_complete_of_N16 k4_N16_AF_enforcer

/-- Corollary: `N = 17` Enforcer-first unconditional win (completing odd-board EF lock-in). -/
theorem k4_N17_EF_enforcer_unconditional : EnforcerWins 17 4 false 0 0 :=
  enforcer_shift1_af_to_ef 16 4 k4_N16_AF_enforcer

/-- Corollary: Complete all-`N` Avoider-win characterization for both starting players. -/
theorem ae_k4_allN_avoider_unconditional :
    (∀ N : Nat, AvoiderWins N 4 true 0 0 ↔ (N ≤ 10 ∨ N = 12 ∨ N = 14)) ∧
    (∀ N : Nat, AvoiderWins N 4 false 0 0 ↔ (N ≤ 11 ∨ N = 13 ∨ N = 15)) := by
  have ⟨hAF, hEF⟩ := ae_k4_allN_unconditional
  constructor
  · intro N; rw [avoiderWins_iff_not_enforcerWins, hAF]; omega
  · intro N; rw [avoiderWins_iff_not_enforcerWins, hEF]; omega

end AvoiderEnforcer
