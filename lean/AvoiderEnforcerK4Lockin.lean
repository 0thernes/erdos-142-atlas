-- SPDX-License-Identifier: Apache-2.0
import AvoiderEnforcerOscillation
import AvoiderEnforcerK4LockinS0
import AvoiderEnforcerK4LockinS1
import AvoiderEnforcerK4LockinS2
import AvoiderEnforcerK4LockinS3
import AvoiderEnforcerK4LockinS4
import AvoiderEnforcerK4LockinS5
import AvoiderEnforcerK4LockinS6
import AvoiderEnforcerK4LockinS7

/-!
# Unconditional All-`N` Closure of Strict Avoider-Enforcer 4-AP Games (`Q14` Complete!)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms proof closing the SINGLE remaining base case `EnforcerWins 16 4 true 0 0` inside Lean's
pure kernel across 8 independent pure-GMP static-table shards (`26214` fused steps:
`7669` `avReply` + `18545` `pigeon`), discharging `ae_k4_complete_of_N16` UNCONDITIONALLY:
- **`ae_k4_avoiderFirst_complete_uncond`:** `EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N)`
- **`ae_k4_enforcerFirst_complete_uncond`:** `EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N)`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AvoiderEnforcerK4Lockin

open AvoiderEnforcer

/-- **UNCONDITIONAL BASE CASE (`k4_N16_AF_enforcer_uncond`):**
    Stitches all 8 pure-kernel static-table shard proofs (`26214` steps total)
    to prove `EnforcerWins 16 4 true 0 0` with zero external assumptions! -/
theorem k4_N16_AF_enforcer_uncond : EnforcerWins 16 4 true 0 0 := by
  have h0 : ∀ j < 0, ∀ v, table_k4_N16.get j = some v → FEnfValid v := fun _ hj => by omega
  have h1 : ∀ j < 3277, ∀ v, table_k4_N16.get j = some v → FEnfValid v := by
    have hr := checkRange_sound steps_k4_N16_s0 0 h0 check_k4_N16_s0_ok
    rw [steps_k4_N16_s0_len] at hr; exact hr
  have h2 : ∀ j < 6554, ∀ v, table_k4_N16.get j = some v → FEnfValid v := by
    have hr := checkRange_sound steps_k4_N16_s1 3277 h1 check_k4_N16_s1_ok
    rw [steps_k4_N16_s1_len] at hr; exact hr
  have h3 : ∀ j < 9831, ∀ v, table_k4_N16.get j = some v → FEnfValid v := by
    have hr := checkRange_sound steps_k4_N16_s2 6554 h2 check_k4_N16_s2_ok
    rw [steps_k4_N16_s2_len] at hr; exact hr
  have h4 : ∀ j < 13108, ∀ v, table_k4_N16.get j = some v → FEnfValid v := by
    have hr := checkRange_sound steps_k4_N16_s3 9831 h3 check_k4_N16_s3_ok
    rw [steps_k4_N16_s3_len] at hr; exact hr
  have h5 : ∀ j < 16385, ∀ v, table_k4_N16.get j = some v → FEnfValid v := by
    have hr := checkRange_sound steps_k4_N16_s4 13108 h4 check_k4_N16_s4_ok
    rw [steps_k4_N16_s4_len] at hr; exact hr
  have h6 : ∀ j < 19662, ∀ v, table_k4_N16.get j = some v → FEnfValid v := by
    have hr := checkRange_sound steps_k4_N16_s5 16385 h5 check_k4_N16_s5_ok
    rw [steps_k4_N16_s5_len] at hr; exact hr
  have h7 : ∀ j < 22939, ∀ v, table_k4_N16.get j = some v → FEnfValid v := by
    have hr := checkRange_sound steps_k4_N16_s6 19662 h6 check_k4_N16_s6_ok
    rw [steps_k4_N16_s6_len] at hr; exact hr
  have h8 : ∀ j < 26214, ∀ v, table_k4_N16.get j = some v → FEnfValid v := by
    have hr := checkRange_sound steps_k4_N16_s7 22939 h7 check_k4_N16_s7_ok
    rw [steps_k4_N16_s7_len] at hr; exact hr
  have hroot := h8 26213 (by decide) _ table_root_ok
  exact fEnfValid_elim (by decide) (by decide) hroot

/-- Derived Enforcer-first odd lock-in `N = 17` via `+1`-Shift Duality. -/
theorem k4_N17_EF_enforcer_uncond : EnforcerWins 17 4 false 0 0 :=
  enforcer_shift1_af_to_ef 16 4 k4_N16_AF_enforcer_uncond

/-- **MASTER THEOREM (`ae_k4_complete_uncond` — Complete Unconditional All-`N` `k = 4` Classification):**
    Closes `AvoiderEnforcer.ae_k4_complete_of_N16` UNCONDITIONALLY for EVERY `N : Nat` and BOTH
    starting players with ZERO external assumptions! -/
theorem ae_k4_complete_uncond :
    (∀ N : Nat, EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N)) ∧
    (∀ N : Nat, EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N)) :=
  ae_k4_complete_of_N16 k4_N16_AF_enforcer_uncond

theorem ae_k4_avoiderFirst_complete_uncond (N : Nat) :
    EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N) :=
  ae_k4_complete_uncond.1 N

theorem ae_k4_enforcerFirst_complete_uncond (N : Nat) :
    EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N) :=
  ae_k4_complete_uncond.2 N

/-- Negative tamper control: bogus pigeonhole witness on empty board `(0, 0)` is rejected. -/
theorem tamper_k4_N16_empty_pigeon_rejected :
    checkStepStatic table_k4_N16 26213 (.pigeon 0 0 true [] []) = false := rfl

/-- Negative tamper control: self-referential cycle at root (`j = 26213 ≮ 26213`) is rejected. -/
theorem tamper_k4_N16_cycle_rejected :
    checkStaticRef table_k4_N16 26213 0 0 true 52427 = false := rfl

end AvoiderEnforcerK4Lockin
