-- SPDX-License-Identifier: Apache-2.0
import AvoiderEnforcerOscillation
import AvoiderEnforcerK4N16Shard0
import AvoiderEnforcerK4N16Shard1
import AvoiderEnforcerK4N16Shard2
import AvoiderEnforcerK4N16Shard3
import AvoiderEnforcerK4N16Shard4
import AvoiderEnforcerK4N16Shard5
import AvoiderEnforcerK4N16Shard6
import AvoiderEnforcerK4N16Shard7

/-!
# Unconditional Zero-Mathlib Lean 4.35.0 Closure of Strict Avoider–Enforcer `k = 4` (All `N ∈ Nat`)

Discharges the single remaining hypothesis `h16 : EnforcerWins 16 4 true 0 0` of
`AvoiderEnforcerOscillation.ae_k4_complete_of_N16` by assembling all 8 parallel kernel-checked
strictly-acyclic strategy DAG shards (50357 total nodes: 18,632 poison/packing leaves,
23,923 Enforcer moves, 7,802 Avoider branches) with ZERO `sorry`, ZERO `native_decide`,
and ZERO `Classical.choice` (strictly `[propext, Quot.sound]` for `k4_N16_AF_enforcer`)!

**Headline Unconditional Theorems:**
- `k4_N16_AF_enforcer : EnforcerWins 16 4 true 0 0`
- `k4_N17_EF_enforcer : EnforcerWins 17 4 false 0 0`
- `ae_k4_complete_unconditional`:
    `(∀ N : Nat, EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N)) ∧`
    `(∀ N : Nat, EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N))`
- Two live negative tamper controls confirming strict acyclicity (`cid < curId`) and
  poison/packing soundness reject corrupted certificates!
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace AvoiderEnforcer

private def ae16AllChunks : List (Nat × List EnfStep) :=
  ae16_shard0_chunks ++ ae16_shard1_chunks ++ ae16_shard2_chunks ++ ae16_shard3_chunks ++ ae16_shard4_chunks ++ ae16_shard5_chunks ++ ae16_shard6_chunks ++ ae16_shard7_chunks

private theorem ae16_root_lookup :
    ae16Tree.lookup 50356 = some (packState 0 0 true) := rfl

private theorem ae16_match_all :
    matchChunks16 (toListAcc16 ae16Tree []) ae16AllChunks = true := rfl

private theorem ae16_all_chunks_ok :
    ∀ p ∈ ae16AllChunks, checkEnfChunk16 aps16_4 ae16Tree p.1 p.2 = true := by
  intro p hp
  unfold ae16AllChunks at hp
  simp only [List.mem_append] at hp
  rcases hp with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact ae16_shard0_ok p h0
  · exact ae16_shard1_ok p h1
  · exact ae16_shard2_ok p h2
  · exact ae16_shard3_ok p h3
  · exact ae16_shard4_ok p h4
  · exact ae16_shard5_ok p h5
  · exact ae16_shard6_ok p h6
  · exact ae16_shard7_ok p h7

/-- **HEADLINE THEOREM 6A (Unconditional `k = 4, N = 16` Even Lock-In)**:
    Pure kernel-verified Enforcer winning strategy on `[0..15]` (Avoider-first)! -/
theorem k4_N16_AF_enforcer : EnforcerWins 16 4 true 0 0 :=
  ae16_sharded_sound ae16Tree ae16AllChunks 50356
    ae16_root_lookup ae16_match_all ae16_all_chunks_ok

/-- Derived `N = 17` Enforcer-first win via `+1`-Shift Duality (`enforcer_shift1_af_to_ef`). -/
theorem k4_N17_EF_enforcer : EnforcerWins 17 4 false 0 0 :=
  enforcer_shift1_af_to_ef 16 4 k4_N16_AF_enforcer

/-- **HEADLINE THEOREM 6B (Unconditional Complete All-`N` Strict Avoider–Enforcer `k = 4` Classification)**:
    Discharges `ae_k4_complete_of_N16` with ZERO hypotheses — complete for ALL `N ∈ Nat`
    and BOTH starting players! -/
theorem ae_k4_complete_unconditional :
    (∀ N : Nat, EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N)) ∧
    (∀ N : Nat, EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N)) :=
  ae_k4_complete_of_N16 k4_N16_AF_enforcer

/-! ### Live Negative Tamper Controls -/

/-- Negative tamper control 1: A self-referential cycle (`cid = curId`) is rejected by `checkEnfChildRef16`. -/
theorem tamper_ae16_cycle_rejected :
    checkEnfChildRef16 aps16_4 ae16Tree 50356 0 0 true (2 * 50356 + 1) = false := rfl

/-- Negative tamper control 2: A corrupted empty poison/packing leaf on empty board is rejected! -/
theorem tamper_ae16_corrupted_leaf_rejected :
    checkEnfNode16 aps16_4 ae16Tree 0 (.pigeon 0 0 true [] []) = false := rfl

end AvoiderEnforcer
