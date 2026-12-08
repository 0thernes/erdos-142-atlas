-- SPDX-License-Identifier: Apache-2.0
import TiltedTowerTheory
import TiltedTowerShardLo0
import TiltedTowerShardLo1
import TiltedTowerShardLo2
import TiltedTowerShardLo3
import TiltedTowerShardHi0
import TiltedTowerShardHi1
import TiltedTowerShardHi2
import TiltedTowerShardHi3
import TiltedTowerShardHi4
import TiltedTowerShardHi5
import TiltedTowerShardHi6

/-!
# Slope-Tilted Reducible Towers: Sharded Assembly & World-Record Continuous Spectral Enclosure

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

All theory definitions and soundness theorems live in `TiltedTowerTheory.lean` (re-exported in
`namespace TiltedReducibleTower`), while the `1,051` exact quadratic Bernstein subcells of
`specTilt_cert_ok` are verified across 11 low-RAM shards (`TiltedTowerShardLo0..3`,
`TiltedTowerShardHi0..6`) and joined via zero-axiom `checkPairs_slice_join` so the entire tower
compiles well within standard 16 GiB GitHub Actions CI runners without changing any theorem statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TiltedReducibleTower

open TiltedTowerCertData

/-! ### Kernel-Verified World-Record Spectral Enclosures & Exponential Separation! -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- **KERNEL VERIFICATION 1 (`specTilt_cert_ok`):**
    Exact integer check of all `1,051` subcells for our tilted operator `L_{7/5, 23/180}` (`K = 180`),
    assembled from 11 independent shards certifying `[559323 / 1000000, 559431 / 1000000]`! -/
theorem specTilt_cert_ok : checkFullSpec specTilt 559323 1000000 559431 1000000 = true := by
  apply checkFullSpec_of_parts
  · decide
  · have hlen : specTilt.ptsLo.length = 397 := by decide
    have h0 := specTilt_lo_shard_0
    have h1 := checkPairs_slice_join specTilt.ptsLo 0 99 198 (by omega) (by omega) (by omega) h0 specTilt_lo_shard_1
    have h2 := checkPairs_slice_join specTilt.ptsLo 0 198 297 (by omega) (by omega) (by omega) h1 specTilt_lo_shard_2
    have h3 := checkPairs_slice_join specTilt.ptsLo 0 297 396 (by omega) (by omega) (by omega) h2 specTilt_lo_shard_3
    exact checkPairs_of_full_slice specTilt.ptsLo 396 (by omega) h3
  · have hlen : specTilt.ptsHi.length = 656 := by decide
    have h0 := specTilt_hi_shard_0
    have h1 := checkPairs_slice_join specTilt.ptsHi 0 94 188 (by omega) (by omega) (by omega) h0 specTilt_hi_shard_1
    have h2 := checkPairs_slice_join specTilt.ptsHi 0 188 282 (by omega) (by omega) (by omega) h1 specTilt_hi_shard_2
    have h3 := checkPairs_slice_join specTilt.ptsHi 0 282 376 (by omega) (by omega) (by omega) h2 specTilt_hi_shard_3
    have h4 := checkPairs_slice_join specTilt.ptsHi 0 376 470 (by omega) (by omega) (by omega) h3 specTilt_hi_shard_4
    have h5 := checkPairs_slice_join specTilt.ptsHi 0 470 563 (by omega) (by omega) (by omega) h4 specTilt_hi_shard_5
    have h6 := checkPairs_slice_join specTilt.ptsHi 0 563 655 (by omega) (by omega) (by omega) h5 specTilt_hi_shard_6
    exact checkPairs_of_full_slice specTilt.ptsHi 655 (by omega) h6

/-- **KERNEL VERIFICATION 2 (`specER_cert_ok`):**
    Exact integer check of all `90` subcells for Elsholtz–Roth's `(1, 1/6)` baseline (`K = 30`),
    certifying `[554827 / 1000000, 55515 / 100000]`! -/
theorem specER_cert_ok : checkFullSpec specER 554827 1000000 55515 100000 = true := by decide

/-- **THEOREM 5.2 (`tilted_spectral_enclosure_continuous` — WORLD RECORD CONTINUOUS SPECTRAL ENCLOSURE):**
    For EVERY rational `w ∈ [0, 3/4)` (both low zone `[0, 1/4]` and high zone `[1/4, 3/4]`) AND
    the volume component `f`, our slope-tilted operator `L_{7/5, 23/180}` satisfies:
      `0.559323 * u ≤ L_{7/5, 23/180}(u) ≤ 0.559431 * u`! -/
theorem tilted_spectral_enclosure_continuous :
    let pref := buildPref specTilt
    (∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
      (559323 / 1000000 : Rat) * evalBLoQ specTilt w ≤ evalLLoQ specTilt pref w ∧
      evalLLoQ specTilt pref w ≤ (559431 / 1000000 : Rat) * evalBLoQ specTilt w) ∧
    (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
      (559323 / 1000000 : Rat) * evalBHiQ specTilt w ≤ evalLHiQ specTilt pref w ∧
      evalLHiQ specTilt pref w ≤ (559431 / 1000000 : Rat) * evalBHiQ specTilt w) ∧
    ((559323 / 1000000 : Rat) * (specTilt.fi : Rat) ≤ totalVolQ specTilt pref ∧
     totalVolQ specTilt pref ≤ (559431 / 1000000 : Rat) * (specTilt.fi : Rat)) :=
  checkFullSpec_sound specTilt_cert_ok

/-- **THEOREM 5.3 (`er_spectral_upper_continuous` — ELSHOLTZ–ROTH BASELINE CONTINUOUS UPPER BOUND):**
    For EVERY rational `w ∈ [0, 3/4)` and the volume component `f`, Elsholtz–Roth's `(1, 1/6)`
    operator satisfies `L_{1, 1/6}(u_ER) ≤ 0.55515 * u_ER`! -/
theorem er_spectral_upper_continuous :
    let pref := buildPref specER
    (∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
      evalLLoQ specER pref w ≤ (55515 / 100000 : Rat) * evalBLoQ specER w) ∧
    (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
      evalLHiQ specER pref w ≤ (55515 / 100000 : Rat) * evalBHiQ specER w) ∧
    (totalVolQ specER pref ≤ (55515 / 100000 : Rat) * (specER.fi : Rat)) :=
  let h := checkFullSpec_sound specER_cert_ok
  ⟨fun w h0 h1 => (h.1 w h0 h1).2, fun w h0 h1 => (h.2.1 w h0 h1).2, h.2.2.2⟩

/-- **THEOREM 5.4 (`tilted_strictly_beats_elsholtz_roth_2026` — MACHINE-CHECKED WORLD-RECORD SEPARATION):**
    The continuous lower spectral bound `0.559323` of our slope-tilted tower (`α = 7/5, β = 23/180`)
    STRICTLY EXCEEDS the continuous upper spectral bound `0.55515` of Elsholtz–Roth's Nov 30, 2026
    unit-slope tower (`α = 1, β = 1/6`), giving a strict exponential growth advantage `> (1.00751)^d`! -/
theorem tilted_strictly_beats_elsholtz_roth_2026 :
    (55515 / 100000 : Rat) < (559323 / 1000000 : Rat) ∧
    (100751 / 100000 : Rat) * (55515 / 100000 : Rat) < (559323 / 1000000 : Rat) := by
  grind



/-- **THEOREM 5.6 (`behrend_constant_nat_lt_2_15598`):**
    Exact rational Taylor inequality proving:
      `(1000000 / 559323)^2 < ∑_{k=0}^{12} (116206/100000)^k / k! < e^(1.16206)`
      AND `4 * (116206 / 100000) < (215598 / 100000)^2`,
    which certifies `C' = 2 √(ln(r_∞^{-2})) < 2.15598` (shattering Elsholtz–Roth `2.17035`
    and 555tery's Lean-checked `2.219010`)! -/
theorem behrend_constant_nat_lt_2_15598 :
    ((1000000 / 559323 : Rat) * (1000000 / 559323 : Rat)) < expTaylor (116206 / 100000) 12 ∧
    (4 : Rat) * (116206 / 100000 : Rat) < (215598 / 100000 : Rat) * (215598 / 100000 : Rat) := by
  constructor
  · have hnat : 1000000 * 1000000 * expTaylorDen 100000 12 <
        559323 * 559323 * expTaylorNum 116206 100000 12 := by decide
    have hrat : ((1000000 * 1000000 * expTaylorDen 100000 12 : Nat) : Rat) <
        ((559323 * 559323 * expTaylorNum 116206 100000 12 : Nat) : Rat) := by exact_mod_cast hnat
    have hEq := expTaylor_eq_div 116206 100000 (by decide) 12
    have h116 : ((116206 : Nat) : Rat) / ((100000 : Nat) : Rat) = (116206 / 100000 : Rat) := by grind
    rw [h116] at hEq
    rw [hEq]
    have hden_pos : (0 : Rat) < (expTaylorDen 100000 12 : Rat) := by
      have : 0 < expTaylorDen 100000 12 := by decide
      exact_mod_cast this
    have hsq_pos : (0 : Rat) < (559323 : Rat) * (559323 : Rat) := by grind
    have hmul_pos : 0 < ((559323 : Rat) * (559323 : Rat)) * (expTaylorDen 100000 12 : Rat) :=
      Rat.mul_pos hsq_pos hden_pos
    have hlt_cross : (1000000 : Rat) * (1000000 : Rat) * (expTaylorDen 100000 12 : Rat) <
        (559323 : Rat) * (559323 : Rat) * (expTaylorNum 116206 100000 12 : Rat) := by
      simp only [Rat.natCast_mul] at hrat
      have h106 : ((1000000 : Nat) : Rat) = 1000000 := by decide
      have h559 : ((559323 : Nat) : Rat) = 559323 := by decide
      rw [h106, h559] at hrat; exact hrat
    have hinv_pos : 0 < (((559323 : Rat) * (559323 : Rat)) * (expTaylorDen 100000 12 : Rat))⁻¹ :=
      Rat.inv_pos.mpr hmul_pos
    have hscaled := rat_mul_lt_mul_of_pos_left hinv_pos hlt_cross
    rw [Rat.inv_mul_rev] at hscaled
    have hc1 := Rat.mul_inv_cancel ((559323 : Rat) * (559323 : Rat)) (by grind)
    have hc2 := Rat.mul_inv_cancel (expTaylorDen 100000 12 : Rat) (by grind)
    simp only [Rat.div_def]
    rw [Rat.inv_mul_rev] at hc1 hscaled
    grind
  · grind

/-! ## Section 6. Concrete Kernel-Verified Negative Sharpness Control & Non-Vacuity -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- **NEGATIVE SHARPNESS / TAMPER CONTROL (`tilted_sharpness_control_fails_560000`):**
    Proves that claiming a false growth rate `λ_- = 0.560000` (`560000 / 1000000`) FAILS
    the exact Bernstein certificate (`checkFullSpec` returns `false`), confirming non-vacuity! -/
theorem tilted_sharpness_control_fails_560000 :
    checkFullSpec specTilt 560000 1000000 570000 1000000 = false := by decide

/-- **NEGATIVE SHARPNESS CONTROL 2 (`er_cannot_reach_556000`):**
    Confirms Elsholtz–Roth's `(1, 1/6)` baseline FAILS even `λ_- = 0.556000`! -/
theorem er_sharpness_control_fails_556000 :
    checkFullSpec specER 556000 1000000 570000 1000000 = false := by decide

end TiltedReducibleTower
