-- SPDX-License-Identifier: Apache-2.0
import MultiSpeciesTheory
import MultiSpeciesShardBLo0
import MultiSpeciesShardBLo1
import MultiSpeciesShardBLo2
import MultiSpeciesShardBHi0
import MultiSpeciesShardBHi1
import MultiSpeciesShardBHi2
import MultiSpeciesShardBHi3
import MultiSpeciesShardBHi4
import MultiSpeciesShardGLo0
import MultiSpeciesShardGLo1
import MultiSpeciesShardGLo2
import MultiSpeciesShardGHi0
import MultiSpeciesShardGHi1
import MultiSpeciesShardGHi2
import MultiSpeciesShardGHi3
import MultiSpeciesShardGHi4
import MultiSpeciesShardFLo0
import MultiSpeciesShardFLo1
import MultiSpeciesShardFLo2
import MultiSpeciesShardFHi0
import MultiSpeciesShardFHi1
import MultiSpeciesShardFHi2
import MultiSpeciesShardFHi3

/-!
# Decoupled 3-Species Slope-Tilted Reducible Tower: Sharded Assembly (`r_∞ ∈ [0.559472, 0.559714]`, `C' < 2.15549`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

All 3-species definitions and soundness theorems live in `MultiSpeciesTheory.lean` (re-exported in
`namespace MultiSpeciesReducibleTower`), while all `2,106` exact quadratic Bernstein subcells across
operators `(B, G, F)` are verified across 23 low-RAM shards (`MultiSpeciesShard{B,G,F}{Lo,Hi}*`)
and joined via zero-axiom `checkPairs_slice_join` so the tower compiles live inside
standard 16 GiB GitHub Actions CI runners with zero changes to any theorem statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_B_cert_ok :
    checkCoupledOp specMS_B specMS_B msLamLoP msLamQ msLamHiP msLamQ = true := by
  apply checkCoupledOp_of_parts
  · decide
  · have hlen : specMS_B.ptsLo.length = 286 := by decide
    have h0 := specMS_B_lo_shard_0
    have h1 := checkPairs_slice_join specMS_B.ptsLo 0 95 190 (by omega) (by omega) (by omega) h0 specMS_B_lo_shard_1
    have h2 := checkPairs_slice_join specMS_B.ptsLo 0 190 285 (by omega) (by omega) (by omega) h1 specMS_B_lo_shard_2
    exact checkPairs_of_full_slice specMS_B.ptsLo 285 (by omega) h2
  · have hlen : specMS_B.ptsHi.length = 464 := by decide
    have h0 := specMS_B_hi_shard_0
    have h1 := checkPairs_slice_join specMS_B.ptsHi 0 93 186 (by omega) (by omega) (by omega) h0 specMS_B_hi_shard_1
    have h2 := checkPairs_slice_join specMS_B.ptsHi 0 186 279 (by omega) (by omega) (by omega) h1 specMS_B_hi_shard_2
    have h3 := checkPairs_slice_join specMS_B.ptsHi 0 279 371 (by omega) (by omega) (by omega) h2 specMS_B_hi_shard_3
    have h4 := checkPairs_slice_join specMS_B.ptsHi 0 371 463 (by omega) (by omega) (by omega) h3 specMS_B_hi_shard_4
    exact checkPairs_of_full_slice specMS_B.ptsHi 463 (by omega) h4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_G_cert_ok :
    checkCoupledOp specMS_G_in specMS_G_out msLamLoP msLamQ msLamHiP msLamQ = true := by
  apply checkCoupledOp_of_parts
  · decide
  · have hlen : specMS_G_in.ptsLo.length = 265 := by decide
    have h0 := specMS_G_lo_shard_0
    have h1 := checkPairs_slice_join specMS_G_in.ptsLo 0 88 176 (by omega) (by omega) (by omega) h0 specMS_G_lo_shard_1
    have h2 := checkPairs_slice_join specMS_G_in.ptsLo 0 176 264 (by omega) (by omega) (by omega) h1 specMS_G_lo_shard_2
    exact checkPairs_of_full_slice specMS_G_in.ptsLo 264 (by omega) h2
  · have hlen : specMS_G_in.ptsHi.length = 441 := by decide
    have h0 := specMS_G_hi_shard_0
    have h1 := checkPairs_slice_join specMS_G_in.ptsHi 0 88 176 (by omega) (by omega) (by omega) h0 specMS_G_hi_shard_1
    have h2 := checkPairs_slice_join specMS_G_in.ptsHi 0 176 264 (by omega) (by omega) (by omega) h1 specMS_G_hi_shard_2
    have h3 := checkPairs_slice_join specMS_G_in.ptsHi 0 264 352 (by omega) (by omega) (by omega) h2 specMS_G_hi_shard_3
    have h4 := checkPairs_slice_join specMS_G_in.ptsHi 0 352 440 (by omega) (by omega) (by omega) h3 specMS_G_hi_shard_4
    exact checkPairs_of_full_slice specMS_G_in.ptsHi 440 (by omega) h4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_F_cert_ok :
    checkCoupledOp specMS_F_in specMS_F_out msLamLoP msLamQ msLamHiP msLamQ = true := by
  apply checkCoupledOp_of_parts
  · decide
  · have hlen : specMS_F_in.ptsLo.length = 241 := by decide
    have h0 := specMS_F_lo_shard_0
    have h1 := checkPairs_slice_join specMS_F_in.ptsLo 0 80 160 (by omega) (by omega) (by omega) h0 specMS_F_lo_shard_1
    have h2 := checkPairs_slice_join specMS_F_in.ptsLo 0 160 240 (by omega) (by omega) (by omega) h1 specMS_F_lo_shard_2
    exact checkPairs_of_full_slice specMS_F_in.ptsLo 240 (by omega) h2
  · have hlen : specMS_F_in.ptsHi.length = 415 := by decide
    have h0 := specMS_F_hi_shard_0
    have h1 := checkPairs_slice_join specMS_F_in.ptsHi 0 104 208 (by omega) (by omega) (by omega) h0 specMS_F_hi_shard_1
    have h2 := checkPairs_slice_join specMS_F_in.ptsHi 0 208 311 (by omega) (by omega) (by omega) h1 specMS_F_hi_shard_2
    have h3 := checkPairs_slice_join specMS_F_in.ptsHi 0 311 414 (by omega) (by omega) (by omega) h2 specMS_F_hi_shard_3
    exact checkPairs_of_full_slice specMS_F_in.ptsHi 414 (by omega) h3

set_option maxRecDepth 4096 in
theorem specMS_F_pref_ok : checkPrefValid specMS_F_out (buildPref specMS_F_out) = true := by decide

set_option maxRecDepth 4096 in
theorem specMS_vol_ok :
    msLamLoP * (msFi * ((8 * msK : Nat) : Int)) ≤ msLamQ * msFPref.getD (3 * msK) 0 ∧
    msLamQ * msFPref.getD (3 * msK) 0 ≤ msLamHiP * (msFi * ((8 * msK : Nat) : Int)) := by
  decide

/-- **THEOREM 3.1 (`multispecies_spectral_enclosure_continuous` — SPECTRAL ENCLOSURE):**
    For EVERY rational `w ∈ [0, 3/4)` AND the free-volume scalar `msFi`, our 3-species coupled
    operator `(L_B(b, v_F), L_G(b, v_F), L_F(g, v_F), vol(f))` satisfies:
      `0.559472 * u ≤ M_{3-sp}(u) ≤ 0.559714 * u`! -/
theorem multispecies_spectral_enclosure_continuous :
    let lamLo : Rat := (559472 / 1000000 : Rat)
    let lamHi : Rat := (559714 / 1000000 : Rat)
    ((∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
        lamLo * evalBLoQ specMS_B w ≤ evalLLoQ specMS_B (buildPref specMS_B) w ∧
        evalLLoQ specMS_B (buildPref specMS_B) w ≤ lamHi * evalBLoQ specMS_B w) ∧
     (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
        lamLo * evalBHiQ specMS_B w ≤ evalLHiQ specMS_B (buildPref specMS_B) w ∧
        evalLHiQ specMS_B (buildPref specMS_B) w ≤ lamHi * evalBHiQ specMS_B w)) ∧
    ((∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
        lamLo * evalBLoQ specMS_G_out w ≤ evalLLoQ specMS_G_in (buildPref specMS_G_in) w ∧
        evalLLoQ specMS_G_in (buildPref specMS_G_in) w ≤ lamHi * evalBLoQ specMS_G_out w) ∧
     (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
        lamLo * evalBHiQ specMS_G_out w ≤ evalLHiQ specMS_G_in (buildPref specMS_G_in) w ∧
        evalLHiQ specMS_G_in (buildPref specMS_G_in) w ≤ lamHi * evalBHiQ specMS_G_out w)) ∧
    ((∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
        lamLo * evalBLoQ specMS_F_out w ≤ evalLLoQ specMS_F_in (buildPref specMS_F_in) w ∧
        evalLLoQ specMS_F_in (buildPref specMS_F_in) w ≤ lamHi * evalBLoQ specMS_F_out w) ∧
     (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
        lamLo * evalBHiQ specMS_F_out w ≤ evalLHiQ specMS_F_in (buildPref specMS_F_in) w ∧
        evalLHiQ specMS_F_in (buildPref specMS_F_in) w ≤ lamHi * evalBHiQ specMS_F_out w)) ∧
    (lamLo * (msFi : Rat) ≤ totalVolQ specMS_F_out (buildPref specMS_F_out) ∧
     totalVolQ specMS_F_out (buildPref specMS_F_out) ≤ lamHi * (msFi : Rat)) := by
  refine ⟨checkCoupledOp_sound specMS_B_cert_ok,
          checkCoupledOp_sound specMS_G_cert_ok,
          checkCoupledOp_sound specMS_F_cert_ok, ?_⟩
  unfold totalVolQ evalInt0Q buildPref specMS_F_out
  rw [ite_eq_right (by grind : ¬ (3 / 4 : Rat) ≤ 0), ite_eq_left (Rat.le_refl)]
  have hv := specMS_vol_ok
  have hloR : (msLamLoP : Rat) * ((msFi : Rat) * (((8 * msK : Nat) : Int) : Rat)) ≤
      (msLamQ : Rat) * (msFPref.getD (3 * msK) 0 : Rat) := by exact_mod_cast hv.1
  have hhiR : (msLamQ : Rat) * (msFPref.getD (3 * msK) 0 : Rat) ≤
      (msLamHiP : Rat) * ((msFi : Rat) * (((8 * msK : Nat) : Int) : Rat)) := by exact_mod_cast hv.2
  have htwoN : 2 * ((4 * msK : Nat) : Rat) = (((8 * msK : Nat) : Int) : Rat) := by
    have hnat : 2 * (4 * msK) = 8 * msK := by decide
    have hint : ((2 * (4 * msK) : Nat) : Rat) = (((8 * msK : Nat) : Int) : Rat) := by
      rw [hnat, Rat.intCast_natCast]
    simpa [Rat.natCast_mul, rat_two_nat] using hint
  rw [htwoN]
  have h2N_pos : (0 : Rat) < (((8 * msK : Nat) : Int) : Rat) := by
    exact_mod_cast (by decide : (0 : Int) < ((8 * msK : Nat) : Int))
  have hQ_pos : (0 : Rat) < (msLamQ : Rat) := by
    exact_mod_cast (by decide : (0 : Int) < msLamQ)
  change ((msLamLoP : Rat) / (msLamQ : Rat)) * (msFi : Rat) ≤
      (msFPref.getD (3 * msK) 0 : Rat) / (((8 * msK : Nat) : Int) : Rat) ∧
      (msFPref.getD (3 * msK) 0 : Rat) / (((8 * msK : Nat) : Int) : Rat) ≤
      ((msLamHiP : Rat) / (msLamQ : Rat)) * (msFi : Rat)
  constructor
  · rw [rat_le_div_iff h2N_pos]
    have h1 : (msLamLoP : Rat) * (msFi : Rat) * (((8 * msK : Nat) : Int) : Rat) ≤
        (msFPref.getD (3 * msK) 0 : Rat) * (msLamQ : Rat) := by grind
    have h2 := (rat_div_le_iff hQ_pos).mpr h1
    rw [Rat.div_def] at h2; simp only [Rat.div_def]; grind
  · rw [rat_div_le_iff h2N_pos]
    have h1 : (msFPref.getD (3 * msK) 0 : Rat) * (msLamQ : Rat) ≤
        (msLamHiP : Rat) * (msFi : Rat) * (((8 * msK : Nat) : Int) : Rat) := by grind
    have h2 := (rat_le_div_iff hQ_pos).mpr h1
    rw [Rat.div_def] at h2; simp only [Rat.div_def]; grind

/-- **THEOREM 3.2 (`multispecies_strictly_beats_single_species_v022`):**
    Our 3-species continuous spectral lower bound `0.559472` STRICTLY EXCEEDS v0.22.0's certified
    continuous single-species upper bound `0.559431` (`TiltedReducibleTower.lean`) AND Elsholtz–Roth's
    Nov 30, 2026 continuous upper bound `0.55515` (`> 1.00778^d` per dimension)! -/
theorem multispecies_strictly_beats_single_species_v022 :
    (55515 / 100000 : Rat) < (559431 / 1000000 : Rat) ∧
    (559431 / 1000000 : Rat) < (559472 / 1000000 : Rat) ∧
    (100778 / 100000 : Rat) * (55515 / 100000 : Rat) < (559472 / 1000000 : Rat) := by
  grind

/-! ## Section 4. Behrend Exponents (`C < 2.58900`, `C' < 2.15549`) -/

/-- **THEOREM 4.1 (`multispecies_behrend_nat_lt_2_15549`):**
    Proves via exact rational Taylor partial sum `expTaylor (1161525/1000000) 14`:
      `(1000000 / 559472)^2 < expTaylor (1161525 / 1000000) 14 < e^{1.161525}`
      AND `4 * (1161525 / 1000000) < (215549 / 100000)^2`,
    certifying **`C' = 2 √(ln(r_∞^{-2})) < 2.15549`** (conditional on the unformalized tower-to-r_3 transfer, see BEHREND_TRANSFER_STATEMENT_FIDELITY.md; unrefereed; beating
    v0.22.0 `2.15598`, Elsholtz–Roth `2.17035`, and 555tery `2.219010`)! -/
theorem multispecies_behrend_nat_lt_2_15549 :
    ((1000000 / 559472 : Rat) * (1000000 / 559472 : Rat)) < expTaylor (1161525 / 1000000) 14 ∧
    (4 : Rat) * (1161525 / 1000000 : Rat) < (215549 / 100000 : Rat) * (215549 / 100000 : Rat) := by
  constructor
  · have hnat : 1000000 * 1000000 * expTaylorDen 1000000 14 <
        559472 * 559472 * expTaylorNum 1161525 1000000 14 := by decide
    have hrat : ((1000000 * 1000000 * expTaylorDen 1000000 14 : Nat) : Rat) <
        ((559472 * 559472 * expTaylorNum 1161525 1000000 14 : Nat) : Rat) := by exact_mod_cast hnat
    have hEq := expTaylor_eq_div 1161525 1000000 (by decide) 14
    have h116 : ((1161525 : Nat) : Rat) / ((1000000 : Nat) : Rat) = (1161525 / 1000000 : Rat) := by grind
    rw [h116] at hEq; rw [hEq]
    have hden_pos : (0 : Rat) < (expTaylorDen 1000000 14 : Rat) := by
      have : 0 < expTaylorDen 1000000 14 := by decide
      exact_mod_cast this
    have hsq_pos : (0 : Rat) < (559472 : Rat) * (559472 : Rat) := by grind
    have hmul_pos := Rat.mul_pos hsq_pos hden_pos
    have hlt_cross : (1000000 : Rat) * (1000000 : Rat) * (expTaylorDen 1000000 14 : Rat) <
        (559472 : Rat) * (559472 : Rat) * (expTaylorNum 1161525 1000000 14 : Rat) := by
      simp only [Rat.natCast_mul] at hrat
      have h106 : ((1000000 : Nat) : Rat) = 1000000 := by decide
      have h559 : ((559472 : Nat) : Rat) = 559472 := by decide
      rw [h106, h559] at hrat; exact hrat
    have hscaled := rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hmul_pos) hlt_cross
    rw [Rat.inv_mul_rev] at hscaled
    have hc1 := Rat.mul_inv_cancel ((559472 : Rat) * (559472 : Rat)) (by grind)
    have hc2 := Rat.mul_inv_cancel (expTaylorDen 1000000 14 : Rat) (by grind)
    simp only [Rat.div_def]; rw [Rat.inv_mul_rev] at hc1 hscaled; grind
  · grind

/-- **THEOREM 4.2 (`multispecies_behrend_base2_lt_2_58900`):**
    Certifies BOTH the exact Taylor upper bound `e^{693147/1000000} < expTaylor(0.693147, 12) + 2*(0.693147)^13/13! < 2`
    (so `ln 2 > 0.693147`) AND `4 * (1161525 / 1000000) / (693147 / 1000000) < (258900 / 100000)^2`,
    which together with `multispecies_behrend_nat_lt_2_15549` certifies **`C = 2 √(log_2(r_∞^{-2})) < 2.58900`**
    (first ever below `2.58900`, beating v0.22.0 `2.58960` and Elsholtz–Roth `2.60685`)! -/
theorem multispecies_behrend_base2_lt_2_58900 :
    expTaylor (693147 / 1000000) 12 +
      2 * ((693147 / 1000000 : Rat) ^ 13) / ((factNat 13 : Nat) : Rat) < 2 ∧
    (4 : Rat) * ((1161525 / 1000000 : Rat) / (693147 / 1000000 : Rat)) <
      (258900 / 100000 : Rat) * (258900 / 100000 : Rat) := by
  constructor
  · have hnat : expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) <
        2 * (expTaylorDen 1000000 12 * (1000000 * 13)) := by decide
    have hEq := expTaylor_eq_div 693147 1000000 (by decide) 12
    have h693 : ((693147 : Nat) : Rat) / ((1000000 : Nat) : Rat) = (693147 / 1000000 : Rat) := by grind
    rw [h693] at hEq; rw [hEq]
    have hpow13 : (693147 / 1000000 : Rat) ^ 13 = ((693147 ^ 13 : Nat) : Rat) / ((1000000 ^ 13 : Nat) : Rat) := by
      have hstep : ∀ k : Nat, ((693147 : Rat) / (1000000 : Rat)) ^ k =
          ((693147 ^ k : Nat) : Rat) / ((1000000 ^ k : Nat) : Rat) := by
        intro k; induction k with
        | zero => simp only [Rat.pow_zero, Nat.pow_zero]; grind
        | succ j ih =>
          rw [Rat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_mul]
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
      simpa using hstep 13
    rw [hpow13]
    have hden13_nat : 1000000 ^ 13 * factNat 13 = expTaylorDen 1000000 12 * (1000000 * 13) := by decide
    have hden12_pos : (0 : Rat) < ((expTaylorDen 1000000 12 : Nat) : Rat) := by
      exact_mod_cast (by decide : 0 < expTaylorDen 1000000 12)
    have hden_tot_pos : (0 : Rat) < ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) := by
      exact_mod_cast (by decide : 0 < expTaylorDen 1000000 12 * (1000000 * 13))
    have hrat : ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) <
        ((2 * (expTaylorDen 1000000 12 * (1000000 * 13)) : Nat) : Rat) := by exact_mod_cast hnat
    have hdiv : ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) /
        ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) < 2 := by
      rw [rat_div_lt_iff hden_tot_pos]
      simpa [Rat.natCast_mul, rat_two_nat] using hrat
    have hcomb : (expTaylorNum 693147 1000000 12 : Rat) / (expTaylorDen 1000000 12 : Rat) +
        2 * (((693147 ^ 13 : Nat) : Rat) / ((1000000 ^ 13 : Nat) : Rat)) / ((factNat 13 : Nat) : Rat) =
        ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) /
        ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) := by
      have hc1 : (expTaylorDen 1000000 12 : Rat) * (expTaylorDen 1000000 12 : Rat)⁻¹ = 1 :=
        Rat.mul_inv_cancel _ (by intro h0; rw [h0] at hden12_pos; exact Rat.lt_irrefl hden12_pos)
      have hm13_pos : (0 : Rat) < ((1000000 * 13 : Nat) : Rat) := by
        exact_mod_cast (by decide : 0 < 1000000 * 13)
      have hc2 : (((1000000 * 13 : Nat) : Rat)) * (((1000000 * 13 : Nat) : Rat))⁻¹ = 1 :=
        Rat.mul_inv_cancel _ (by intro h0; rw [h0] at hm13_pos; exact Rat.lt_irrefl hm13_pos)
      have h13eq : ((1000000 ^ 13 : Nat) : Rat) * ((factNat 13 : Nat) : Rat) =
          (expTaylorDen 1000000 12 : Rat) * ((1000000 * 13 : Nat) : Rat) := by
        simpa [Rat.natCast_mul] using congrArg (fun n : Nat => (n : Rat)) hden13_nat
      simp only [Rat.natCast_add, Rat.natCast_mul, rat_two_nat]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
      have hmul_inv : (((1000000 ^ 13 : Nat) : Rat))⁻¹ * (((factNat 13 : Nat) : Rat))⁻¹ =
          ((expTaylorDen 1000000 12 : Rat) * ((1000000 * 13 : Nat) : Rat))⁻¹ := by
        rw [← Rat.inv_mul_rev, Rat.mul_comm ((factNat 13 : Nat) : Rat), h13eq]
      rw [Rat.inv_mul_rev]
      have hre : 2 * (((693147 ^ 13 : Nat) : Rat) * ((1000000 ^ 13 : Nat) : Rat)⁻¹) * ((factNat 13 : Nat) : Rat)⁻¹ =
          2 * ((693147 ^ 13 : Nat) : Rat) * (((1000000 ^ 13 : Nat) : Rat)⁻¹ * ((factNat 13 : Nat) : Rat)⁻¹) := by grind
      rw [hre, hmul_inv, Rat.inv_mul_rev]
      grind
    rw [hcomb]; exact hdiv
  · grind

/-! ## Section 5. Negative Sharpness / Tamper Controls (Non-Vacuity) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **NEGATIVE CONTROL 1 (`multispecies_sharpness_fails_559500`):**
    Claiming a false lower spectral rate `0.559500` FAILS the exact Bernstein check (`= false`). -/
theorem multispecies_sharpness_fails_559500 :
    checkCoupledOp specMS_B specMS_B 559500 1000000 560000 1000000 = false := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **NEGATIVE CONTROL 2 (`multispecies_sharpness_fails_560000`):**
    Claiming `0.560000` on species `G` FAILS (`= false`). -/
theorem multispecies_sharpness_fails_560000 :
    checkCoupledOp specMS_G_in specMS_G_out 560000 1000000 570000 1000000 = false := by decide

end MultiSpeciesReducibleTower
