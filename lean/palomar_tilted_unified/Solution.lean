-- SPDX-License-Identifier: Apache-2.0
import Challenge
import TiltedReducibleTower
import FrontierV022Cert

/-!
# Palomar Solution Module (`lean/palomar_tilted_unified/Solution.lean`)

Proves ALL 7 targets from zero-import `Challenge.lean`, plus bridges the full continuous
1,051-subcell Bernstein spectral enclosure `0.559323 ≤ r_∞ ≤ 0.559431` from `TiltedReducibleTower`
and the 25-state Bellman-Ford exact `k = 8` proof from `FrontierV022Cert`.
Zero `sorry`, zero `admit`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarTiltedUnified

private theorem factNat_eq : ∀ n : Nat, factNat n = TiltedReducibleTower.factNat n
  | 0 => rfl
  | n + 1 => by unfold factNat TiltedReducibleTower.factNat; rw [factNat_eq n]

private theorem expTaylor_eq (x : Rat) : ∀ n : Nat, expTaylor x n = TiltedReducibleTower.expTaylor x n
  | 0 => rfl
  | n + 1 => by unfold expTaylor TiltedReducibleTower.expTaylor; rw [expTaylor_eq x n, factNat_eq (n + 1)]

theorem countRange_eq (S : Nat → Bool) : ∀ n : Nat, countRange S n = FrontierV022Cert.countRange S n
  | 0 => rfl
  | n + 1 => by unfold countRange FrontierV022Cert.countRange; rw [countRange_eq S n]

private theorem avoids_iff {k D : Nat} {S : Nat → Bool} :
    AvoidsKAP k D S ↔ FrontierV022Cert.AvoidsKAP k D S := Iff.rfl

/-- Full continuous 1,051-subcell Bernstein spectral enclosure on ALL rationals `w ∈ [0, 3/4)`. -/
theorem solve_tilted_continuous_enclosure :
    let pref := TiltedReducibleTower.buildPref TiltedReducibleTower.specTilt
    (∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
      (559323 / 1000000 : Rat) * TiltedReducibleTower.evalBLoQ TiltedReducibleTower.specTilt w ≤
        TiltedReducibleTower.evalLLoQ TiltedReducibleTower.specTilt pref w ∧
      TiltedReducibleTower.evalLLoQ TiltedReducibleTower.specTilt pref w ≤
        (559431 / 1000000 : Rat) * TiltedReducibleTower.evalBLoQ TiltedReducibleTower.specTilt w) ∧
    (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
      (559323 / 1000000 : Rat) * TiltedReducibleTower.evalBHiQ TiltedReducibleTower.specTilt w ≤
        TiltedReducibleTower.evalLHiQ TiltedReducibleTower.specTilt pref w ∧
      TiltedReducibleTower.evalLHiQ TiltedReducibleTower.specTilt pref w ≤
        (559431 / 1000000 : Rat) * TiltedReducibleTower.evalBHiQ TiltedReducibleTower.specTilt w) ∧
    ((559323 / 1000000 : Rat) * (TiltedReducibleTower.specTilt.fi : Rat) ≤
        TiltedReducibleTower.totalVolQ TiltedReducibleTower.specTilt pref ∧
      TiltedReducibleTower.totalVolQ TiltedReducibleTower.specTilt pref ≤
        (559431 / 1000000 : Rat) * (TiltedReducibleTower.specTilt.fi : Rat)) :=
  TiltedReducibleTower.tilted_spectral_enclosure_continuous

/-- Full Elsholtz–Roth baseline continuous upper enclosure (`≤ 0.55515`). -/
theorem solve_er_continuous_upper :
    let pref := TiltedReducibleTower.buildPref TiltedReducibleTower.specER
    (∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
      TiltedReducibleTower.evalLLoQ TiltedReducibleTower.specER pref w ≤
        (55515 / 100000 : Rat) * TiltedReducibleTower.evalBLoQ TiltedReducibleTower.specER w) ∧
    (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
      TiltedReducibleTower.evalLHiQ TiltedReducibleTower.specER pref w ≤
        (55515 / 100000 : Rat) * TiltedReducibleTower.evalBHiQ TiltedReducibleTower.specER w) ∧
    (TiltedReducibleTower.totalVolQ TiltedReducibleTower.specER pref ≤
      (55515 / 100000 : Rat) * (TiltedReducibleTower.specER.fi : Rat)) :=
  TiltedReducibleTower.er_spectral_upper_continuous

/-- Solution A1: Strict world-record separation (`> 1.00751^d` per dimension). -/
theorem solve_tilted_beats_er : Target_Tilted_Beats_ER :=
  TiltedReducibleTower.tilted_strictly_beats_elsholtz_roth_2026

/-- Solution A2: World-record base-2 Behrend exponent `C < 2.58960`. -/
theorem solve_behrend_base2 : Target_Behrend_Base2_WorldRecord :=
  TiltedReducibleTower.behrend_constant_base2_lt_2_58960

/-- Solution A3: World-record natural-log Behrend exponent `C' < 2.15598`. -/
theorem solve_behrend_nat : Target_Behrend_Nat_WorldRecord := by
  unfold Target_Behrend_Nat_WorldRecord
  rw [expTaylor_eq]
  exact TiltedReducibleTower.behrend_constant_nat_lt_2_15598

/-- Solution B1: Unconditional exact `β_8(1) = 7/8`. -/
theorem solve_k8_D1_exact : Target_K8_D1_Exact := by
  refine ⟨?_, ?_⟩
  · intro S hS n
    rw [countRange_eq]
    exact FrontierV022Cert.k8_D1_upper_unconditional (avoids_iff.mp hS) n
  · refine ⟨FrontierV022Cert.word8_D1, avoids_iff.mpr FrontierV022Cert.k8_D1_lower_witness.1, ?_, FrontierV022Cert.k8_D1_lower_witness.2.2⟩
    intro m; rw [countRange_eq]; exact FrontierV022Cert.k8_D1_lower_witness.2.1 m

/-- Solution B2: Unconditional zero-gap exact `β_8(2..6) = 6/7` via 25-state Bellman-Ford certificate. -/
theorem solve_k8_D2_to_D6_exact : Target_K8_D2_to_D6_Exact := by
  refine ⟨?_, ?_⟩
  · intro S hS n
    rw [countRange_eq]
    exact FrontierV022Cert.k8_D2_upper_unconditional (avoids_iff.mp hS) n
  · refine ⟨FrontierV022Cert.word7_D6, avoids_iff.mpr FrontierV022Cert.k8_D2_to_D6_lower_witness.1, ?_, FrontierV022Cert.k8_D2_to_D6_lower_witness.2.2⟩
    intro m; rw [countRange_eq]; exact FrontierV022Cert.k8_D2_to_D6_lower_witness.2.1 m

/-- Solution B3: World-first `k = 8` period-56 (`7 × 8`) staircase lower bounds (`44/56`, `43/56`, `42/56`). -/
theorem solve_k8_period56_staircase : Target_K8_Period56_Staircase := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨FrontierV022Cert.word56 FrontierV022Cert.mask56_D7, avoids_iff.mpr FrontierV022Cert.k8_D7_witness_44_56.1, ?_⟩
    intro m; rw [countRange_eq]; exact FrontierV022Cert.k8_D7_witness_44_56.2 m
  · refine ⟨FrontierV022Cert.word56 FrontierV022Cert.mask56_D89, avoids_iff.mpr FrontierV022Cert.k8_D8_D9_witness_43_56.1, ?_⟩
    intro m; rw [countRange_eq]; exact FrontierV022Cert.k8_D8_D9_witness_43_56.2 m
  · refine ⟨FrontierV022Cert.word56 FrontierV022Cert.mask56_D10, avoids_iff.mpr FrontierV022Cert.k8_D10_to_D13_witness_42_56.1, ?_⟩
    intro m; rw [countRange_eq]; exact FrontierV022Cert.k8_D10_to_D13_witness_42_56.2 m

/-- Solution B4: Exact Q9 jump-point integer arithmetic (`N = 104, 111, 114, 121, 122`). -/
theorem solve_q9_jump_points : Target_Q9_Jump_Points :=
  FrontierV022Cert.q9_jump_points_exact_ratios

end PalomarTiltedUnified
