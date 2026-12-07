-- SPDX-License-Identifier: Apache-2.0
import Challenge
import SubKrawtchoukCapAndH3Loc
import FrontierV023Cert

/-!
# Palomar Solution Module (`lean/palomar_multispecies_chain/Solution.lean`)

Proves ALL 7 zero-import targets from `Challenge.lean` AND bridges the full universal
sub-Krawtchouk full-localizing Lasserre theorems `L_2^{loc+}(Cap(F_3^n)) ≥ 3^{n-1}` and
`L_2^{loc+}(H_3(N)) ≥ N/10` from `SubKrawtchoukCapAndH3Loc` plus the 146-state Lean-kernel
Bellman-Ford closure of `β_9(3..6) = 6/7` and `β_8(10) = 43/56` from `FrontierV023Cert`.
Zero `sorry`, zero `admit`, strictly standard Lean 4.35.0 axioms (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarMultiSpeciesChain

private theorem countRange_eq (S : Nat → Bool) : ∀ n : Nat, countRange S n = FrontierV023Cert.countRange S n
  | 0 => rfl
  | n + 1 => by unfold countRange FrontierV023Cert.countRange; rw [countRange_eq S n]

private theorem avoids_iff {k D : Nat} {S : Nat → Bool} :
    AvoidsKAP k D S ↔ FrontierV023Cert.AvoidsKAP k D S := Iff.rfl

private def expTaylorNum (p q : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => expTaylorNum p q n * (q * (n + 1)) + p ^ (n + 1)

private def expTaylorDen (q : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => expTaylorDen q n * (q * (n + 1))

private theorem expTaylorDen_eq (q : Nat) : ∀ n : Nat, expTaylorDen q n = q ^ n * factNat n
  | 0 => by simp [expTaylorDen, factNat]
  | n + 1 => by
    unfold expTaylorDen factNat
    rw [expTaylorDen_eq q n, Nat.pow_succ]; grind

private theorem expTaylor_eq_div (p q : Nat) (hq : 0 < q) :
    ∀ n : Nat, expTaylor ((p : Rat) / (q : Rat)) n =
      (expTaylorNum p q n : Rat) / (expTaylorDen q n : Rat)
  | 0 => by simp [expTaylor, expTaylorNum, expTaylorDen]; grind
  | n + 1 => by
    unfold expTaylor expTaylorNum expTaylorDen
    rw [expTaylor_eq_div p q hq n]
    have hpow : ((p : Rat) / (q : Rat)) ^ (n + 1) =
        ((p ^ (n + 1) : Nat) : Rat) / ((q ^ (n + 1) : Nat) : Rat) := by
      have aux : ∀ k : Nat, ((p : Rat) / (q : Rat)) ^ k =
          ((p ^ k : Nat) : Rat) / ((q ^ k : Nat) : Rat) := by
        intro k; induction k with
        | zero => simp only [Rat.pow_zero, Nat.pow_zero]; grind
        | succ m ih =>
          rw [Rat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_mul]
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
      exact aux (n + 1)
    rw [hpow]
    have hden_eq : q ^ (n + 1) * factNat (n + 1) = expTaylorDen q n * (q * (n + 1)) := by
      have := expTaylorDen_eq q (n + 1); unfold expTaylorDen at this; exact this.symm
    have hq_pos : (0 : Rat) < (q : Rat) := by exact_mod_cast hq
    have hd_pos : 0 < expTaylorDen q n := by
      rw [expTaylorDen_eq]; exact Nat.mul_pos (Nat.pow_pos hq) (by
        have hf : ∀ m, 0 < factNat m := fun m => by
          induction m with | zero => decide | succ j ih => unfold factNat; exact Nat.mul_pos (Nat.succ_pos j) ih
        exact hf n)
    have hdp : (0 : Rat) < (expTaylorDen q n : Rat) := by exact_mod_cast hd_pos
    have hqn_pos : (0 : Rat) < ((q * (n + 1) : Nat) : Rat) := by
      exact_mod_cast (Nat.mul_pos hq (Nat.succ_pos n))
    have hc1 : (expTaylorDen q n : Rat) * (expTaylorDen q n : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (by intro h0; rw [h0] at hdp; exact Rat.lt_irrefl hdp)
    have hc2 : ((q * (n + 1) : Nat) : Rat) * ((q * (n + 1) : Nat) : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (by intro h0; rw [h0] at hqn_pos; exact Rat.lt_irrefl hqn_pos)
    have hcast : ((q ^ (n + 1) : Nat) : Rat) * ((factNat (n + 1) : Nat) : Rat) =
        (expTaylorDen q n : Rat) * ((q * (n + 1) : Nat) : Rat) := by
      have := congrArg (fun m : Nat => (m : Rat)) hden_eq
      simpa [Rat.natCast_mul] using this
    simp only [Rat.natCast_add, Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
    have hinv : ((q ^ (n + 1) : Nat) : Rat)⁻¹ * ((factNat (n + 1) : Nat) : Rat)⁻¹ =
        ((expTaylorDen q n : Rat) * ((q * (n + 1) : Nat) : Rat))⁻¹ := by
      rw [← Rat.inv_mul_rev, Rat.mul_comm ((factNat (n + 1) : Nat) : Rat), hcast]
    rw [Rat.inv_mul_rev]
    grind

private theorem rat_div_lt_iff {a b c : Rat} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have hm : (a / b) * b < c * b := by
      have hsub : 0 < (c - a / b) * b := Rat.mul_pos (by grind) hb
      grind
    have hbc : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by intro h0; rw [h0] at hb; exact Rat.lt_irrefl hb)
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ b, hbc, Rat.mul_one] at hm; exact hm
  · intro h
    have hbi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
    have hm : a * b⁻¹ < (c * b) * b⁻¹ := by
      have hsub : 0 < (c * b - a) * b⁻¹ := Rat.mul_pos (by grind) hbi
      grind
    have hbc : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by intro h0; rw [h0] at hb; exact Rat.lt_irrefl hb)
    rw [Rat.mul_assoc, hbc, Rat.mul_one] at hm; rw [Rat.div_def]; exact hm

theorem solve_A1_beats_v022_and_er : Target_3Species_Beats_V022_And_ER := by
  unfold Target_3Species_Beats_V022_And_ER; grind

theorem solve_A2_behrend_nat : Target_3Species_Behrend_Nat := by
  unfold Target_3Species_Behrend_Nat
  constructor
  · have hnat : 1000000 * 1000000 * expTaylorDen 1000000 14 <
        559472 * 559472 * expTaylorNum 1161525 1000000 14 := by decide
    have hEq := expTaylor_eq_div 1161525 1000000 (by decide) 14
    have h116 : ((1161525 : Nat) : Rat) / ((1000000 : Nat) : Rat) = (1161525 / 1000000 : Rat) := by grind
    rw [h116] at hEq; rw [hEq]
    have hden_pos : (0 : Rat) < (expTaylorDen 1000000 14 : Rat) := by
      exact_mod_cast (by decide : 0 < expTaylorDen 1000000 14)
    have hsq_pos : (0 : Rat) < (559472 : Rat) * (559472 : Rat) := by grind
    have hrat : ((1000000 * 1000000 * expTaylorDen 1000000 14 : Nat) : Rat) <
        ((559472 * 559472 * expTaylorNum 1161525 1000000 14 : Nat) : Rat) := by exact_mod_cast hnat
    have h106 : ((1000000 : Nat) : Rat) = 1000000 := by decide
    have h559 : ((559472 : Nat) : Rat) = 559472 := by decide
    simp only [Rat.natCast_mul, h106, h559] at hrat
    have hm := Rat.mul_pos hsq_pos hden_pos
    have hdiv : ((1000000 : Rat) * 1000000 * (expTaylorDen 1000000 14 : Rat)) /
        (((559472 : Rat) * 559472) * (expTaylorDen 1000000 14 : Rat)) <
        ((559472 : Rat) * 559472 * (expTaylorNum 1161525 1000000 14 : Rat)) /
        (((559472 : Rat) * 559472) * (expTaylorDen 1000000 14 : Rat)) := by
      have hi : 0 < (((559472 : Rat) * 559472) * (expTaylorDen 1000000 14 : Rat))⁻¹ := Rat.inv_pos.mpr hm
      have hsub : 0 < ((559472 : Rat) * 559472 * (expTaylorNum 1161525 1000000 14 : Rat) -
          (1000000 : Rat) * 1000000 * (expTaylorDen 1000000 14 : Rat)) *
          (((559472 : Rat) * 559472) * (expTaylorDen 1000000 14 : Rat))⁻¹ := Rat.mul_pos (by grind) hi
      rw [Rat.div_def, Rat.div_def]; grind
    have hc1 := Rat.mul_inv_cancel ((559472 : Rat) * 559472) (by grind)
    have hc2 := Rat.mul_inv_cancel (expTaylorDen 1000000 14 : Rat) (by intro h0; rw [h0] at hden_pos; exact Rat.lt_irrefl hden_pos)
    simp only [Rat.div_def] at hdiv ⊢
    rw [Rat.inv_mul_rev] at hdiv hc1; grind
  · grind

theorem solve_A3_behrend_base2 : Target_3Species_Behrend_Base2 := by
  unfold Target_3Species_Behrend_Base2
  constructor
  · have hnat : expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) <
        2 * (expTaylorDen 1000000 12 * (1000000 * 13)) := by decide
    have hEq := expTaylor_eq_div 693147 1000000 (by decide) 12
    have h693 : ((693147 : Nat) : Rat) / ((1000000 : Nat) : Rat) = (693147 / 1000000 : Rat) := by grind
    rw [h693] at hEq; rw [hEq]
    have hpow13 : (693147 / 1000000 : Rat) ^ 13 =
        ((693147 ^ 13 : Nat) : Rat) / ((1000000 ^ 13 : Nat) : Rat) := by
      have aux : ∀ k : Nat, ((693147 : Rat) / (1000000 : Rat)) ^ k =
          ((693147 ^ k : Nat) : Rat) / ((1000000 ^ k : Nat) : Rat) := by
        intro k; induction k with
        | zero => simp only [Rat.pow_zero, Nat.pow_zero]; grind
        | succ m ih =>
          rw [Rat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_mul]
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
      simpa using aux 13
    rw [hpow13]
    have hden13_nat : 1000000 ^ 13 * factNat 13 = expTaylorDen 1000000 12 * (1000000 * 13) := by decide
    have hden12_pos : (0 : Rat) < (expTaylorDen 1000000 12 : Rat) := by
      exact_mod_cast (by decide : 0 < expTaylorDen 1000000 12)
    have hden_tot_pos : (0 : Rat) < ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) := by
      exact_mod_cast (by decide : 0 < expTaylorDen 1000000 12 * (1000000 * 13))
    have hrat : ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) <
        ((2 * (expTaylorDen 1000000 12 * (1000000 * 13)) : Nat) : Rat) := by exact_mod_cast hnat
    have htwo : ((2 : Nat) : Rat) = 2 := by decide
    have hdiv : ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) /
        ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) < 2 := by
      rw [rat_div_lt_iff hden_tot_pos]; simpa [Rat.natCast_mul, htwo] using hrat
    have hc1 := Rat.mul_inv_cancel (expTaylorDen 1000000 12 : Rat) (by intro h0; rw [h0] at hden12_pos; exact Rat.lt_irrefl hden12_pos)
    have hm13_pos : (0 : Rat) < ((1000000 * 13 : Nat) : Rat) := by exact_mod_cast (by decide : 0 < 1000000 * 13)
    have hc2 := Rat.mul_inv_cancel ((1000000 * 13 : Nat) : Rat) (by intro h0; rw [h0] at hm13_pos; exact Rat.lt_irrefl hm13_pos)
    have h13eq : ((1000000 ^ 13 : Nat) : Rat) * ((factNat 13 : Nat) : Rat) =
        (expTaylorDen 1000000 12 : Rat) * ((1000000 * 13 : Nat) : Rat) := by
      simpa [Rat.natCast_mul] using congrArg (fun n : Nat => (n : Rat)) hden13_nat
    have hcomb : (expTaylorNum 693147 1000000 12 : Rat) / (expTaylorDen 1000000 12 : Rat) +
        2 * (((693147 ^ 13 : Nat) : Rat) / ((1000000 ^ 13 : Nat) : Rat)) / ((factNat 13 : Nat) : Rat) =
        ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) /
        ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) := by
      simp only [Rat.natCast_add, Rat.natCast_mul, htwo]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
      have hinv : ((1000000 ^ 13 : Nat) : Rat)⁻¹ * ((factNat 13 : Nat) : Rat)⁻¹ =
          ((expTaylorDen 1000000 12 : Rat) * ((1000000 * 13 : Nat) : Rat))⁻¹ := by
        rw [← Rat.inv_mul_rev, Rat.mul_comm ((factNat 13 : Nat) : Rat), h13eq]
      rw [Rat.inv_mul_rev]
      have hre : 2 * (((693147 ^ 13 : Nat) : Rat) * ((1000000 ^ 13 : Nat) : Rat)⁻¹) * ((factNat 13 : Nat) : Rat)⁻¹ =
          2 * ((693147 ^ 13 : Nat) : Rat) * (((1000000 ^ 13 : Nat) : Rat)⁻¹ * ((factNat 13 : Nat) : Rat)⁻¹) := by grind
      rw [hre, hinv, Rat.inv_mul_rev]; grind
    rw [hcomb]; exact hdiv
  · grind

theorem solve_B1_prime_square_collapse : Target_PrimeSquare_Collapse :=
  fun _ hp => FrontierV023Cert.prime_square_period_fails_at_p hp

/-- Sub-Krawtchouk Order-2 Cap(F_3^n) & H_3(N) full-localizing Lasserre barriers (`k = 3 < 2t = 4`). -/
theorem solve_B2_subkrawtchouk_cap_and_h3 :
    (∀ n : Nat, ∃ (D : Int) (mu : Lasserre2Cert.Supp4 → Int),
      SubKrawtchoukCapAndH3Loc.FeasibleL2LocF3 n D mu ∧
      (∀ S : Lasserre2Cert.Supp4, 0 ≤ mu S) ∧
      3 * Lasserre2Cert.sumObj (3 ^ n) mu = ((3 ^ n : Nat) : Int) * D) ∧
    (∀ N : Nat, ∃ (D : Nat) (mu : Lasserre2Cert.Supp4 → Int),
      SubKrawtchoukCapAndH3Loc.FeasibleL2LocH3 N D mu ∧
      (∀ S : Lasserre2Cert.Supp4, 0 ≤ mu S) ∧
      10 * Lasserre2Cert.sumObj N mu = (N : Int) * (D : Int)) :=
  ⟨SubKrawtchoukCapAndH3Loc.lasserre2_capset_loc_barrier_all_n,
   SubKrawtchoukCapAndH3Loc.lasserre2_H3_loc_barrier_tenth_all_N⟩

theorem solve_C1_k9_D1_D2_exact : Target_K9_D1_D2_Exact := by
  refine ⟨fun S hS n => ?_, ⟨FrontierV023Cert.word9_D12, ?_, ?_, ?_⟩⟩
  · rw [countRange_eq]; exact FrontierV023Cert.k9_D1_upper_unconditional (avoids_iff.mp hS) n
  · exact avoids_iff.mpr FrontierV023Cert.k9_D1_D2_lower_witness.1
  · intro m; rw [countRange_eq]; exact FrontierV023Cert.k9_D1_D2_lower_witness.2.1 m
  · exact FrontierV023Cert.k9_D1_D2_lower_witness.2.2

theorem solve_C2_k9_D3_to_D6_exact : Target_K9_D3_to_D6_Exact :=
  ⟨fun S hS n => by
      rw [countRange_eq]; exact FrontierV023Cert.k9_D3_upper_unconditional (avoids_iff.mp hS) n,
   ⟨FrontierV023Cert.word7_k9,
    avoids_iff.mpr FrontierV023Cert.k9_D3_to_D6_lower_witness.1,
    fun m => by rw [countRange_eq]; exact FrontierV023Cert.k9_D3_to_D6_lower_witness.2.1 m,
    FrontierV023Cert.k9_D3_to_D6_lower_witness.2.2⟩⟩

theorem solve_C3_k9_and_k8_d10 : Target_K9_And_K8_D10_Witnesses :=
  ⟨⟨FrontierV023Cert.wordModP 27 FrontierV023Cert.mask27_k9_D78,
    avoids_iff.mpr FrontierV023Cert.k9_D7_D8_witness_22_27.1,
    fun m => by rw [countRange_eq]; exact FrontierV023Cert.k9_D7_D8_witness_22_27.2.1 m⟩,
   ⟨FrontierV023Cert.wordModP 56 FrontierV023Cert.mask56_k8_D10,
    avoids_iff.mpr FrontierV023Cert.k8_D10_witness_43_56.1,
    fun m => by rw [countRange_eq]; exact FrontierV023Cert.k8_D10_witness_43_56.2.1 m⟩⟩

end PalomarMultiSpeciesChain
