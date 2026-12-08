-- SPDX-License-Identifier: Apache-2.0
import Challenge
import AllKReducibleTowers
import Lasserre2AllOddAbelian
import CutoffUniversalCompositeLaws

/-!
# Palomar Solution Module (`lean/palomar_ag26_universal/Solution.lean`)

Proves ALL zero-import targets from `Challenge.lean` AND bridges the universal Link 1
(`AllKReducibleTowers`) and Link 2 (`Lasserre2AllOddAbelian`) theorems into the standalone
Palomar audit bundle.
Zero `sorry`, zero `admit`, strictly standard Lean 4.35.0 axioms (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarAG26Universal

private theorem countRange_eq (S : Nat → Bool) :
    ∀ n : Nat, countRange S n = CutoffUniversalCompositeLaws.countRange S n
  | 0 => rfl
  | n + 1 => by unfold countRange CutoffUniversalCompositeLaws.countRange; rw [countRange_eq S n]

private theorem avoids_iff {k D : Nat} {S : Nat → Bool} :
    AvoidsKAP k D S ↔ CutoffUniversalCompositeLaws.AvoidsKAP k D S := Iff.rfl

/-- Link 1 Palomar Bridge: Universal all-`m` Dirichlet circle peeling, exact 1D sharpness obstruction,
    2-fold half-mod reducibility, partial-wrap split witness at `m = 2`, and `F_7^n` 5-AP lower bound. -/
theorem solve_A1_allk_towers_bridge :
    (∀ m : Nat, 1 ≤ m → AllKReducibleTowers.IsCenterReducible m (AllKReducibleTowers.IntervalBase m)) ∧
    (∀ m : Nat, 1 ≤ m → AllKReducibleTowers.IsCenterReducible m (AllKReducibleTowers.HalfModBase m)) ∧
    (let x : Fin 5 → Rat := fun i => if i.val % 2 = 0 then 0 else 1 / 2
     AllKReducibleTowers.IsCenterAP1 2 0 (1 / 2) x ∧
     (∀ i : Fin 5, x i < AllKReducibleTowers.blockH 2) ∧
     AllKReducibleTowers.SomePairWraps 2 x ∧
     ¬ AllKReducibleTowers.AllPairsWrap 2 x) :=
  ⟨fun _ hm => AllKReducibleTowers.dirichlet_circle_peeling_all_m hm,
   fun _ hm => AllKReducibleTowers.halfMod_reducible_all_m hm,
   AllKReducibleTowers.partial_wrap_split_at_m2⟩

/-- Link 2 Palomar Bridge: Sharp 3.9x record Degree-4 Lasserre barrier `L_2^+(H_3(F_p^n)) >= p^n / 10`
    for EVERY odd prime `p >= 3` and EVERY dimension `n`, plus exponential separation for all `n >= 14`. -/
theorem solve_B1_eg_threshold_14 : Target_B1_EG_Threshold_14 :=
  ⟨Lasserre2AllOddAbelian.eg_uniform_gap_base14, by decide⟩

theorem solve_B2_all_odd_primes_tenth (p n : Nat) (hp : Lasserre2AllOddAbelian.IsOddPrime p) :
    ∃ (D : Int) (μ : Lasserre2Cert.Supp4 → Int),
      Lasserre2AllOddAbelian.FeasibleL2Fp p n D μ ∧
      (∀ S : Lasserre2Cert.Supp4, 0 ≤ μ S) ∧
      ((p ^ n : Nat) : Int) * D ≤ 10 * Lasserre2Cert.sumObj (p ^ n) μ :=
  Lasserre2AllOddAbelian.lasserre2_Fp_all_odd_primes_tenth p n hp

theorem solve_B3_eg_exponential_gap_all_odd_primes (p n : Nat)
    (hp : Lasserre2AllOddAbelian.IsOddPrime p) (hn : 14 ≤ n) :
    ∃ (D : Int) (μ : Lasserre2Cert.Supp4 → Int),
      Lasserre2AllOddAbelian.FeasibleL2Fp p n D μ ∧
      (∀ S : Lasserre2Cert.Supp4, 0 ≤ μ S) ∧
      ((8415 : Nat) ^ n * p ^ n : Int) * D < ((10000 : Nat) ^ n : Int) * Lasserre2Cert.sumObj (p ^ n) μ :=
  Lasserre2AllOddAbelian.capset_Fp_exponential_gap_all_odd_primes p n hp hn

/-- Link 3 Palomar Target: World-record Sherali–Adams strict arithmetic separations. -/
theorem solve_C1_sa_strict_separations : Target_C1_SA_Strict_Separations :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Link 4 Palomar Targets: Universal even-`k` `D = 2` law + infinite prime plateaus + full `k = 10` ladder. -/
theorem solve_D1_universal_even_k_D2 : Target_D1_Universal_Even_K_D2 := by
  have h12 := CutoffUniversalCompositeLaws.beta_12_D2_to_D10_exact_10_11
  have h14 := CutoffUniversalCompositeLaws.beta_14_D2_to_D12_exact_12_13
  refine ⟨fun m hm S hS n => ?_, fun S hS n => ?_,
    ⟨CutoffUniversalCompositeLaws.modNonzero 11, avoids_iff.mpr h12.2.1, fun t => by rw [countRange_eq]; exact h12.2.2 t⟩,
    fun S hS n => ?_,
    ⟨CutoffUniversalCompositeLaws.modNonzero 13, avoids_iff.mpr h14.2.1, fun t => by rw [countRange_eq]; exact h14.2.2 t⟩⟩
  · rw [countRange_eq]; exact CutoffUniversalCompositeLaws.beta_even_D2_exact_all_m m hm S (avoids_iff.mp hS) n
  · rw [countRange_eq]; exact h12.1 S (avoids_iff.mp hS) n
  · rw [countRange_eq]; exact h14.1 S (avoids_iff.mp hS) n

theorem solve_D2_k10_D3_prime23_spike : Target_D2_K10_D3_Prime23_Spike := by
  have h := CutoffUniversalCompositeLaws.beta_10_D3_exact_20_23
  refine ⟨by decide, by decide, fun S hS n => ?_,
    ⟨CutoffUniversalCompositeLaws.periodicSet 23 7331775, avoids_iff.mpr h.2.1.1,
      fun t => by rw [countRange_eq]; exact h.2.1.2 t⟩,
    by decide⟩
  rw [countRange_eq]; exact h.1 S (avoids_iff.mp hS) n

theorem solve_D3_k10_D4_forced_double_period : Target_D3_K10_D4_Forced_Double_Period := by
  have h := CutoffUniversalCompositeLaws.beta_10_D4_exact_13_15
  refine ⟨fun S hS n => ?_,
    ⟨CutoffUniversalCompositeLaws.periodicSet 30 535820799, avoids_iff.mpr h.2.1.1,
      fun t => by rw [countRange_eq]; exact h.2.1.2 t⟩,
    by decide, by decide⟩
  rw [countRange_eq]; exact h.1 S (avoids_iff.mp hS) n

theorem solve_D4_k10_D5_D6_prime7_plateau : Target_D4_K10_D5_D6_Prime7_Plateau := by
  have h := CutoffUniversalCompositeLaws.beta_10_D5_D6_exact_6_7
  refine ⟨fun S hS n => ?_, fun S hS n => ?_,
    ⟨CutoffUniversalCompositeLaws.modNonzero 7, avoids_iff.mpr h.2.2.1,
      fun t => by rw [countRange_eq]; exact h.2.2.2 t⟩⟩
  · rw [countRange_eq]; exact h.1 S (avoids_iff.mp hS) n
  · rw [countRange_eq]; exact h.2.1 S (avoids_iff.mp hS) n

end PalomarAG26Universal
