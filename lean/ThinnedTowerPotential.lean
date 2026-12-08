-- SPDX-License-Identifier: Apache-2.0
import RationalPotentialDiscretization

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ThinnedTowerPotential

open TiltedReducibleTower (Torus InTorus Cong3AP Cong3AP1 normSq HasPotential InUnit halfMod F1Set
  EBlock IsBlock IsReducible)
open RationalPotentialDiscretization

/-- Thinned base block `E_th ⊆ E(2/5)`: low zone `s < 1/4` keeps `⟨u⟩ ≤ 1/5`,
    high zone keeps `s ≥ 3/10` (thinning `g = η = 1/20`). -/
def EThin : Torus 2 → Prop := fun p =>
  EBlock (2 / 5) p ∧ (if p 1 < 1 / 4 then halfMod (p 0) ≤ 1 / 5 else 3 / 10 ≤ p 1)

/-- Piecewise rational potential on `E_th`. -/
def ethinPot : Torus 2 → Rat := fun p =>
  if p 1 < 1 / 4 then
    2 * (halfMod (p 0) * halfMod (p 0)) + 2 * (p 1 * p 1) - 1 / 3 * halfMod (p 0) - 287 / 20 * p 1 + 321 / 80
  else
    2 * (p 0 * p 0) + 2 * (p 1 * p 1) - p 0 - 101 / 60 * p 1 + 127 / 240

theorem normSq_two (x z : Torus 2) :
    normSq x z = (x 0 - z 0) * (x 0 - z 0) + (x 1 - z 1) * (x 1 - z 1) := by
  rw [normSq_eq_sum]
  simp [List.finRange_succ, List.finRange_zero]
  grind

theorem cong_param (a b c : Rat) (h : Cong3AP1 a b c) :
    ∃ w : Rat, (w = 0 ∨ w = 1 ∨ w = -1) ∧ b = (a + c - w) / 2 := by
  unfold Cong3AP1 at h
  rcases h with e | e | e
  · exact ⟨0, Or.inl rfl, by grind⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by grind⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), by grind⟩

theorem rat_lt_min {a b c : Rat} (h : a < min b c) : a < b ∧ a < c := by
  unfold min at h
  simp only [Rat.instMin, minOfLe] at h
  split at h <;> grind

theorem rat_max_le {a b c : Rat} (h : max b c ≤ a) : b ≤ a ∧ c ≤ a := by
  unfold max at h
  simp only [Rat.instMax, maxOfLe] at h
  split at h <;> grind

/-- The three pieces of `E_th`, with the potential written out on each. -/
theorem ethin_cases (p : Torus 2) (hp : EThin p) :
    (0 ≤ p 1 ∧ p 1 < 1 / 4 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1 / 5 ∧ p 0 < p 1 + 1 / 10 ∧
      ethinPot p = 2 * (p 0 * p 0) + 2 * (p 1 * p 1) - 1 / 3 * p 0 - 287 / 20 * p 1 + 321 / 80) ∨
    (0 ≤ p 1 ∧ p 1 < 1 / 4 ∧ 1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 + 1 / 5 ∧ p 0 < p 1 + 1 / 10 + 1 / 2 ∧
      ethinPot p = 2 * ((p 0 - 1 / 2) * (p 0 - 1 / 2)) + 2 * (p 1 * p 1) - 1 / 3 * (p 0 - 1 / 2)
        - 287 / 20 * p 1 + 321 / 80) ∨
    (3 / 10 ≤ p 1 ∧ p 1 < 3 / 4 ∧ p 1 - 2 / 5 ≤ p 0 ∧ 0 ≤ p 0 ∧ p 0 < 1 / 2 ∧
      ethinPot p = 2 * (p 0 * p 0) + 2 * (p 1 * p 1) - p 0 - 101 / 60 * p 1 + 127 / 240) := by
  obtain ⟨⟨⟨u0, u1⟩, ⟨s0, s1⟩, s2, hz⟩, ht⟩ := hp
  unfold ethinPot
  by_cases hs : p 1 < 1 / 4
  · simp only [hs, ite_true] at hz ht ⊢
    have hm := rat_lt_min hz
    unfold halfMod at hm ht ⊢
    by_cases hu : p 0 < 1 / 2
    · simp only [hu, ite_true] at hm ht ⊢
      left; exact ⟨s0, by grind, u0, ht, by grind, by grind⟩
    · simp only [hu, ite_false] at hm ht ⊢
      right; left; exact ⟨s0, by grind, by grind, by grind, by grind, by grind⟩
  · simp only [hs, ite_false] at hz ht ⊢
    obtain ⟨hm, hu⟩ := hz
    have hm' := rat_max_le hm
    right; right; exact ⟨ht, s2, hm'.2, hm'.1, hu, by grind⟩

theorem ethin_pot_ineq : ∀ x y z : Torus 2, EThin x → EThin y → EThin z → Cong3AP x y z →
    2 * ethinPot y + normSq x z ≤ ethinPot x + ethinPot z := by
  intro x y z hx hy hz hc
  have k0 := hc 0
  have k1 := hc 1
  rw [normSq_two]
  have cx := ethin_cases x hx
  have cy := ethin_cases y hy
  have cz := ethin_cases z hz
  rcases cx with ⟨ax1, ax2, ax3, ax4, ax5, ex⟩ | ⟨ax1, ax2, ax3, ax4, ax5, ex⟩ |
      ⟨ax1, ax2, ax3, ax4, ax5, ex⟩ <;>
    rcases cy with ⟨ay1, ay2, ay3, ay4, ay5, ey⟩ | ⟨ay1, ay2, ay3, ay4, ay5, ey⟩ |
      ⟨ay1, ay2, ay3, ay4, ay5, ey⟩ <;>
    rcases cz with ⟨az1, az2, az3, az4, az5, ez⟩ | ⟨az1, az2, az3, az4, az5, ez⟩ |
      ⟨az1, az2, az3, az4, az5, ez⟩ <;>
    rw [ex, ey, ez] <;>
    generalize x 0 = a0 at * <;> generalize x 1 = a1 at * <;>
    generalize z 0 = c0 at * <;> generalize z 1 = c1 at * <;>
    generalize y 0 = b0 at * <;> generalize y 1 = b1 at * <;>
    obtain ⟨w0, hw0, rfl⟩ := cong_param a0 b0 c0 k0 <;>
    obtain ⟨w1, hw1, rfl⟩ := cong_param a1 b1 c1 k1 <;>
    rcases hw0 with rfl | rfl | rfl <;> rcases hw1 with rfl | rfl | rfl <;> grind

theorem sq_nonneg' (t : Rat) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -t := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- **THEOREM (`ethin_potential`, H-base for the thinned `E(2/5)` floor, unconditional).**
    The explicit piecewise rational `ethinPot` is a bounded potential on `E_th` with `M = 5`. -/
theorem ethin_potential : HasPotential 2 EThin 5 ethinPot := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, ethin_pot_ineq⟩
  · rcases ethin_cases p hp with ⟨a1, a2, a3, a4, a5, e⟩ | ⟨a1, a2, a3, a4, a5, e⟩ |
        ⟨a1, a2, a3, a4, a5, e⟩ <;> rw [e]
    · have := Rat.mul_nonneg a3 a3; have := Rat.mul_nonneg a1 a1; grind
    · have := sq_nonneg' (p 0 - 1 / 2); have := Rat.mul_nonneg a1 a1; grind
    · have := sq_nonneg' (p 0 - 1 / 4); have := sq_nonneg' (p 1 - 101 / 240); grind
  · rcases ethin_cases p hp with ⟨a1, a2, a3, a4, a5, e⟩ | ⟨a1, a2, a3, a4, a5, e⟩ |
        ⟨a1, a2, a3, a4, a5, e⟩ <;> rw [e]
    · have := Rat.mul_nonneg a3 (show 0 ≤ 1 / 5 - p 0 by grind)
      have := Rat.mul_nonneg a1 (show 0 ≤ 1 / 4 - p 1 by grind); grind
    · have := Rat.mul_nonneg (show 0 ≤ p 0 - 1 / 2 by grind) (show 0 ≤ 7 / 10 - p 0 by grind)
      have := Rat.mul_nonneg a1 (show 0 ≤ 1 / 4 - p 1 by grind); grind
    · have := Rat.mul_nonneg a4 (show 0 ≤ 1 / 2 - p 0 by grind)
      have := Rat.mul_nonneg (show 0 ≤ p 1 - 3 / 10 by grind) (show 0 ≤ 3 / 4 - p 1 by grind); grind

/-- `E_th ⊆ E(2/5)` is a block (sub-block of `EBlock_isBlock`). -/
theorem ethin_isBlock : IsBlock 1 EThin := by
  have hB := TiltedReducibleTower.EBlock_isBlock (γ := 2 / 5) (by grind) (by grind)
  exact ⟨fun x hx => hB.in_torus x hx.1, fun x hx => hB.propL x hx.1,
    TiltedReducibleTower.reducible_subset hB.propR (fun x hx => hx.1),
    fun x y z hx hy hz => hB.propB x y z hx.1 hy.1 hz.1⟩

end ThinnedTowerPotential
