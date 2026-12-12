-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite reversible-chain covariance estimate. The contraction argument
uses the least admissible Lipschitz bound, without taking a time limit
or assuming irreducibility. No normalization by a possibly zero distance
is used.
-/

namespace StrideOne

variable {X : Type*}

/-- A pointwise bound, for a supplied distance or cost function. -/
def Lip (d : X → X → ℝ) (L : ℝ) (f : X → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ L * d x y

/-- The optimal constant for a bounded functional obeys a scalar inequality.
The functional need not be linear. -/
theorem covariance_contract {d : X → X → ℝ} {C : (X → ℝ) → ℝ}
    {P : (X → ℝ) → X → ℝ} {J B ρ : ℝ}
    (hJ : 0 ≤ J) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hinit : ∀ f L, 0 ≤ L → Lip d L f → |C f| ≤ B * L)
    (hstep : ∀ f L, 0 ≤ L → Lip d L f → |C f| ≤ J * L + |C (P f)|)
    (hP : ∀ f L, 0 ≤ L → Lip d L f → Lip d (ρ * L) (P f))
    {D : X → ℝ} {L : ℝ} (hL : 0 ≤ L) (hD : Lip d L D) :
    |C D| ≤ J * L / (1 - ρ) := by
  let s : Set ℝ := {b | 0 ≤ b ∧ ∀ f l, 0 ≤ l → Lip d l f → |C f| ≤ b * l}
  have hs : s.Nonempty := ⟨B, hB, hinit⟩
  have hlow : ∀ b ∈ s, 0 ≤ b := fun _ hb => hb.1
  have hs0 : 0 ≤ sInf s := le_csInf hs hlow
  have hbest : ∀ f l, 0 ≤ l → Lip d l f → |C f| ≤ sInf s * l := by
    intro f l hl hf
    rcases hl.eq_or_lt with h | h
    · subst l
      simpa only [mul_zero] using hinit f 0 le_rfl hf
    apply (div_le_iff₀ h).mp
    apply le_csInf hs
    intro b hb
    exact (div_le_iff₀ h).mpr (hb.2 f l hl hf)
  have hnext : J + sInf s * ρ ∈ s := by
    refine ⟨add_nonneg hJ (mul_nonneg hs0 hρ), ?_⟩
    intro f l hl hf
    calc
      |C f| ≤ J * l + |C (P f)| := hstep f l hl hf
      _ ≤ J * l + sInf s * (ρ * l) :=
        add_le_add le_rfl (hbest (P f) _ (mul_nonneg hρ hl) (hP f l hl hf))
      _ = (J + sInf s * ρ) * l := by ring
  have hopt : sInf s ≤ J + sInf s * ρ := csInf_le ⟨0, hlow⟩ hnext
  have hprod : sInf s * (1 - ρ) ≤ J := by linarith
  apply (le_div_iff₀ (sub_pos.mpr hρ1)).mpr
  calc
    |C D| * (1 - ρ) ≤ (sInf s * L) * (1 - ρ) :=
      mul_le_mul_of_nonneg_right (hbest D L hL hD) (sub_nonneg.mpr hρ1.le)
    _ = sInf s * (1 - ρ) * L := by ring
    _ ≤ J * L := mul_le_mul_of_nonneg_right hprod hL

section Finite

variable [Fintype X]

/-- Markov averaging with entries P(x,y). -/
def step (P : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ y, P x y * f y

/-- Covariance under a probability weight μ. -/
def cov (μ D f : X → ℝ) : ℝ :=
  ∑ x, μ x * (D x - ∑ z, μ z * D z) * f x

/-- Detailed balance makes the covariance difference a symmetric sum. -/
theorem reversible_difference {μ : X → ℝ} {P : X → X → ℝ}
    (hrow : ∀ x, ∑ y, P x y = 1)
    (hsym : ∀ x y, μ x * P x y = μ y * P y x) (D f : X → ℝ) :
    cov μ D f - cov μ D (step P f) =
      (∑ x, ∑ y, μ x * P x y * (D x - D y) * (f x - f y)) / 2 := by
  let m := ∑ z, μ z * D z
  let g := fun x y => μ x * P x y * (D x - m) * (f x - f y)
  have he : cov μ D f - cov μ D (step P f) = ∑ x, ∑ y, g x y := by
    unfold cov step
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    change μ x * (D x - m) * f x - μ x * (D x - m) * (∑ y, P x y * f y) = _
    calc
      _ = μ x * (D x - m) * ((∑ y, P x y) * f x - ∑ y, P x y * f y) := by
        rw [hrow x, one_mul, mul_sub (μ x * (D x - m))]
      _ = _ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        dsimp only [g]
        ring
  rw [he]
  apply (eq_div_iff (two_ne_zero' ℝ)).mpr
  have hswap : (∑ x, ∑ y, g x y) = ∑ x, ∑ y, g y x := Finset.sum_comm
  rw [mul_two]
  calc
    _ = (∑ x, ∑ y, g x y) + ∑ x, ∑ y, g y x := congrArg ((∑ x, ∑ y, g x y) + ·) hswap
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      dsimp only [g]
      rw [hsym y x]
      ring


/-- Expected weighted change across one step, with the factor from symmetrization. -/
noncomputable def jump (d P : X → X → ℝ) (μ D : X → ℝ) : ℝ :=
  (∑ x, ∑ y, μ x * P x y * |D x - D y| * d x y) / 2

theorem jump_nonneg {d P : X → X → ℝ} {μ : X → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hμ : ∀ x, 0 ≤ μ x)
    (hP : ∀ x y, 0 ≤ P x y) (D : X → ℝ) : 0 ≤ jump d P μ D := by
  apply div_nonneg _ zero_le_two
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hμ x) (hP x y)) (abs_nonneg _)) (hd x y)

/-- A symmetric edge estimate controls the covariance change in one step. -/
theorem reversible_lip_step {d P : X → X → ℝ} {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hP : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1)
    (hsym : ∀ x y, μ x * P x y = μ y * P y x)
    (D f : X → ℝ) {L : ℝ} (hf : Lip d L f) :
    |cov μ D f| ≤ jump d P μ D * L + |cov μ D (step P f)| := by
  calc
    |cov μ D f| ≤ |cov μ D f - cov μ D (step P f)| + |cov μ D (step P f)| :=
      by
        simpa only [sub_add_cancel] using
          (abs_add_le (cov μ D f - cov μ D (step P f)) (cov μ D (step P f)))
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      rw [reversible_difference hrow hsym, abs_div, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two), jump, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ zero_le_two
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hμ x) (hP x y))]
      calc
        _ ≤ μ x * P x y * |D x - D y| * (L * d x y) :=
          mul_le_mul_of_nonneg_left (hf x y)
            (mul_nonneg (mul_nonneg (hμ x) (hP x y)) (abs_nonneg _))
        _ = _ := by ring

/-- The finite reversible-chain bound with a concrete one-step constant. -/
theorem reversible_covariance {d P : X → X → ℝ} {μ : X → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hμ : ∀ x, 0 ≤ μ x) (hnorm : ∑ x, μ x = 1)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hsym : ∀ x y, μ x * P x y = μ y * P y x)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ f l, 0 ≤ l → Lip d l f → Lip d (ρ * l) (step P f))
    (D f : X → ℝ) {L : ℝ} (hL : 0 ≤ L) (hf : Lip d L f) :
    |cov μ D f| ≤ jump d P μ D * L / (1 - ρ) := by
  let Q := fun (_ : X) y => μ y
  have hn : ∀ x y, 0 ≤ Q x y := fun _ y => hμ y
  have hq : ∀ x, ∑ y, Q x y = 1 := fun _ => hnorm
  have hs : ∀ x y, μ x * Q x y = μ y * Q y x := fun x y => mul_comm (μ x) (μ y)
  have hz : ∀ g, cov μ D (step Q g) = 0 := by
    intro g
    change (∑ x, μ x * (D x - ∑ z, μ z * D z) * (∑ y, μ y * g y)) = 0
    rw [← Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul,
      sub_self, zero_mul]
  apply covariance_contract (C := cov μ D) (jump_nonneg hd hμ hP D)
    (jump_nonneg hd hμ hn D) hρ hρ1 _ _ hcontract hL hf
  · intro g l _ hg
    simpa only [hz g, abs_zero, add_zero] using reversible_lip_step hμ hn hq hs D g hg
  · intro g l _ hg
    exact reversible_lip_step hμ hP hrow hsym D g hg

end Finite

#print axioms covariance_contract
#print axioms reversible_difference
#print axioms reversible_lip_step
#print axioms reversible_covariance

end StrideOne
