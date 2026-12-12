/-
Copyright (c) 2026 Alexander Stephen Donahue
SPDX-License-Identifier: Apache-2.0
-/
import Capacity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Strict nonattainment of the real supremum of progression-free rates. -/
namespace StrictProduct

variable {F : Type*} [AddCommGroup F]

/-- All rates of actual, progression-free sets in nonzero dimension. -/
def rates (F : Type*) [AddCommGroup F] : Set ℝ :=
  {r | ∃ k : ℕ, 0 < k ∧ ∃ A : Set (Fin k → F), Free A ∧
       r = (A.ncard : ℝ) ^ ((k : ℝ)⁻¹)}

noncomputable def capacity (F : Type*) [AddCommGroup F] : ℝ := sSup (rates F)

theorem rates_bounded [Fintype F] : BddAbove (rates F) := by
  refine ⟨(Fintype.card F : ℝ), ?_⟩
  rintro _ ⟨k,hk,A,_,rfl⟩
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne', ← Nat.cast_pow, Nat.cast_le]
  have h := A.ncard_le_card
  rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at h

/-- Reindex the three components separately, with no loss of points. -/
theorem flatten {d n : ℕ}
    {A : Set (Fin n → (Fin d → F) × (Fin d → F) × (Fin d → F))} (ha : Free A) :
    ∃ B : Set (Fin (d*(3*n)) → F), Free B ∧ B.ncard = A.ncard := by
  let I := Fin n × (Fin d ⊕ Fin d ⊕ Fin d)
  let e : I ≃ Fin (d*(3*n)) := Fintype.equivFinOfCardEq (by
    simp only [I, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring)
  let f : (Fin n → (Fin d → F) × (Fin d → F) × (Fin d → F)) → I → F :=
    fun v i => Sum.elim (v i.1).1 (Sum.elim (v i.1).2.1 (v i.1).2.2) i.2
  let j := fun v i => f v (e.symm i)
  have ji : Function.Injective j := by
    intro x y he
    have h (i : I) : f x i = f y i := by
      simpa only [j, Equiv.symm_apply_apply] using congrFun he (e i)
    exact funext fun i => Prod.ext (funext fun k => h (i, .inl k))
      (Prod.ext (funext fun k => h (i, .inr (.inl k))) (funext fun k => h (i, .inr (.inr k))))
  have ja (x y) : j (x+y) = j x + j y := by
    funext i
    change f (x+y) (e.symm i) = f x (e.symm i) + f y (e.symm i)
    generalize e.symm i = l
    rcases l with ⟨_, a | b | c⟩ <;> rfl
  refine ⟨j '' A, ?_, Set.ncard_image_of_injective _ ji⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ eq
  rw [← ja, ← ja] at eq
  obtain ⟨h1,h2⟩ := ha _ hx _ hy _ hz (ji eq)
  exact ⟨congrArg j h1, congrArg j h2⟩

/-- The strict inequality of Elsholtz and Roth, Remark 7.4, in the
supremum formulation. It applies to every nontrivial finite abelian
alphabet with injective doubling, including every odd prime field. -/
theorem strict_rate [Fintype F] [Nontrivial F]
    (dbl : Function.Injective (fun x : F => x + x))
    {d : ℕ} (hd : 0 < d) {S : Set (Fin d → F)} (hr : Reducible S) :
    (S.ncard : ℝ) ^ ((d : ℝ)⁻¹) < capacity F := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hx : Function.Injective (fun x : Fin d → F => x + x) :=
    fun _ _ h => funext fun i => dbl (congrFun h i)
  obtain ⟨n,hn,A,ha,hbig⟩ := strict_free_power hx hr
  obtain ⟨B,hb,eq⟩ := flatten ha
  let k := d*(3*n)
  have hk : 0 < k := Nat.mul_pos hd (Nat.mul_pos (by decide) hn)
  have member : (B.ncard : ℝ) ^ ((k : ℝ)⁻¹) ∈ rates F := ⟨k,hk,B,hb,rfl⟩
  refine lt_of_lt_of_le ?_ (le_csSup rates_bounded member)
  apply lt_of_pow_lt_pow_left₀ k (Real.rpow_nonneg (by positivity) _)
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  unfold k
  rw [pow_mul, Real.rpow_inv_natCast_pow (by positivity) hd.ne', eq, ← Nat.cast_pow, Nat.cast_lt]
  exact hbig

#print axioms flatten
#print axioms rates_bounded
#print axioms strict_rate
end StrictProduct
