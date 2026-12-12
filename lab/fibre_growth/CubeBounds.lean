/-
Copyright (c) 2026 Alexander Stephen Donahue
SPDX-License-Identifier: Apache-2.0
-/
import Rate

/-! The enlarged cube also has rate strictly below capacity. -/
namespace StrictProduct

variable {F : Type*} [AddCommGroup F]

/-- Reindex any reducible triple of blocks into a single block. -/
theorem flatten_reducible {d : ℕ}
    {A : Set ((Fin d → F) × (Fin d → F) × (Fin d → F))} (ha : Reducible A) :
    ∃ B : Set (Fin (3*d) → F), Reducible B ∧ B.ncard = A.ncard := by
  let I := Fin d ⊕ Fin d ⊕ Fin d
  let e : I ≃ Fin (3*d) := Fintype.equivFinOfCardEq (by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    ring)
  let f : ((Fin d → F) × (Fin d → F) × (Fin d → F)) → I → F :=
    fun v => Sum.elim v.1 (Sum.elim v.2.1 v.2.2)
  let j := fun v i => f v (e.symm i)
  have ji : Function.Injective j := by
    intro x y he
    have h (i : I) : f x i = f y i := by
      simpa only [j, Equiv.symm_apply_apply] using congrFun he (e i)
    exact Prod.ext (funext fun k => h (.inl k))
      (Prod.ext (funext fun k => h (.inr (.inl k))) (funext fun k => h (.inr (.inr k))))
  have ja (x y) : j (x+y) = j x + j y := by
    funext i
    change f (x+y) (e.symm i) = f x (e.symm i) + f y (e.symm i)
    generalize e.symm i = l
    rcases l with a | b | c <;> rfl
  refine ⟨j '' A, ha.image j ?_, Set.ncard_image_of_injective _ ji⟩
  intro x y z h
  rw [← ja, ← ja] at h
  exact ji h

/-- Both comparisons in the finite cube estimate are strict. -/
theorem strict_cube_bounds [Fintype F] [Nontrivial F]
    (dbl : Function.Injective (fun x : F => x + x))
    {d : ℕ} (hd : 0 < d) {S : Set (Fin d → F)} (hr : Reducible S) :
    (S.ncard : ℝ) ^ ((d : ℝ)⁻¹) <
      ((S.ncard : ℝ)^3 + 1) ^ (((3*d : ℕ) : ℝ)⁻¹) ∧
    ((S.ncard : ℝ)^3 + 1) ^ (((3*d : ℕ) : ℝ)⁻¹) < capacity F := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hx : Function.Injective (fun x : Fin d → F => x + x) :=
    fun _ _ h => funext fun i => dbl (congrFun h i)
  have hk : 0 < 3*d := Nat.mul_pos (by decide) hd
  constructor
  · apply lt_of_pow_lt_pow_left₀ (3*d) (Real.rpow_nonneg (by positivity) _)
    rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne', Nat.mul_comm 3 d,
        pow_mul, Real.rpow_inv_natCast_pow (by positivity) hd.ne']
    exact lt_add_one _
  · obtain ⟨A,ha,hm⟩ := strict_cube hx hr
    obtain ⟨B,hb,hc⟩ := flatten_reducible ha
    have h := strict_rate dbl hk hb
    rw [hc, hm, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
    exact h

#print axioms flatten_reducible
#print axioms strict_cube_bounds
end StrictProduct
