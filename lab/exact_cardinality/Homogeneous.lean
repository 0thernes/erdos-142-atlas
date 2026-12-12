-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-! Homogenization on a Boolean slice. Only the layer sum identities are
used to extend positivity from the sets of size r to all sets of size ≤ r.
No underlying probability distribution or strict positivity is required. -/

set_option autoImplicit false
open Finset
noncomputable section
namespace Slice

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Write a low-degree row, with all columns of degree at most r, as a
linear combination of rows of degree exactly r. The set T may include
additional rows. The only division occurs when |I| < r ≤ m. -/
theorem row_lift (y : Finset V → ℝ) (r m : ℕ) (hrm : r ≤ m)
    (hsum : ∀ S : Finset V, S.card < 2*r → ∑ i : V, y (insert i S) = (m:ℝ)*y S)
    (T : Finset (Finset V)) (ht : ∀ I : Finset V, I.card = r → I ∈ T)
    (I : Finset V) (hi : I.card ≤ r) :
    ∃ w : Finset V → ℝ, ∀ J : Finset V, J.card ≤ r →
      y (I ∪ J) = ∑ K ∈ T, w K * y (K ∪ J) := by
  suffices lift : ∀ (n : ℕ) (A : Finset V), A.card ≤ r → r ≤ n + A.card →
      ∃ w : Finset V → ℝ, ∀ J : Finset V, J.card ≤ r →
        y (A ∪ J) = ∑ K ∈ T, w K * y (K ∪ J) from lift r I hi (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A ha hn
    by_cases hr : A.card = r
    · refine ⟨fun K => if A = K then 1 else 0, ?_⟩
      intro J _
      simp [ite_mul, ht A hr]
    have hlt : A.card < r := by omega
    let U := (univ : Finset V) \ A
    have sub : ∀ i : V, ∃ w : Finset V → ℝ, i ∈ U →
        ∀ J : Finset V, J.card ≤ r →
        y (insert i A ∪ J) = ∑ K ∈ T, w K * y (K ∪ J) := by
      intro i
      by_cases h : i ∈ U
      · have hx : i ∉ A := (mem_sdiff.mp h).2
        have hi' := card_insert_of_notMem hx
        obtain ⟨w, hw⟩ := ih (n-1) (by omega) (insert i A) (by omega) (by omega)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨fun _ => 0, fun h' => False.elim (h h')⟩
    let b (i : V) := Classical.choose (sub i)
    have hden : (m : ℝ) - (A.card : ℝ) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact fun he => (show m ≠ A.card by omega) (Nat.cast_injective he)
    refine ⟨fun K => ((m : ℝ) - (A.card : ℝ))⁻¹ * ∑ i ∈ U, b i K, ?_⟩
    intro J hj
    have hcard := card_union_le A J
    have hrec : (∑ i ∈ U, y (insert i A ∪ J)) =
        ((m : ℝ) - (A.card : ℝ)) * y (A ∪ J) := by
      have hdiag : (∑ i ∈ A, y (insert i A ∪ J)) = (A.card : ℝ) * y (A ∪ J) := by
        calc
          _ = ∑ _i ∈ A, y (A ∪ J) := by
            refine sum_congr rfl ?_
            intro i his
            rw [insert_eq_of_mem his]
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      rw [sub_mul, eq_sub_iff_add_eq, ← hdiag]
      unfold U
      rw [sum_sdiff (subset_univ A)]
      simp only [insert_union]
      exact hsum (A ∪ J) (by omega)
    calc
      _ = ((m : ℝ) - (A.card : ℝ))⁻¹ * ∑ i ∈ U, y (insert i A ∪ J) := by
        rw [hrec, ← mul_assoc, inv_mul_cancel₀ hden, one_mul]
      _ = ((m : ℝ) - (A.card : ℝ))⁻¹ *
          ∑ i ∈ U, ∑ K ∈ T, b i K * y (K ∪ J) := by
        exact congrArg _ (sum_congr rfl fun i his => Classical.choose_spec (sub i) his J hj)
      _ = _ := by
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro K _
        rw [← sum_mul, mul_assoc]

/-- For a fixed-cardinality Boolean moment functional, positivity on
the homogeneous order-r block suffices for positivity on the entire matrix. -/
theorem full_psd_of_top (y : Finset V → ℝ) (r m : ℕ) (hrm : r ≤ m)
    (hsum : ∀ S : Finset V, S.card < 2*r → ∑ i : V, y (insert i S) = (m:ℝ)*y S)
    (htop : ∀ R : Finset (Finset V), (∀ I ∈ R, I.card = r) →
      ∀ a : Finset V → ℝ, 0 ≤ ∑ I ∈ R, ∑ J ∈ R, a I*a J*y (I ∪ J)) :
    ∀ R : Finset (Finset V), (∀ I ∈ R, I.card ≤ r) →
      ∀ a : Finset V → ℝ, 0 ≤ ∑ I ∈ R, ∑ J ∈ R, a I*a J*y (I ∪ J) := by
  intro R hR a
  let T := (univ : Finset (Finset V)).filter (fun K => K.card = r)
  have hT : ∀ I : Finset V, I.card = r → I ∈ T := fun I hi =>
    mem_filter.mpr ⟨mem_univ I, hi⟩
  have hT' : ∀ K ∈ T, K.card = r := fun _ hk => (mem_filter.mp hk).2
  have lift : ∀ I : Finset V, ∃ w : Finset V → ℝ, I ∈ R →
      ∀ J : Finset V, J.card ≤ r → y (I ∪ J) = ∑ K ∈ T, w K * y (K ∪ J) := by
    intro I
    by_cases hi : I ∈ R
    · obtain ⟨w, hw⟩ := row_lift y r m hrm hsum T hT I (hR I hi)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => 0, fun h => False.elim (hi h)⟩
  let b (I : Finset V) := Classical.choose (lift I)
  let c (K : Finset V) := ∑ I ∈ R, a I * b I K
  have mix (J : Finset V) (hj : J.card ≤ r) :
      (∑ I ∈ R, a I * y (I ∪ J)) = ∑ K ∈ T, c K * y (K ∪ J) := by
    calc
      _ = ∑ I ∈ R, ∑ K ∈ T, (a I * b I K) * y (K ∪ J) := by
        refine sum_congr rfl ?_
        intro I hi
        rw [Classical.choose_spec (lift I) hi J hj, mul_sum]
        simp only [b, mul_assoc]
      _ = _ := by
        rw [sum_comm]
        simp only [c, sum_mul]
  have transfer :
      (∑ I ∈ R, ∑ J ∈ R, a I*a J*y (I ∪ J)) =
        ∑ K ∈ T, ∑ L ∈ T, c K*c L*y (K ∪ L) := by
    calc
      _ = ∑ I ∈ R, a I * ∑ J ∈ R, a J * y (J ∪ I) := by
        refine sum_congr rfl ?_
        intro I _
        rw [mul_sum]
        apply sum_congr rfl
        intro J _
        rw [union_comm J I, mul_assoc]
      _ = ∑ I ∈ R, ∑ K ∈ T, c K * (a I * y (I ∪ K)) := by
        refine sum_congr rfl ?_
        intro I hi
        rw [mix I (hR I hi), mul_sum]
        apply sum_congr rfl
        intro K _
        rw [union_comm K I, mul_left_comm]
      _ = ∑ K ∈ T, c K * ∑ I ∈ R, a I * y (I ∪ K) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = _ := by
        refine sum_congr rfl ?_
        intro K hk
        rw [mix K (hT' K hk).le, mul_sum]
        apply sum_congr rfl
        intro L _
        rw [union_comm L K, mul_assoc]
  rw [transfer]
  exact htop T hT' c

end Slice

#print axioms Slice.row_lift
#print axioms Slice.full_psd_of_top
