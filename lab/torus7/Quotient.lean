-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
Finite accounting in the affine plane of order three. The geometric
exclusions appear as hypotheses. This file does not assume that any
particular configuration of integer or torus fibres satisfies them.
-/

namespace R7

abbrev Label := Fin 3 × Fin 3

/-- For distinct points in characteristic three, the midpoint relation
is exactly the condition that the three points sum to zero. -/
def OnLine (x y z : Label) : Prop :=
  x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x + y + z = 0

private def mate (c x : Label) : Label := -c - x

/-- If two full fibres on any line force its third fibre to have size
at most seventeen, reflecting around one full fibre suffices. -/
theorem fibre163 (n : Label → ℕ) (cap : ∀ x, n x ≤ 19)
    (exclusion : ∀ x y z, OnLine x y z → n x = 19 → n y = 19 → n z ≤ 17) :
    (∑ x, n x) ≤ 163 := by
  by_cases hn : ∃ c, n c = 19
  · obtain ⟨c, hc⟩ := hn
    have inv : ∀ a b, mate a (mate a b) = b := by decide
    have fixed : ∀ a, mate a a = a := by decide
    have col : ∀ a b, b ≠ a → OnLine a b (mate a b) := by
      unfold OnLine
      decide
    have rev : ∀ a b, b ≠ a → OnLine a (mate a b) b := by
      unfold OnLine
      decide
    let e : Label ≃ Label := ⟨mate c, mate c, inv c, inv c⟩
    have bound (x : Label) : n x + n (e x) ≤ 36 + (if x = c then 2 else 0) := by
      change n x + n (mate c x) ≤ _
      by_cases h : x = c
      · subst x
        rw [fixed, hc, ite_eq_left rfl]
      · rw [ite_eq_right h]
        have hx := cap x
        have hy := cap (mate c x)
        have hi := exclusion c x (mate c x) (col c x h) hc
        have hj := exclusion c (mate c x) x (rev c x h) hc
        omega
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
    rw [Finset.sum_add_distrib, e.sum_comp, Finset.sum_add_distrib] at h
    have total : (∑ x, n x) + (∑ x, n x) ≤ 326 := by simpa [Label] using h
    omega
  · have b (x : Label) : n x ≤ 18 := by
      have hl := cap x
      have hu : n x ≠ 19 := fun h => hn ⟨x,h⟩
      omega
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => b x)
    have total : (∑ x, n x) ≤ 162 := by simpa [Label] using h
    omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
/-- A complete table on nine bits. The rows, columns and two sets of
diagonals are the twelve lines of the affine plane. -/
private theorem cap_table : ∀ a b c d e f g h i : Bool,
    (a → b → ¬ c) → (d → e → ¬ f) → (g → h → ¬ i) →
    (a → d → ¬ g) → (b → e → ¬ h) → (c → f → ¬ i) →
    (a → e → ¬ i) → (b → f → ¬ g) → (c → d → ¬ h) →
    (a → f → ¬ h) → (b → d → ¬ i) → (c → e → ¬ g) →
    a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat) +
    (g.toNat + h.toNat + i.toNat) ≤ 4 := by
  decide +kernel

private theorem sum_three (f : Fin 3 → ℕ) : (∑ x, f x) = f 0 + f 1 + f 2 := by
  have he : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [he, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
    Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton, Nat.add_assoc]

/-- With only the weaker exclusion, at most four fibres attain nineteen.
Every other fibre has size at most eighteen. -/
theorem fibre166 (n : Label → ℕ) (cap : ∀ x, n x ≤ 19)
    (exclusion : ∀ x y z, OnLine x y z → n x = 19 → n y = 19 → n z ≠ 19) :
    (∑ x, n x) ≤ 166 := by
  let b (x : Label) : Bool := decide (n x = 19)
  have edge (x y z : Label) (line : OnLine x y z) : b x → b y → ¬ b z := by
    simpa only [b, decide_eq_true_eq] using exclusion x y z line
  have hcount : (∑ x, (b x).toNat) ≤ 4 := by
    rw [Fintype.sum_prod_type_right, sum_three, sum_three, sum_three, sum_three]
    exact cap_table (b (0,0)) (b (1,0)) (b (2,0)) (b (0,1)) (b (1,1)) (b (2,1))
      (b (0,2)) (b (1,2)) (b (2,2))
      (edge (0,0) (1,0) (2,0) (by unfold OnLine; decide))
      (edge (0,1) (1,1) (2,1) (by unfold OnLine; decide))
      (edge (0,2) (1,2) (2,2) (by unfold OnLine; decide))
      (edge (0,0) (0,1) (0,2) (by unfold OnLine; decide))
      (edge (1,0) (1,1) (1,2) (by unfold OnLine; decide))
      (edge (2,0) (2,1) (2,2) (by unfold OnLine; decide))
      (edge (0,0) (1,1) (2,2) (by unfold OnLine; decide))
      (edge (1,0) (2,1) (0,2) (by unfold OnLine; decide))
      (edge (2,0) (0,1) (1,2) (by unfold OnLine; decide))
      (edge (0,0) (2,1) (1,2) (by unfold OnLine; decide))
      (edge (1,0) (0,1) (2,2) (by unfold OnLine; decide))
      (edge (2,0) (1,1) (0,2) (by unfold OnLine; decide))
  have per (x : Label) : n x ≤ 18 + (b x).toNat := by
    by_cases he : n x = 19
    · simp [b, he]
    · have hl := cap x
      omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => per x)
  rw [Finset.sum_add_distrib] at h
  have nine : (∑ _ : Label, (18 : ℕ)) = 162 := by simp [Label]
  rw [nine] at h
  omega

/- These examples certify sharpness for the labelled numerical inequalities.
They make no assertion that a reducible configuration realizes the sizes. -/
private def oneFull (x : Label) : ℕ := if x = (0,0) then 19 else 18

private def squareFull (x : Label) : ℕ := if x.1 ≠ 2 ∧ x.2 ≠ 2 then 19 else 18

set_option maxHeartbeats 4000000 in
theorem sharp163 : ∃ n : Label → ℕ, (∀ x, n x ≤ 19) ∧
    (∀ x y z, OnLine x y z → n x = 19 → n y = 19 → n z ≤ 17) ∧
    (∑ x, n x) = 163 := by
  refine ⟨oneFull, by decide, ?_, ?_⟩
  · unfold OnLine
    decide +kernel
  · rw [Fintype.sum_prod_type_right, sum_three, sum_three, sum_three, sum_three]
    decide

set_option maxHeartbeats 4000000 in
theorem sharp166 : ∃ n : Label → ℕ, (∀ x, n x ≤ 19) ∧
    (∀ x y z, OnLine x y z → n x = 19 → n y = 19 → n z ≠ 19) ∧
    (∑ x, n x) = 166 := by
  refine ⟨squareFull, by decide, ?_, ?_⟩
  · unfold OnLine
    decide +kernel
  · rw [Fintype.sum_prod_type_right, sum_three, sum_three, sum_three, sum_three]
    decide

end R7

#print axioms R7.fibre163
#print axioms R7.fibre166
#print axioms R7.sharp163
#print axioms R7.sharp166
