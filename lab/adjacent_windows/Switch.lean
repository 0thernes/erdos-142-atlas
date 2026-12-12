import Std

/-!
# Adjacent good labels for a finite cover of a tail of the naturals

This is the finite combinatorial step only. No analytic estimates or facts
about progression-free sets are assumed here. The labels need not be unique,
and a repeated label in the list is harmless.
-/

namespace AdjacentSwitch

universe u

/-- A finite family of eventual properties has a common cutoff. -/
private theorem commonCutoff {α : Type u} (labels : List α) (P : α → Nat → Prop)
    (h : ∀ i ∈ labels, ∃ B, ∀ n ≥ B, P i n) :
    ∃ B : Nat, ∀ n ≥ B, ∀ i ∈ labels, P i n := by
  induction labels with
  | nil => exact ⟨0, fun _ _ i hi => False.elim (List.not_mem_nil hi)⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨c, hc⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨max b c, ?_⟩
    intro n hn i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hb n (Nat.le_trans (Nat.le_max_left _ _) hn)
    · exact hc n (Nat.le_trans (Nat.le_max_right _ _) hn) i hi

/-- If the labels cover all sufficiently large indices, either a fixed label
covers a tail, or two distinct fixed labels occur on consecutive indices
arbitrarily far out. The two conclusions need not be mutually exclusive. -/
theorem tail_or_recurring_switch {α : Type u} (labels : List α)
    (good : α → Nat → Prop)
    (cover : ∃ B : Nat, ∀ n ≥ B, ∃ i ∈ labels, good i n) :
    (∃ i ∈ labels, ∃ B : Nat, ∀ n ≥ B, good i n) ∨
    (∃ i ∈ labels, ∃ j ∈ labels, i ≠ j ∧
      ∀ B : Nat, ∃ n ≥ B, good i n ∧ good j (n + 1)) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro noSwitch
  have pair (i : α) (hi : i ∈ labels) (j : α) (hj : j ∈ labels) :
      ∃ B : Nat, ∀ n ≥ B, good i n → good j (n + 1) → i = j := by
    by_cases e : i = j
    · exact ⟨0, fun _ _ _ _ => e⟩
    apply Classical.byContradiction
    intro h
    refine noSwitch ⟨i, hi, j, hj, e, ?_⟩
    intro B
    apply Classical.byContradiction
    intro hb
    exact h ⟨B, fun n hn u v => False.elim (hb ⟨n, hn, u, v⟩)⟩
  have row (i : α) (hi : i ∈ labels) :
      ∃ B : Nat, ∀ n ≥ B, ∀ j ∈ labels, good i n → good j (n + 1) → i = j :=
    commonCutoff labels (fun j n => good i n → good j (n + 1) → i = j) (pair i hi)
  obtain ⟨C, stable⟩ := commonCutoff labels
    (fun i n => ∀ j ∈ labels, good i n → good j (n + 1) → i = j) row
  obtain ⟨B, covered⟩ := cover
  let M := max B C
  have hB : B ≤ M := Nat.le_max_left B C
  have hC : C ≤ M := Nat.le_max_right B C
  obtain ⟨i, hi, start⟩ := covered M hB
  refine ⟨i, hi, M, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => exact start
  | succ k ih =>
    have hm : M ≤ M + k := Nat.le_add_right _ _
    obtain ⟨j, hj, next⟩ :=
      covered (M + k + 1) (Nat.le_succ_of_le (Nat.le_trans hB hm))
    have eq := stable (M + k) (Nat.le_trans hC hm) i hi j hj (ih hm) next
    exact eq.symm ▸ next

end AdjacentSwitch

#print axioms AdjacentSwitch.tail_or_recurring_switch
