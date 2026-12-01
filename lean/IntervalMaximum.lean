import Erdos142Patched

/-! The interval extremum encoded by the patched Erdős #142 recurrence. -/

namespace Erdos142Patched

/-- A list representing a set in `[0,N)` with no nonconstant `k`-term AP. -/
def IntervalAdmissible (k N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < N) ∧ APFreeList k S

/-- Deleting the new endpoint gives an admissible set in the preceding interval. -/
private theorem erase_endpoint {k N : Nat} {S : List Nat}
    (h : IntervalAdmissible k (N + 1) S) : IntervalAdmissible k N (S.erase N) := by
  refine ⟨List.Nodup.erase N h.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨hne, hmem⟩ := h.1.mem_erase_iff.mp hx
    have hlt := h.2.1 x hmem
    omega
  · intro a d hd hterms
    exact h.2.2 a d hd (fun i hi => List.mem_of_mem_erase (hterms i hi))

/-- Soundness of the recursive upper bound, including the degenerate lengths. -/
theorem interval_length_le_r (k N : Nat) (S : List Nat)
    (h : IntervalAdmissible k N S) : S.length ≤ r k N := by
  induction N generalizing S with
  | zero =>
    cases S with
    | nil => exact Nat.zero_le _
    | cons x xs => exact False.elim (Nat.not_lt_zero x (h.2.1 x (by simp)))
  | succ N ih =>
    have herase := ih (S.erase N) (erase_endpoint h)
    rw [List.length_erase] at herase
    have hstep : S.length ≤ r k N + 1 := by split at herase <;> omega
    conv => rhs; unfold r
    split
    · exact hstep
    · rename_i hno
      have hne : S.length ≠ r k N + 1 :=
        fun heq => hno ⟨S, h.1, h.2.1, h.2.2, heq⟩
      omega

/-- For positive progression length the upper bound is attained at every N. -/
theorem interval_r_attained {k : Nat} (hk : 1 ≤ k) (N : Nat) :
    ∃ S : List Nat, IntervalAdmissible k N S ∧ S.length = r k N := by
  induction N with
  | zero =>
    refine ⟨[], ⟨by simp, by simp, ?_⟩, rfl⟩
    intro a d _ hterms
    exact List.not_mem_nil (hterms 0 hk)
  | succ N ih =>
    rw [r]
    split
    · rename_i hex
      obtain ⟨S, hnodup, hbound, hap, hsize⟩ := hex
      exact ⟨S, ⟨hnodup, hbound, hap⟩, hsize⟩
    · obtain ⟨S, ⟨hnodup, hbound, hap⟩, hsize⟩ := ih
      exact ⟨S, ⟨hnodup, fun x hx => Nat.lt_succ_of_lt (hbound x hx), hap⟩, hsize⟩

/-- The recurrence gives the cardinal maximum on the whole interval for every
positive k: an admissible set realizes it, and every admissible set is bounded by it. -/
theorem r_is_interval_maximum {k : Nat} (hk : 1 ≤ k) (N : Nat) :
    (∃ S : List Nat, IntervalAdmissible k N S ∧ S.length = r k N) ∧
    (∀ S : List Nat, IntervalAdmissible k N S → S.length ≤ r k N) :=
  ⟨interval_r_attained hk N, interval_length_le_r k N⟩

/-- At k = 0 the progression containment test is vacuous, so attainment is impossible. -/
theorem zero_length_no_admissible (N : Nat) (S : List Nat) :
    ¬ IntervalAdmissible 0 N S :=
  fun h => h.2.2 0 1 (by decide) (fun i hi => False.elim (Nat.not_lt_zero i hi))

/-- At k = 1, each chosen point already forms a progression, so the maximum is zero. -/
theorem r_one_term (N : Nat) : r 1 N = 0 := by
  obtain ⟨S, h, hsize⟩ := interval_r_attained (k := 1) (by decide) N
  cases S with
  | nil => exact hsize.symm
  | cons x xs =>
    apply False.elim
    apply h.2.2 x 1 (by decide)
    intro i hi
    have hzero : i = 0 := by omega
    simp [hzero]

#print axioms interval_length_le_r
#print axioms interval_r_attained
#print axioms r_is_interval_maximum
#print axioms zero_length_no_admissible
#print axioms r_one_term

end Erdos142Patched
