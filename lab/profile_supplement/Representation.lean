-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted research, Erdős 142.
import Windows
import Gap

set_option autoImplicit false
namespace ProfileBridge

/-- Materialize a prefix mask as a sorted list of its selected positions. -/
private def sites (A : Nat → Bool) (n : Nat) := (List.range n).filter A

private theorem mem_sites {A : Nat → Bool} {n x : Nat} :
    x ∈ sites A n ↔ x < n ∧ A x = true := by
  simp [sites]

private theorem sites_length (A : Nat → Bool) (n : Nat) :
    (sites A n).length = AdjacentWindows.count id A n := by
  unfold sites
  induction n with
  | zero => simp [AdjacentWindows.count]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, AdjacentWindows.count]
    cases h : A n <;> simp [h]

private theorem mask_to_list {A : Nat → Bool} {k n : Nat}
    (hf : AdjacentWindows.free k n A) : Adjacent.Good k (sites A n) n := by
  refine ⟨List.nodup_range.filter _, fun _ hx => (mem_sites.mp hx).1, ?_⟩
  intro a d hd h
  exact hf a d hd (fun i hi => mem_sites.mp (h i hi))

private theorem list_to_mask {T : List Nat} {k n : Nat} (hg : Adjacent.Good k T n) :
    T.length ≤ AdjacentWindows.r k n := by
  have hk : 0 < k := by
    by_cases hp : 0 < k
    · exact hp
    · exact False.elim (hg.2.2 0 1 (by decide) (fun _ h => by omega))
  let A := fun x : Nat => decide (x ∈ T)
  have hf : AdjacentWindows.free k n A := by
    intro a d hd h
    apply hg.2.2 a d hd
    intro i hi
    exact of_decide_eq_true (h i hi).2
  have sub : T ⊆ sites A n := by
    intro x hx
    exact mem_sites.mpr ⟨hg.2.1 x hx, decide_eq_true hx⟩
  calc
    T.length ≤ (sites A n).length := hg.1.length_le_of_subset sub
    _ = AdjacentWindows.count id A n := sites_length A n
    _ ≤ AdjacentWindows.r k n := (AdjacentWindows.opt hk n).2 A hf

/-- The two optimizations have the same value on every interval, including
the empty one. The interval length n and progression length k are unchanged. -/
theorem same (k n : Nat) (hk : 3 ≤ k) : Adjacent.r k n = AdjacentWindows.r k n := by
  have hp : 0 < k := by omega
  apply Nat.le_antisymm
  · obtain ⟨T, hT, e⟩ := Adjacent.attained k n hp
    rw [← e]
    exact list_to_mask hT
  · obtain ⟨A, hf, e⟩ := (AdjacentWindows.opt hp n).1
    rw [← e, ← sites_length A n]
    exact Adjacent.upper k n _ (mask_to_list hf)

#print axioms same
end ProfileBridge
