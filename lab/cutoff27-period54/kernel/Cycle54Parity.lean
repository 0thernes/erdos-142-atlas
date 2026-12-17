import Cap27
import Cutoff27Period54

/-!
At the left boundary, taking even steps restricts both parity fibres.
The lower construction repeats a shorter period. These statements use
the repeated-residue convention throughout.
-/
namespace Cycle54
open Cutoff27Period35

def fibre (n r : Nat) (s : List Nat) : List Nat :=
  (List.range n).filter fun y => decide (2*y + r ∈ s)

theorem fibre_legal {n D r : Nat} {s : List Nat}
    (h : CyclicAt (2*n) D s) (hr : r < 2) :
    CyclicAt n (D/2) (fibre n r s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.Pairwise.filter _ List.nodup_range
  · intro x hx
    exact List.mem_range.mp (List.mem_filter.mp hx).1
  · intro a d hd le allIn
    have start := a.isLt
    apply h.2.2 ⟨2*a.val+r, by omega⟩ (2*d) (by omega) (by omega)
    intro i
    have occ : 2*((a.val+i.val*d)%n)+r ∈ s :=
      of_decide_eq_true (List.mem_filter.mp (allIn i)).2
    have small := Nat.mod_lt (a.val+i.val*d) (show 0 < n by omega)
    change (2*a.val+r+i.val*(2*d))%(2*n) ∈ s
    rw [show 2*a.val+r+i.val*(2*d) = 2*(a.val+i.val*d)+r by
      rw [Nat.mul_left_comm i.val 2 d, Nat.mul_add, Nat.add_right_comm]]
    rw [← Nat.mod_add_mod _ (2*n) r, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (by omega)]
    exact occ

theorem parity_cap {n D m : Nat}
    (cap : ∀ a, CyclicAt n (D/2) a → a.length ≤ m)
    {s : List Nat} (h : CyclicAt (2*n) D s) : s.length ≤ 2*m := by
  have sub : s ⊆ (fibre n 0 s).map (fun x => 2*x+0) ++
      (fibre n 1 s).map (fun x => 2*x+1) := by
    intro x hx
    have bound := h.2.1 x hx
    have member : x/2 ∈ fibre n (x%2) s := by
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
        decide_eq_true (by simpa only [show 2*(x/2)+x%2=x by omega] using hx)⟩
    apply List.mem_append.mpr
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with he | ho
    · rw [he] at member
      exact .inl (List.mem_map.mpr ⟨_,member,by omega⟩)
    · rw [ho] at member
      exact .inr (List.mem_map.mpr ⟨_,member,by omega⟩)
  have le := h.1.length_le_of_subset sub
  rw [List.length_append, List.length_map, List.length_map] at le
  have u := cap _ (fibre_legal h (r := 0) (by decide))
  have v := cap _ (fibre_legal h (r := 1) (by decide))
  omega

def twice (n : Nat) (s : List Nat) := s ++ s.map (fun x => x+n)

theorem repeat_legal {n D : Nat} {s : List Nat} (h : CyclicAt n D s) :
    CyclicAt (2*n) D (twice n s) ∧ (twice n s).length = 2*s.length := by
  have bound (x : Nat) (hx : x ∈ twice n s) : x < 2*n ∧ x%n ∈ s := by
    rcases List.mem_append.mp hx with a | b
    · have small := h.2.1 _ a
      exact ⟨by omega, by rwa [Nat.mod_eq_of_lt small]⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp b
      have small := h.2.1 _ hy
      exact ⟨by omega, by rwa [Nat.add_mod_right, Nat.mod_eq_of_lt small]⟩
  refine ⟨⟨?_, fun x hx => (bound x hx).1, ?_⟩, ?_⟩
  · refine List.nodup_append.mpr ⟨h.1, ?_, ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp h.1).imp (by intro a b hne; dsimp; omega)
    · intro x hx y hy
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      have small := h.2.1 _ hx
      omega
  · intro a d hd le allIn
    have start := a.isLt
    apply h.2.2 ⟨a.val%n, Nat.mod_lt _ (by omega)⟩ d hd le
    intro i
    have hit := (bound _ (allIn i)).2
    rw [Nat.mod_mod_of_dvd _ (show n ∣ 2*n from ⟨2, Nat.mul_comm 2 n⟩)] at hit
    change (a.val%n + i.val*d)%n ∈ s
    rwa [Nat.mod_add_mod]
  · simp only [twice, List.length_append, List.length_map]
    omega

theorem lower26 : ∃ s, CyclicAt 54 26 s ∧ s.length = 22 := by
  have h : CyclicAt 27 26 Cutoff23Plateau.residues := by
    refine ⟨by decide, by decide, ?_⟩
    intro a d pos le
    simpa only [show d-1+1 = d by omega] using Cutoff23Plateau.modular a ⟨d-1, by omega⟩
  exact ⟨_,repeat_legal h⟩

/-- Once the step equals the period, no site can be occupied. -/
theorem empty_at_period {n D : Nat} (hn : 0 < n) (le : n ≤ D)
    {s : List Nat} (h : CyclicAt n D s) : s = [] := by
  cases s with
  | nil => rfl
  | cons x xs =>
    have small := h.2.1 x List.mem_cons_self
    exfalso
    apply h.2.2 ⟨x,small⟩ n hn le
    intro i
    change (x+i.val*n)%n ∈ x::xs
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
    exact List.mem_cons_self

def attained (D m : Nat) : Prop :=
  (∀ s, CyclicAt 54 D s → s.length ≤ m) ∧
  (∃ s, CyclicAt 54 D s ∧ s.length = m)

theorem exact26 : attained 26 22 :=
  ⟨fun _ h => parity_cap (n := 27) (D := 26) (m := 11) Cap27.bound h, lower26⟩

theorem zero54 {D : Nat} (h : 54 ≤ D) : attained D 0 := by
  constructor
  · intro s hs
    rw [empty_at_period (by decide) h hs]
    exact Nat.le_refl 0
  · refine ⟨[], ⟨by decide, by simp, ?_⟩, rfl⟩
    intro a d hd le allIn
    exact List.not_mem_nil (allIn 0)

#print axioms exact26
#print axioms zero54
#print axioms parity_cap
#print axioms repeat_legal
#print axioms lower26
#print axioms empty_at_period
end Cycle54
