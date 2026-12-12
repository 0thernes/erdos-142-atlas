import Extremal

/-!
# Gluing two progression-free intervals

Place optimal sets in [0,y) and [x+y,x+y+z). A positive step which
crosses the gap is at least x+1. Among the first three terms two must
occupy the same interval, forcing the step to be at most x.
-/

set_option autoImplicit false
namespace Triple
open Finset Extremal

/-- A gap one shorter than the larger block already suffices. -/
theorem glue_tight {k : ℕ} (hk : 3 ≤ k) (x y z : ℕ)
    (hy : y ≤ x + 1) (hz : z ≤ x + 1) :
    Extremal.r k y + Extremal.r k z ≤ Extremal.r k (x+y+z) := by
  obtain ⟨s, hs, cs, fs⟩ := Extremal.spec k y
  obtain ⟨t, ht, ct, ft⟩ := Extremal.spec k z
  let u := t.map (addLeftEmbedding (x+y))
  have left : ∀ b ∈ s, b < y := fun _ h => mem_range.mp (hs h)
  have right : ∀ b ∈ u, x+y ≤ b ∧ b < x+y+z ∧ b-(x+y) ∈ t := by
    intro b hb
    obtain ⟨c, hc, he⟩ := mem_map.mp hb
    change x+y+c = b at he
    have h := mem_range.mp (ht hc)
    exact ⟨by omega, by omega, by rwa [show b-(x+y) = c by omega]⟩
  have dis : Disjoint s u := by
    apply disjoint_left.mpr
    intro b h h'
    have := left b h
    have := (right b h').1
    omega
  have sub : s ∪ u ⊆ range (x+y+z) := by
    intro b h
    apply mem_range.mpr
    rcases mem_union.mp h with h | h
    · have := left b h
      omega
    · exact (right b h).2.1
  have free : Free k (s ∪ u) := by
    apply (free_iff (by omega : 2 ≤ k) _).mpr
    intro a d hd mem
    have block : ∀ i, i < k →
        a+i*d < y ∨ (x+y ≤ a+i*d ∧ a+i*d < x+y+z) := by
      intro i hi
      rcases mem_union.mp (mem i hi) with h | h
      · exact Or.inl (left _ h)
      · exact Or.inr ⟨(right _ h).1, (right _ h).2.1⟩
    have step : d ≤ x := by
      have h₀ := block 0 (by omega)
      have h₁ := block 1 (by omega)
      have h₂ := block 2 (by omega)
      simp only [zero_mul, one_mul, add_zero, two_mul] at h₀ h₁ h₂
      omega
    by_cases ha : a < y
    · have stay : ∀ i, i < k → a+i*d < y := by
        intro i hi
        induction i with
        | zero => simpa using ha
        | succ i ih =>
          have prev := ih (by omega)
          have now := block (i+1) hi
          rw [Nat.succ_mul] at now ⊢
          omega
      apply (free_iff (by omega : 2 ≤ k) _).mp fs a d hd
      intro i hi
      rcases mem_union.mp (mem i hi) with h | h
      · exact h
      · have := stay i hi
        have := (right _ h).1
        omega
    · apply (free_iff (by omega : 2 ≤ k) _).mp ft (a-(x+y)) d hd
      intro i hi
      have h₀ := block 0 (by omega)
      simp only [zero_mul, add_zero] at h₀
      rcases mem_union.mp (mem i hi) with h | h
      · have := left _ h
        omega
      · rw [show a-(x+y)+i*d = a+i*d-(x+y) by omega]
        exact (right _ h).2.2
  have bound := free.card_le sub
  rw [card_union_of_disjoint dis, cs, show u.card = r k z by
    unfold u
    rw [card_map, ct]] at bound
  exact bound

theorem glue {k : ℕ} (hk : 3 ≤ k) (x y z : ℕ) (hy : y ≤ x) (hz : z ≤ x) :
    Extremal.r k y + Extremal.r k z ≤ Extremal.r k (x+y+z) :=
  glue_tight hk x y z (by omega) (by omega)

#print axioms glue_tight
#print axioms glue

end Triple
