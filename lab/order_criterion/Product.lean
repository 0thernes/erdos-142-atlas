import Interval

open Defect142

namespace Order142

private lemma digit_le {n a b x y : ℕ}
    (eq : n * a + x ≤ n * b + y) (hy : y < n) : a ≤ b := by
  by_contra! lt
  have hmul := Nat.mul_le_mul_left n (show b+1 ≤ a by omega)
  rw [Nat.mul_add, mul_one] at hmul
  omega

private lemma digit_eq {n a b x y : ℕ} (hx : x < n) (hy : y < n)
    (eq : n * a + x = n * b + y) : a = b :=
  le_antisymm (digit_le eq.le hy) (digit_le eq.ge hx)

private lemma high_progression {k : ℕ} (u : ℕ → ℕ)
    (hu : u 0 ≤ u 1) (h : ∀ i, i + 2 < k → u i + u (i+2) = u (i+1) + u (i+1))
    (i : ℕ) (hi : i < k) : u i = u 0 + i * (u 1 - u 0) := by
  have step (j : ℕ) (hj : j+1 < k) : u (j+1) = u j + (u 1 - u 0) := by
    induction j with
    | zero => change u 1 = u 0 + (u 1 - u 0); omega
    | succ j ih =>
      change u (j+2) = u (j+1) + (u 1 - u 0)
      have := h j hj
      specialize ih (by omega)
      omega
  induction i with
  | zero => simp
  | succ i ih =>
    rw [step i hi, ih (by omega), Nat.succ_mul]
    omega

private lemma optimum (k n : ℕ) (hk : 3 ≤ k) :
    ∃ a : Finset ℕ, a ⊆ Finset.range n ∧ APFree k a ∧ rk k n = a.card := by
  have ha : (admissible k n).Nonempty := by
    refine ⟨∅, mem_admissible.mpr ⟨Finset.empty_subset _, ?_⟩⟩
    intro a d _ h
    exact Finset.notMem_empty _ (h 0 (by omega))
  obtain ⟨a,hs,he⟩ := Finset.exists_mem_eq_sup _ ha Finset.card
  obtain ⟨sub,hf⟩ := mem_admissible.mp hs
  exact ⟨a,sub,hf,he⟩

/-- Place a progression-free set in the high digit and another one in
the lower half of the low digit. Adding two low digits cannot carry. -/
theorem padded_product (k : ℕ) (hk : 3 ≤ k) (m n : ℕ) (hn : 2 ≤ n) :
    rk k m * rk k ((n+1)/2) ≤ rk k (m*n) := by
  obtain ⟨a,sa,fa,ra⟩ := optimum k m hk
  obtain ⟨b,sb,fb,rb⟩ := optimum k ((n+1)/2) hk
  have low {v : ℕ} (hv : v ∈ b) : v < (n+1)/2 := Finset.mem_range.mp (sb hv)
  let code : ℕ × ℕ → ℕ := fun z => n*z.1 + z.2
  let s := (a ×ˢ b).image code
  have inj : Set.InjOn code (↑(a ×ˢ b) : Set (ℕ × ℕ)) := by
    intro x hx y hy eq
    have lx := low (Finset.mem_product.mp hx).2
    have ly := low (Finset.mem_product.mp hy).2
    unfold code at eq
    have h := digit_eq (by omega : x.2 < n) (by omega : y.2 < n) eq
    rw [h] at eq
    exact Prod.ext h (Nat.add_left_cancel eq)
  have size : s.card = a.card * b.card :=
    (Finset.card_image_iff.mpr inj).trans (Finset.card_product _ _)
  rw [ra,rb,← size]
  apply card_le_rk
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
    have bound := Nat.mul_le_mul_left n (Finset.mem_range.mp (sa ha))
    rw [Nat.mul_succ, Nat.mul_comm n m] at bound
    apply Finset.mem_range.mpr
    unfold code
    have l := low hb
    omega
  · intro r d hd hap
    have rep (i : ℕ) : ∃ u v : ℕ, i < k → u ∈ a ∧ v ∈ b ∧ n*u + v = r+i*d := by
      by_cases hi : i < k
      · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (hap i hi)
        have h := Finset.mem_product.mp hz
        exact ⟨z.1,z.2,fun _ => ⟨h.1,h.2,eq⟩⟩
      · exact ⟨0,0,fun h => False.elim (hi h)⟩
    choose u v hw using rep
    have first := hw 0 (by omega)
    have second := hw 1 (by omega)
    have hu : u 0 ≤ u 1 := by
      apply digit_le (x := v 0) (y := v 1) (n := n)
      · rw [first.2.2, second.2.2, zero_mul, one_mul]
        omega
      · have := low second.2.1
        omega
    have hh (i : ℕ) (hi : i+2 < k) : u i + u (i+2) = u (i+1) + u (i+1) := by
      have h0 := hw i (by omega)
      have h1 := hw (i+1) (by omega)
      have h2 := hw (i+2) hi
      have v0 := low h0.2.1
      have v1 := low h1.2.1
      have v2 := low h2.2.1
      apply digit_eq (by omega : v i + v (i+2) < n) (by omega : v (i+1) + v (i+1) < n)
      rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm, Nat.add_add_add_comm (n*u (i+1)),
        h0.2.2, h1.2.2, h2.2.2]
      ring
    have uv := high_progression u hu hh
    rcases hu.eq_or_lt with he | lt
    · apply fb (v 0) d hd
      intro i hi
      obtain ⟨_,vi,eq⟩ := hw i hi
      have constant : u i = u 0 := by simp [uv i hi, he]
      rw [constant] at eq
      have z := first.2.2
      rw [zero_mul, add_zero] at z
      rw [show v 0 + i*d = v i by omega]
      exact vi
    · apply fa (u 0) (u 1 - u 0) (by omega)
      intro i hi
      rw [← uv i hi]
      exact (hw i hi).1

theorem padded_bound_refined (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hn : 2 ≤ n)
    (p : ℕ) (hp : 1 ≤ p) : (rk k n)^p ≤ 2^(p-1) * rk k (n^p) := by
  have half : rk k n ≤ 2 * rk k ((n+1)/2) :=
    (rk_mono k (show n ≤ 2*((n+1)/2) by omega)).trans (rk_blocks k _ 2)
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [pow_succ, pow_succ n]
    calc
      _ ≤ 2^(p-1) * rk k (n^p) * (2 * rk k ((n+1)/2)) := Nat.mul_le_mul ih half
      _ = 2^(p+1-1) * (rk k (n^p) * rk k ((n+1)/2)) := by
        rw [show p+1-1 = (p-1)+1 by omega, pow_succ]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (padded_product k hk _ n hn)

theorem padded_bound (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hn : 2 ≤ n)
    (p : ℕ) (hp : 1 ≤ p) : (rk k n)^p ≤ 2^p * rk k (n^p) :=
  (padded_bound_refined k hk n hn p hp).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms padded_product
#print axioms padded_bound_refined
#print axioms padded_bound
end Order142
