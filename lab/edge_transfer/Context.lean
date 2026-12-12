/- SPDX-License-Identifier: Apache-2.0
   Isolating a single k-term arithmetic progression with t auxiliary sites. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace EdgeTransfer

def Free (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → (∀ i : ℕ, i < k → a + i*d ∈ s) → False

private def NoMid (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y

/-- Numbers with h ternary digits from {0,1}. -/
private theorem digits (h : ℕ) :
    ∃ A : Finset ℕ, A.card = 2^h ∧ (∀ x ∈ A, 2*x < 3^h) ∧ NoMid A := by
  induction h with
  | zero =>
    refine ⟨{0}, by simp, ?_, ?_⟩
    · simp
    · simp [NoMid]
  | succ h ih =>
    obtain ⟨A, hc, hb, hf⟩ := ih
    let U := A.image (fun i => 3*i)
    let V := A.image (fun i => 3*i+1)
    have hd : Disjoint U V := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
      omega
    have rep : ∀ x ∈ U ∪ V, ∃ i ∈ A, 3*i ≤ x ∧ x ≤ 3*i+1 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hu | hv
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨i, hi, by omega⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨i, hi, by omega⟩
    refine ⟨U ∪ V, ?_, ?_, ?_⟩
    · have hu : U.card = A.card :=
        Finset.card_image_of_injective _ (by intro x y hxy; dsimp at hxy; omega)
      have hv : V.card = A.card :=
        Finset.card_image_of_injective _ (by intro x y hxy; dsimp at hxy; omega)
      rw [Finset.card_union_of_disjoint hd, hu, hv, hc, Nat.pow_succ]
      omega
    · intro x hx
      obtain ⟨i, hi, _, _⟩ := rep x hx
      have := hb i hi
      rw [Nat.pow_succ]
      omega
    · intro x hx y hy z hz he
      obtain ⟨i, hi, _, _⟩ := rep x hx
      obtain ⟨j, hj, _, _⟩ := rep y hy
      obtain ⟨l, hl, _, _⟩ := rep z hz
      have := hf i hi j hj l hl (by omega)
      omega

/-- Separate the seed interval and the auxiliary set by a gap of at least k.
For k = 3 an extra gap excludes triples having just one point in the seed. -/
private theorem unique_run (k l m : ℕ) (hk : 3 ≤ k)
    (hl : 2*k - 1 ≤ l) (hf : 4 ≤ k ∨ k+m ≤ l)
    (Y : Finset ℕ) (bounds : ∀ x ∈ Y, l ≤ x ∧ x ≤ l+m) (clean : NoMid Y)
    (a d : ℕ) (hd : 0 < d)
    (run : ∀ i : ℕ, i < k → a + i*d ∈ Finset.range k ∪ Y) :
    a = 0 ∧ d = 1 := by
  have place (i : ℕ) (hi : i < k) : a+i*d < k ∨ a+i*d ∈ Y := by
    simpa only [Finset.mem_union, Finset.mem_range] using run i hi
  by_cases h : a+d < k
  · have inside (i : ℕ) (hi : i < k) : a+i*d < k := by
      induction i with
      | zero => simpa only [Nat.zero_mul, Nat.add_zero] using (show a < k by omega)
      | succ i ih =>
        have hp := ih (by omega)
        rcases place (i+1) hi with hn | hn
        · exact hn
        have hb := (bounds _ hn).1
        rw [Nat.succ_mul] at hb ⊢
        omega
    have last := inside (k-1) (by omega)
    have lower : (k-1)*1 ≤ (k-1)*d := Nat.mul_le_mul_left _ hd
    rw [Nat.mul_one] at lower
    have one : d = 1 := by
      by_contra hh
      have two := Nat.mul_le_mul_left (k-1) (show 2 ≤ d by omega)
      omega
    exact ⟨by omega, one⟩
  · have one := place 1 (by omega)
    rw [Nat.one_mul] at one
    have hy := one.resolve_left h
    have hz := (place 2 (by omega)).resolve_left (by omega)
    rcases hf with four | far
    · have hw := (place 3 (by omega)).resolve_left (by omega)
      have := clean _ hy _ hz _ hw (by omega)
      omega
    · have hb := (bounds _ hy).1
      have hc := (bounds _ hz).2
      have zero := place 0 (by omega)
      rw [Nat.zero_mul, Nat.add_zero] at zero
      have hx := zero.resolve_left (by omega)
      have := clean _ hx _ hy _ hz (by omega)
      omega

def startY (k m : ℕ) : ℕ :=
  if 4 ≤ k then 2*k-1 else max (2*k-1) (k+m)

/-- Take h so that the t auxiliary sites fit in h binary digits. -/
def contextLength (k h : ℕ) : ℕ :=
  let m := (3^h - 1)/2
  startY k m + m + 1

theorem context_bounded (k t h : ℕ) (hk : 3 ≤ k) (ht : t ≤ 2^h) :
    ∃ Y : Finset ℕ, Y.card = t ∧ Disjoint (Finset.range k) Y ∧
      Finset.range k ∪ Y ⊆ Finset.range (contextLength k h) ∧
      ∀ S : Finset ℕ, S ⊆ Finset.range k ∪ Y →
        (Free k S ↔ ¬ Finset.range k ⊆ S) := by
  obtain ⟨A, hc, hb, hf⟩ := digits h
  obtain ⟨B, hs, htB⟩ := Finset.exists_subset_card_eq (show t ≤ A.card by omega)
  let m := (3^h - 1)/2
  let l := startY k m
  let Y := B.image (fun i => l+i)
  have hl : 2*k - 1 ≤ l := by
    unfold l startY
    split <;> omega
  have far : 4 ≤ k ∨ k+m ≤ l := by
    unfold l startY
    split <;> omega
  have bounds (x : ℕ) (hx : x ∈ Y) : l ≤ x ∧ x ≤ l+m := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := hb i (hs hi)
    unfold m
    omega
  have clean : NoMid Y := by
    intro x hx y hy z hz he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    have := hf i (hs hi) j (hs hj) r (hs hr) (by omega)
    omega
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · have eq : Y.card = B.card :=
      Finset.card_image_of_injective _ (by intro x y hxy; exact Nat.add_left_cancel hxy)
    exact eq.trans htB
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    have := Finset.mem_range.mp hx
    have := (bounds x hy).1
    omega
  · intro x hx
    apply Finset.mem_range.mpr
    change x < l+m+1
    rcases Finset.mem_union.mp hx with small | large
    · have := Finset.mem_range.mp small
      omega
    · have := (bounds x large).2
      omega
  · intro S hS
    constructor
    · intro free contains
      apply free 0 1 (by decide)
      intro i hi
      simpa only [Nat.mul_one, Nat.zero_add] using contains (Finset.mem_range.mpr hi)
    · intro hmiss a d hd run
      obtain ⟨rfl, rfl⟩ := unique_run k l m hk hl far Y bounds clean a d hd
        (fun i hi => hS (run i hi))
      apply hmiss
      intro i hi
      simpa only [Nat.mul_one, Nat.zero_add] using run i (Finset.mem_range.mp hi)

theorem context (k t : ℕ) (hk : 3 ≤ k) :
    ∃ Y : Finset ℕ, Y.card = t ∧ Disjoint (Finset.range k) Y ∧
      ∀ S : Finset ℕ, S ⊆ Finset.range k ∪ Y →
        (Free k S ↔ ¬ Finset.range k ⊆ S) := by
  obtain ⟨Y, hc, hd, _, hs⟩ :=
    context_bounded k t t hk (Nat.le_of_lt (Nat.lt_two_pow_self))
  exact ⟨Y, hc, hd, hs⟩

#print axioms EdgeTransfer.context_bounded
#print axioms EdgeTransfer.context

end EdgeTransfer
