import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Extremal counts on finite intervals

The interval of length `n` is `{0, ..., n-1}`. A forbidden progression has
positive step and all `k` terms in the set. Explicit start membership only
affects the unused convention at length zero.
-/

namespace APBudget
open Finset

def Free (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ S → (∀ i : ℕ, i < k → a + i*d ∈ S) → False

theorem free_empty (k : ℕ) : Free k ∅ := by
  intro a d hd ha
  simp at ha

private theorem has_optimum (k n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ Free k S ∧
      ∀ T : Finset ℕ, T ⊆ range n → Free k T → T.card ≤ S.card := by
  classical
  let P := (range n).powerset.filter (Free k)
  have hP : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), free_empty k⟩⟩
  obtain ⟨S, hS, maxS⟩ := exists_max_image P Finset.card hP
  obtain ⟨hS₁,hS₂⟩ := mem_filter.mp hS
  exact ⟨S,mem_powerset.mp hS₁,hS₂, fun T hT hF =>
    maxS T (mem_filter.mpr ⟨mem_powerset.mpr hT,hF⟩)⟩

/-- Largest cardinality of a k-AP-free subset of a length-n interval. -/
noncomputable def rk (k n : ℕ) : ℕ := (has_optimum k n).choose.card

theorem rk_attained (k n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ Free k S ∧ S.card = rk k n :=
  ⟨_, (has_optimum k n).choose_spec.1, (has_optimum k n).choose_spec.2.1, rfl⟩

theorem card_le_rk {k n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) (hF : Free k S) :
    S.card ≤ rk k n :=
  (has_optimum k n).choose_spec.2.2 S hS hF

theorem rk_le (k n : ℕ) : rk k n ≤ n := by
  obtain ⟨S,hS,_,rfl'⟩ := rk_attained k n
  simpa only [rfl', card_range] using card_le_card hS

@[simp] theorem rk_zero (k : ℕ) : rk k 0 = 0 := Nat.eq_zero_of_le_zero (rk_le k 0)

theorem rk_pos {k n : ℕ} (hk : 3 ≤ k) (hn : 0 < n) : 0 < rk k n := by
  have hS : ({0} : Finset ℕ) ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hn)
  have hF : Free k {0} := by
    intro a d hd _ hall
    have h := hall 1 (by omega)
    simp only [mem_singleton,one_mul] at h
    omega
  have ht := card_le_rk hS hF
  rw [card_singleton] at ht
  exact ht

theorem rk_mono (k : ℕ) : Monotone (rk k) := by
  intro m n h
  obtain ⟨S,hS,hF,hc⟩ := rk_attained k m
  rw [← hc]
  exact card_le_rk (fun x hx => mem_range.mpr ((mem_range.mp (hS hx)).trans_le h)) hF

/-- Pullback to indices along any positive-step progression. -/
theorem trace_card_le {k : ℕ} {S : Finset ℕ} (h : Free k S) (a d m : ℕ) (hd : 0 < d) :
    ((range m).filter (fun i => a + i*d ∈ S)).card ≤ rk k m := by
  apply card_le_rk (filter_subset _ _)
  intro b e he hb hall
  apply h (a+b*d) (e*d) (Nat.mul_pos he hd) (mem_filter.mp hb).2
  intro i hi
  rw [show a + b*d + i*(e*d) = a + (b+i*e)*d by ring]
  exact (mem_filter.mp (hall i hi)).2

theorem rk_add (k m n : ℕ) : rk k (m+n) ≤ rk k m + rk k n := by
  obtain ⟨S,hS,hF,hc⟩ := rk_attained k (m+n)
  have hL : (S.filter (fun i => i < m)).card ≤ rk k m := by
    apply card_le_rk (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
    intro a d hd ha hall
    exact hF a d hd (mem_filter.mp ha).1 (fun i hi => (mem_filter.mp (hall i hi)).1)
  have hR : (S.filter (fun i => ¬i < m)).card ≤ rk k n := by
    apply le_trans _ (trace_card_le hF m 1 n (by decide))
    apply card_le_card_of_injOn (fun i => i - m)
    · intro i hi
      change i - m ∈ (range n).filter (fun j => m + j*1 ∈ S)
      obtain ⟨hiS,hiM⟩ := mem_filter.mp hi
      have hiN := mem_range.mp (hS hiS)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by
        rwa [mul_one, Nat.add_sub_of_le (by omega : m ≤ i)]⟩
    · intro i hi j hj h
      have hiM := (mem_filter.mp hi).2
      have hjM := (mem_filter.mp hj).2
      change i - m = j - m at h
      omega
  rw [← hc, ← card_filter_add_card_filter_not (s := S) (fun i => i < m)]
  exact Nat.add_le_add hL hR

/-- A bounded low digit prevents a reversal of the high digits. -/
private theorem high_le {b u v p q : ℕ} (hq : q < b) (h : b*u+p ≤ b*v+q) : u ≤ v := by
  by_contra hh
  have hl := Nat.mul_le_mul_left b (show v+1 ≤ u by omega)
  rw [Nat.mul_succ] at hl
  omega

private theorem unique_digits {b u v p q : ℕ} (hp : p < b) (hq : q < b)
    (h : b*u+p = b*v+q) : u = v ∧ p = q := by
  have e := le_antisymm (high_le hq h.le) (high_le hp h.ge)
  subst v
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- If consecutive terms have constant positive difference, freeness fails. -/
private theorem no_rise {S : Finset ℕ} {k : ℕ} (hk : 3 ≤ k) (hf : Free k S)
    (f : ℕ → ℕ) (hmem : ∀ i, i < k → f i ∈ S)
    (hstep : ∀ i, i+1 < k → f 0 + f (i+1) = f 1 + f i) : f 1 ≤ f 0 := by
  by_contra h
  apply hf (f 0) (f 1 - f 0) (by omega) (hmem 0 (by omega))
  intro i hi
  have aux : f 0 + i * (f 1 - f 0) = f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have eq := hstep i hi
      have prev := ih (by omega)
      rw [Nat.succ_mul]
      omega
  rw [aux]
  exact hmem i hi

/-- Each progression would project to two sequences of constant differences.
The first step has to increase in at least one coordinate. -/
private theorem free_digits {k n b : ℕ} {S T : Finset ℕ} (hk : 3 ≤ k) (hb : 2*n ≤ b+1)
    (hs : Free k S) (ht : Free k T) (hT : T ⊆ range n) :
    Free k ((S ×ˢ T).image (fun x => b*x.1+x.2)) := by
  intro a d hd _ hall
  have ex (i : ℕ) (hi : i < k) :
      ∃ x : ℕ × ℕ, x ∈ S ×ˢ T ∧ b*x.1+x.2 = a + i*d := mem_image.mp (hall i hi)
  let p (i : ℕ) := if hi : i < k then (ex i hi).choose else (0,0)
  have hp (i : ℕ) (hi : i < k) :
      p i ∈ S ×ˢ T ∧ b*(p i).1+(p i).2 = a + i*d := by
    simp only [p, dite_eq_left hi]
    exact (ex i hi).choose_spec
  have low (i : ℕ) (hi : i < k) : (p i).2 < n :=
    mem_range.mp (hT (mem_product.mp (hp i hi).1).2)
  have hp0 := (hp 0 (by omega)).2
  have hp1 := (hp 1 (by omega)).2
  simp only [Nat.zero_mul, Nat.add_zero] at hp0
  simp only [Nat.one_mul] at hp1
  have low0 := low 0 (by omega)
  have low1 := low 1 (by omega)
  have step (i : ℕ) (hi : i+1 < k) :
      (p 0).1 + (p (i+1)).1 = (p 1).1 + (p i).1 ∧
      (p 0).2 + (p (i+1)).2 = (p 1).2 + (p i).2 := by
    have e := (hp i (by omega)).2
    have e' := (hp (i+1) hi).2
    have li := low i (by omega)
    have li' := low (i+1) hi
    rw [Nat.succ_mul] at e'
    apply unique_digits (b := b) (by omega) (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have h₁ := no_rise hk hs (fun i => (p i).1)
    (fun i hi => (mem_product.mp (hp i hi).1).1) (fun i hi => (step i hi).1)
  have h₂ := no_rise hk ht (fun i => (p i).2)
    (fun i hi => (mem_product.mp (hp i hi).1).2) (fun i hi => (step i hi).2)
  have hle := Nat.add_le_add (Nat.mul_le_mul_left b h₁) h₂
  rw [hp0,hp1] at hle
  omega

/-- Concatenate two free blocks using any radix at least `2*n-1`. -/
theorem rk_radix {k : ℕ} (hk : 3 ≤ k) (m n b : ℕ) (hb : 2*n ≤ b+1) :
    rk k m * rk k n ≤ rk k (m*b) := by
  obtain ⟨S,hS,hs,cs⟩ := rk_attained k m
  obtain ⟨T,hT,ht,ct⟩ := rk_attained k n
  let enc : ℕ × ℕ → ℕ := fun x => b*x.1+x.2
  have lo (x : ℕ × ℕ) (hx : x ∈ S ×ˢ T) : x.2 < b := by
    have he := mem_range.mp (hT (mem_product.mp hx).2)
    omega
  have hinj : Set.InjOn enc ↑(S ×ˢ T) := by
    intro x hx y hy heq
    have h := unique_digits (lo x hx) (lo y hy) heq
    exact Prod.ext h.1 h.2
  have hsub : (S ×ˢ T).image enc ⊆ range (m*b) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h := mem_range.mp (hS (mem_product.mp hx).1)
    have hu := Nat.mul_le_mul_left b (show x.1+1 ≤ m from h)
    rw [Nat.mul_succ, Nat.mul_comm b m] at hu
    exact mem_range.mpr (lt_of_lt_of_le (Nat.add_lt_add_left (lo x hx) _) hu)
  rw [← cs, ← ct, ← card_product, ← card_image_of_injOn hinj]
  exact card_le_rk hsub (free_digits hk hb hs ht hT)

theorem rk_mul {k : ℕ} (hk : 3 ≤ k) (m n : ℕ) :
    rk k m * rk k n ≤ rk k (m * (2*n)) :=
  rk_radix hk m n (2*n) (by omega)

theorem rk_two {k : ℕ} (hk : 3 ≤ k) : rk k 2 = 2 := by
  have h : Free k (range 2) := by
    intro a d hd _ hall
    have h2 := mem_range.mp (hall 2 (by omega))
    omega
  have h' := card_le_rk (Finset.Subset.refl (range 2)) h
  rw [card_range] at h'
  exact le_antisymm (rk_le _ _) h'

/-- Replace every chosen point x by the two residues 3x, 3x+1. -/
theorem rk_three {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : 2*rk k n ≤ rk k (3*n) := by
  have h := rk_radix hk n 2 3 (by decide)
  rwa [rk_two hk, Nat.mul_comm n 3, Nat.mul_comm (rk k n) 2] at h

end APBudget

#print axioms APBudget.free_empty
#print axioms APBudget.rk_attained
#print axioms APBudget.card_le_rk
#print axioms APBudget.rk_le
#print axioms APBudget.rk_zero
#print axioms APBudget.rk_pos
#print axioms APBudget.rk_mono
#print axioms APBudget.trace_card_le
#print axioms APBudget.rk_add
#print axioms APBudget.rk_radix
#print axioms APBudget.rk_mul
#print axioms APBudget.rk_two
#print axioms APBudget.rk_three
