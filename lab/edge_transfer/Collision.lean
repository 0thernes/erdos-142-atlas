/- SPDX-License-Identifier: Apache-2.0
   A near-extremal isolated interval in an arbitrary progression-free host. -/
import Context
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace EdgeTransfer
open Finset

def block (k a : ℕ) : Finset ℕ := (range k).image (fun i => a+i)

theorem mem_block {k a x : ℕ} : x ∈ block k a ↔ a ≤ x ∧ x < a+k := by
  simp only [block, mem_image, mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩
    omega
  · intro h
    exact ⟨x-a, by omega, by omega⟩

theorem card_block (k a : ℕ) : (block k a).card = k := by
  unfold block
  rw [card_image_of_injective _ (by intro x y hxy; exact Nat.add_left_cancel hxy), card_range]

/-- All ordered pairs of B and all positions inside the new interval.
The first component records the start a, the second an old site to discard.
Truncated subtraction can only add spurious labels. -/
def labels (k : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  let P := (B ×ˢ B) ×ˢ range k
  P.image (fun z => (2*z.1.1-z.1.2-z.2, z.1.1)) ∪
  P.image (fun z => ((z.1.1+z.1.2)/2-z.2, z.1.1))

theorem label_bound (k : ℕ) (B : Finset ℕ) :
    (labels k B).card ≤ 2 * ((B.card * B.card) * k) := by
  unfold labels
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp only [card_product, card_range]
  omega

def bad (k a : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter (fun x => (a,x) ∈ labels k B)

def keep (k a : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (B \ bad k a B).filter (fun x => x+k ≤ a ∨ a+2*k ≤ x)

theorem keep_spec {k a x : ℕ} {B : Finset ℕ} (hx : x ∈ keep k a B) :
    x ∈ B ∧ (a,x) ∉ labels k B ∧ (x+k ≤ a ∨ a+2*k ≤ x) := by
  obtain ⟨hs, hr⟩ := mem_filter.mp hx
  obtain ⟨hb, hn⟩ := mem_sdiff.mp hs
  exact ⟨hb, fun h => hn (mem_filter.mpr ⟨hb, h⟩), hr⟩

theorem keep_cost (k a : ℕ) (B : Finset ℕ) :
    B.card ≤ (keep k a B).card + (bad k a B).card + 3*k := by
  have sub : B ⊆ keep k a B ∪ bad k a B ∪ block (3*k) (a-k) := by
    intro x hx
    by_cases h : x ∈ bad k a B
    · exact mem_union_left _ (mem_union_right _ h)
    by_cases g : x+k ≤ a ∨ a+2*k ≤ x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩, g⟩))
    · exact mem_union_right _ (mem_block.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_block] at le
  exact le.trans (Nat.add_le_add_right (card_union_le _ _) _)

private theorem endpoint {k a x y z : ℕ} {B : Finset ℕ}
    (hx : x ∈ keep k a B) (hy : y ∈ keep k a B) (hz : z ∈ block k a)
    (he : 2*x = y+z) : False := by
  obtain ⟨hb, hn, _⟩ := keep_spec hx
  have hyb := (keep_spec hy).1
  have hs := mem_block.mp hz
  apply hn
  apply mem_union_left
  exact mem_image.mpr ⟨((x,y),z-a), mem_product.mpr
    ⟨mem_product.mpr ⟨hb,hyb⟩, mem_range.mpr (by omega)⟩,
    Prod.ext (show 2*x-y-(z-a) = a by omega) rfl⟩

private theorem middle {k a x y z : ℕ} {B : Finset ℕ}
    (hx : x ∈ keep k a B) (hy : y ∈ keep k a B) (hz : z ∈ block k a)
    (he : x+y = 2*z) : False := by
  obtain ⟨hb, hn, _⟩ := keep_spec hx
  have hyb := (keep_spec hy).1
  have hs := mem_block.mp hz
  apply hn
  apply mem_union_right
  exact mem_image.mpr ⟨((x,y),z-a), mem_product.mpr
    ⟨mem_product.mpr ⟨hb,hyb⟩, mem_range.mpr (by omega)⟩,
    Prod.ext (show (x+y)/2-(z-a) = a by omega) rfl⟩

/-- No consecutive triple in the enlarged set can mix the two parts. -/
private theorem pure_triple {k a x y z : ℕ} {B : Finset ℕ}
    (hx : x ∈ block k a ∪ keep k a B)
    (hy : y ∈ block k a ∪ keep k a B)
    (hz : z ∈ block k a ∪ keep k a B)
    (he : x+z = 2*y) :
    (x ∈ block k a ↔ y ∈ block k a) ∧ (y ∈ block k a ↔ z ∈ block k a) := by
  rcases mem_union.mp hx with u | u <;>
    rcases mem_union.mp hy with v | v <;>
    rcases mem_union.mp hz with w | w
  · exact ⟨iff_of_true u v, iff_of_true v w⟩
  · have := mem_block.mp u
    have := mem_block.mp v
    have := (keep_spec w).2.2
    omega
  · have := mem_block.mp u
    have := (keep_spec v).2.2
    have := mem_block.mp w
    omega
  · exact (endpoint v w u (by omega)).elim
  · have := (keep_spec u).2.2
    have := mem_block.mp v
    have := mem_block.mp w
    omega
  · exact (middle u w v he).elim
  · exact (endpoint v u w (by omega)).elim
  · have := (keep_spec u).2.2
    have := (keep_spec v).2.2
    have := (keep_spec w).2.2
    simp only [mem_block]
    omega

theorem isolated {k a : ℕ} {B : Finset ℕ} (hk : 3 ≤ k) (hb : Free k B)
    {S : Finset ℕ} (hs : S ⊆ block k a ∪ keep k a B) :
    Free k S ↔ ¬ block k a ⊆ S := by
  constructor
  · intro h contains
    apply h a 1 (by decide)
    intro i hi
    rw [Nat.mul_one]
    exact contains (mem_block.mpr (by omega))
  intro hmiss u d hd hrun
  let p (i : ℕ) := u+i*d
  have at_site (i : ℕ) (hi : i < k) : p i ∈ block k a ∪ keep k a B :=
    hs (hrun i hi)
  have triple (i : ℕ) (hi : i+2 < k) :
      (p i ∈ block k a ↔ p (i+1) ∈ block k a) ∧
      (p (i+1) ∈ block k a ↔ p (i+2) ∈ block k a) := by
    apply pure_triple (at_site i (by omega)) (at_site (i+1) (by omega)) (at_site (i+2) hi)
    simp only [p, Nat.add_mul, Nat.one_mul]
    omega
  have same (i : ℕ) (hi : i < k) : p i ∈ block k a ↔ p 0 ∈ block k a := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      have prev := ih (by omega)
      cases i with
      | zero => exact (triple 0 (by omega)).1.symm
      | succ j => exact (triple j (by omega)).2.symm.trans prev
  by_cases h : p 0 ∈ block k a
  · have init := mem_block.mp h
    have last := mem_block.mp ((same (k-1) (by omega)).mpr h)
    simp only [p, Nat.zero_mul, Nat.add_zero] at init last
    have one : d = 1 := by
      by_contra hn
      have := Nat.mul_le_mul_left (k-1) (show 2 ≤ d by omega)
      omega
    rw [one, Nat.mul_one] at last
    have start : u = a := by omega
    apply hmiss
    intro x hx
    have hh := mem_block.mp hx
    have hx' := hrun (x-a) (by omega)
    rwa [one, Nat.mul_one, start, Nat.add_sub_of_le hh.1] at hx'
  · apply hb u d hd
    intro i hi
    have hy := (mem_union.mp (at_site i hi)).resolve_left (fun hi' => h ((same i hi).mp hi'))
    exact (keep_spec hy).1

theorem total_bad (k r : ℕ) (B : Finset ℕ) :
    ∑ a ∈ range r, (bad k a B).card ≤ 2 * ((B.card * B.card) * k) := by
  let C := labels k B
  have per (a : ℕ) : (bad k a B).card ≤ (C.filter (fun z => z.1 = a)).card := by
    apply card_le_card_of_injOn (fun x => (a,x))
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
    · exact fun x _ y _ h => congrArg Prod.snd h
  calc
    _ ≤ ∑ a ∈ range r, (C.filter (fun z => z.1 = a)).card :=
      Finset.sum_le_sum (fun a _ => per a)
    _ = (C.filter (fun z => z.1 ∈ range r)).card :=
      sum_card_fiberwise_eq_card_filter C (range r) Prod.fst
    _ ≤ C.card := card_filter_le _ _
    _ ≤ _ := label_bound k B

theorem small_fiber (k r : ℕ) (hr : 0 < r) (B : Finset ℕ) :
    ∃ a < r, (bad k a B).card ≤ 2 * ((B.card * B.card) * k) / r := by
  let M := 2 * ((B.card * B.card) * k)
  by_contra hn
  have h (a : ℕ) (ha : a ∈ range r) : M / r + 1 ≤ (bad k a B).card := by
    exact Nat.lt_of_not_ge (fun hle => hn ⟨a, mem_range.mp ha, hle⟩)
  have le := (Finset.sum_le_sum h).trans (total_bad k r B)
  have smul (i j : ℕ) : i • j = j*i := by
    induction i with
    | zero => rw [zero_nsmul, Nat.mul_zero]
    | succ i ih => rw [succ_nsmul, ih, Nat.mul_succ]
  rw [sum_const, card_range, smul] at le
  exact Nat.not_lt_of_ge le ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (M/r)))

/-- Choose a new consecutive progression and retain almost the entire old host.
The estimate is uniform over all free B, including a maximizing B. -/
theorem collision {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    (B : Finset ℕ) (hB : B ⊆ range n) (hb : Free k B) :
    ∃ a : ℕ, ∃ Y : Finset ℕ, a+k ≤ n ∧ Y ⊆ B ∧
      Disjoint (block k a) Y ∧ block k a ∪ Y ⊆ range n ∧
      B.card ≤ Y.card + 2 * ((B.card * B.card) * k) / (n-k+1) + 3*k ∧
      ∀ S : Finset ℕ, S ⊆ block k a ∪ Y → (Free k S ↔ ¬ block k a ⊆ S) := by
  obtain ⟨a, ha, hc⟩ := small_fiber k (n-k+1) (by omega) B
  refine ⟨a, keep k a B, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ hx => (keep_spec hx).1
  · apply disjoint_left.mpr
    intro x hx hy
    have := mem_block.mp hx
    have := (keep_spec hy).2.2
    omega
  · intro x hx
    rcases mem_union.mp hx with he | hy
    · have := mem_block.mp he
      exact mem_range.mpr (by omega)
    · exact hB (keep_spec hy).1
  · have := keep_cost k a B
    omega
  · exact fun _ hs => isolated hk hb hs

#print axioms EdgeTransfer.total_bad
#print axioms EdgeTransfer.collision

end EdgeTransfer
