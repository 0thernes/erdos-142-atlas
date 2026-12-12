-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026
import Extension
import Survival

/-! Low extension counts in a covered family of independent sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset
namespace Bulk
variable {α : Type} [DecidableEq α]
variable (P : Finset α → Prop) [DecidablePred P]

def blocked (C A : Finset α) := (C \ A).filter (fun x => ¬ P (insert x A))

def poor (U : Finset α) (k R b : ℕ) :=
  (level U P k).filter fun A => (addable U P A).card < R - k - 6*b

theorem splitCount (C A : Finset α) (h : A ⊆ C) :
    (addable C P A).card + (blocked P C A).card = C.card - A.card := by
  rw [← card_sdiff_of_subset h]
  exact card_filter_add_card_filter_not _

/-- A marked j-subset can be extended only with its legal singletons. -/
theorem completions {C Y : Finset α} {j k R b : ℕ} (hC : C.card = R)
    (hy : Y ∈ C.powersetCard j) (h : b ≤ (blocked P C Y).card)
    (down : ∀ A B, A ⊆ B → P B → P A) :
    ((level C P k).filter fun A => Y ⊆ A).card ≤ (R-j-b).choose (k-j) := by
  obtain ⟨ys,yl⟩ := mem_powersetCard.mp hy
  have len := splitCount P C Y ys
  rw [hC, yl] at len
  apply Nat.le_trans _ (Nat.choose_le_choose (k-j)
    (show (addable C P Y).card ≤ R-j-b by omega))
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun A => A \ Y)
  · intro A ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨ac,al⟩ := mem_powersetCard.mp h₃
    apply mem_powersetCard.mpr
    refine ⟨?_, by rw [card_sdiff_of_subset h₂,al,yl]⟩
    intro x hx
    obtain ⟨xa,xy⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ac xa,xy⟩,
      down _ _ (insert_subset xa h₂) h₄⟩
  · intro A ha B hb e
    have ya := (mem_filter.mp ha).2
    have yb := (mem_filter.mp hb).2
    exact (sdiff_union_of_subset ya).symm.trans
      ((congrArg (fun Z => Z ∪ Y) e).trans (sdiff_union_of_subset yb))

/-- The local bound counts only globally poor sets lying in C. -/
theorem oneContainer {C U : Finset α} {k R j b : ℕ} (hc : C ⊆ U) (hR : C.card = R)
    (hk : 0 < k) (hb : 0 < b) (hj : 3 * (k-j) ≤ k)
    (down : ∀ A B, A ⊆ B → P B → P A)
    (pair : ∀ {A : Finset α} {x}, P A → x ∉ A → ¬ P (insert x A) →
      ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ ∀ B : Finset α, y ∈ B → z ∈ B → ¬ P (insert x B)) :
    ((poor P U k R b).filter fun A => A ⊆ C).card * k.choose j ≤
      5 * R.choose j * (R-j-b).choose (k-j) := by
  classical
  let F := (poor P U k R b).filter fun A => A ⊆ C
  let W := (C.powersetCard j).filter fun Y => b ≤ (blocked P C Y).card
  have Fmem {A} (ha : A ∈ F) : A ⊆ C ∧ A.card = k ∧ P A ∧
      (addable U P A).card < R-k-6*b := by
    obtain ⟨hpoor,hs⟩ := mem_filter.mp ha
    obtain ⟨hl,he⟩ := mem_filter.mp hpoor
    exact ⟨hs,(mem_powersetCard.mp (mem_filter.mp hl).1).2,(mem_filter.mp hl).2,he⟩
  have low : ∀ A ∈ F, k.choose j ≤ 5 * (W.filter (fun Y => Y ⊆ A)).card := by
    intro A ha
    obtain ⟨hs,hlen,hp,he⟩ := Fmem ha
    have sub : addable C P A ⊆ addable U P A := by
      intro x hx
      obtain ⟨hxa,hpa⟩ := mem_filter.mp hx
      obtain ⟨xc,xa⟩ := mem_sdiff.mp hxa
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc xc,xa⟩,hpa⟩
    have eq := splitCount P C A hs
    rw [hR,hlen] at eq
    have lb : 6*b ≤ (blocked P C A).card := by
      have := card_le_card sub
      omega
    obtain ⟨D,hD⟩ := powersetCard_nonempty.mpr lb
    obtain ⟨ds,dl⟩ := mem_powersetCard.mp hD
    have w : ∀ x ∈ D, ∃ y ∈ A, ∃ z ∈ A, ∀ Y : Finset α,
        Y ⊆ A → y ∈ Y → z ∈ Y → x ∈ blocked P C Y := by
      intro x hx
      obtain ⟨hxa,hn⟩ := mem_filter.mp (ds hx)
      obtain ⟨xc,xa⟩ := mem_sdiff.mp hxa
      obtain ⟨y,hy,z,hz,_,hw⟩ := pair hp xa hn
      exact ⟨y,hy,z,hz,fun Y ys yy zy => mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨xc,fun t => xa (ys t)⟩,hw Y yy zy⟩⟩
    apply (manyMarks hk hb hlen dl hj (blocked P C) w).trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro Y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨powersetCard_mono hs h₁,h₂⟩,
      (mem_powersetCard.mp h₁).1⟩
  have up : ∀ Y ∈ W, (F.filter (fun A => Y ⊆ A)).card ≤ (R-j-b).choose (k-j) := by
    intro Y hy
    obtain ⟨yc,ym⟩ := mem_filter.mp hy
    apply Nat.le_trans _ (completions P hR yc ym down)
    apply card_le_card
    intro A ha
    obtain ⟨ha,sub⟩ := mem_filter.mp ha
    obtain ⟨ac,al,hp,_⟩ := Fmem ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ac,al⟩,hp⟩,sub⟩
  have wc : W.card ≤ R.choose j := by
    have h := card_filter_le (C.powersetCard j) (fun Y => b ≤ (blocked P C Y).card)
    rwa [card_powersetCard,hR] at h
  have L := sum_le_sum low
  have H := sum_le_sum up
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, switchCount F W (fun A Y => Y ⊆ A)] at L
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at H
  rw [Nat.mul_assoc 5]
  exact L.trans (Nat.mul_le_mul_left _ (H.trans (Nat.mul_le_mul_right _ wc)))

/-- A finite cover is only required to cover legal k-sets. -/
theorem stepBound {U : Finset α} {k R j b : ℕ} (Cs : Finset (Finset α))
    (sizes : ∀ C ∈ Cs, C ⊆ U ∧ C.card = R)
    (cover : ∀ A ∈ level U P k, ∃ C ∈ Cs, A ⊆ C)
    (hk : 0 < k) (hb : 0 < b) (hj : 3 * (k-j) ≤ k)
    (down : ∀ A B, A ⊆ B → P B → P A)
    (pair : ∀ {A : Finset α} {x}, P A → x ∉ A → ¬ P (insert x A) →
      ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ ∀ B : Finset α, y ∈ B → z ∈ B → ¬ P (insert x B)) :
    (poor P U k R b).card * k.choose j ≤
      5 * Cs.card * R.choose j * (R-j-b).choose (k-j) ∧
    (R-k-6*b) * ((level U P k).card - (poor P U k R b).card) ≤
      (k+1) * (level U P (k+1)).card := by
  let Q := poor P U k R b
  let G := level U P k
  have sub : Q ⊆ G := filter_subset _ _
  constructor
  · let family (C : Finset α) := Q.filter fun A => A ⊆ C
    have qs : Q ⊆ Cs.biUnion family := by
      intro A h
      obtain ⟨C,hc,ha⟩ := cover A (sub h)
      exact mem_biUnion.mpr ⟨C,hc,mem_filter.mpr ⟨h,ha⟩⟩
    have l : Q.card ≤ ∑ C ∈ Cs, (family C).card :=
      (card_le_card qs).trans card_biUnion_le
    apply (Nat.mul_le_mul_right (k.choose j) l).trans
    rw [sum_mul]
    calc
      _ ≤ ∑ _C ∈ Cs, 5 * R.choose j * (R-j-b).choose (k-j) := by
        apply sum_le_sum
        intro C hc
        exact oneContainer P (sizes C hc).1 (sizes C hc).2 hk hb hj down pair
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]; ring
  · rw [← extensions U P k down]
    change (R-k-6*b) * (G.card-Q.card) ≤ _
    have hs : (R-k-6*b) * (G.card-Q.card) = ∑ _A ∈ G \ Q, (R-k-6*b) := by
      simp [card_sdiff_of_subset sub,Nat.mul_comm]
    rw [hs]
    apply Nat.le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show G \ Q ⊆ G from sdiff_subset) (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro A ha
    obtain ⟨hG,hQ⟩ := mem_sdiff.mp ha
    exact Nat.le_of_not_gt (fun h => hQ (mem_filter.mpr ⟨hG,h⟩))

/-- Specialization to subsets of {0,...,n−1} avoiding positive-step triples. -/
theorem tripleStep {n k R j b : ℕ} (Cs : Finset (Finset ℕ))
    (sizes : ∀ C ∈ Cs, C ⊆ range n ∧ C.card = R)
    (cover : ∀ A ∈ level (range n) Free3 k, ∃ C ∈ Cs, A ⊆ C)
    (hk : 0 < k) (hb : 0 < b) (hj : 3 * (k-j) ≤ k) :
    (poor Free3 (range n) k R b).card * k.choose j ≤
      5 * Cs.card * R.choose j * (R-j-b).choose (k-j) ∧
    (R-k-6*b) * ((level (range n) Free3 k).card - (poor Free3 (range n) k R b).card) ≤
      (k+1) * (level (range n) Free3 (k+1)).card :=
  stepBound Free3 Cs sizes cover hk hb hj free3_down pair_witness

#print axioms completions
#print axioms oneContainer
#print axioms stepBound
#print axioms tripleStep
end Bulk
