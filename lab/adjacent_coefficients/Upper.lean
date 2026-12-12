import Extension
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/- SPDX-License-Identifier: MIT OR Apache-2.0
   Alexander Stephen Donahue. The upper step by colex compression. -/

open Finset Finset.Colex
open scoped FinsetFamily

namespace Bulk

variable {n : ℕ}

/-- Add a least remaining member of an initial segment until the size matches. -/
private theorem prefix_of_size {D : Finset (Finset (Fin n))} {s : ℕ}
    (hi : IsInitSeg D s) (t : ℕ) (ht : t ≤ D.card) :
    ∃ C ⊆ D, C.card = t ∧ IsInitSeg C s := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, card_empty, isInitSeg_empty⟩
  | succ t ih =>
    obtain ⟨C, hC, hc, hseg⟩ := ih (by omega)
    have hn : (D \ C).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset hC, hc]
      omega
    obtain ⟨a, ha, hmin⟩ := exists_min_image (D \ C) toColex hn
    obtain ⟨had, hac⟩ := mem_sdiff.mp ha
    have inc : insert a C ⊆ D := insert_subset had hC
    refine ⟨insert a C, inc, by rw [card_insert_of_notMem hac, hc], ?_⟩
    refine ⟨fun b hb => hi.1 (inc hb), ?_⟩
    intro b c hb hlt
    apply mem_insert_of_mem
    rcases mem_insert.mp hb with rfl | hb
    · by_contra no
      exact (not_le_of_gt hlt.1) (hmin c (mem_sdiff.mpr ⟨hi.2 had hlt, no⟩))
    · exact hseg.2 hb hlt

/-- On a fixed ground set, count inclusion edges inside a lower shadow. -/
private theorem local_shadow (S : Finset (Fin n)) (C : Finset (Finset (Fin n))) (k : ℕ)
    (sub : C ⊆ S.powersetCard (k+1)) :
    (k+1)*C.card ≤ (S.card-k)*(∂ C).card := by
  classical
  let P := fun A : Finset (Fin n) => ∃ B ∈ C, A ⊆ B
  have down : ∀ A B, A ⊆ B → P B → P A := by
    rintro A B h ⟨D,hD,hBD⟩
    exact ⟨D,hD,h.trans hBD⟩
  have heq : level S P (k+1) = C := by
    ext A
    constructor
    · intro h
      obtain ⟨hA, B, hB, hAB⟩ := mem_filter.mp h
      have hcard := (mem_powersetCard.mp hA).2
      have hcard' := (mem_powersetCard.mp (sub hB)).2
      rwa [eq_of_subset_of_card_le hAB (by omega)]
    · intro ha
      exact mem_filter.mpr ⟨sub ha, A, ha, Subset.rfl⟩
  have hs : level S P k ⊆ ∂ C := by
    intro A h
    obtain ⟨hA, B, hB, hAB⟩ := mem_filter.mp h
    refine mem_shadow_iff_exists_mem_card_add_one.mpr ⟨B, hB, hAB, ?_⟩
    rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp (sub hB)).2]
  calc
    (k+1)*C.card = ∑ A ∈ level S P k, (addable S P A).card := by
      rw [extensions S P k down, heq]
    _ ≤ ∑ _A ∈ level S P k, (S.card - k) := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
      calc
        _ ≤ (S \ A).card := card_le_card (filter_subset _ _)
        _ = _ := by rw [card_sdiff_of_subset hsub, hcard]
    _ = (S.card-k)*(level S P k).card := by rw [Nat.mul_comm]; exact sum_const_nat fun _ _ => rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hs)

/-- An upper coefficient bound from an integer binomial envelope on the next level.
The arithmetic-progression condition can be replaced by any downward predicate. -/
theorem upperStep (P : Finset (Fin n) → Prop) [DecidablePred P]
    (down : ∀ A B, A ⊆ B → P B → P A) {k U : ℕ} (hU : U ≤ n)
    (cap : (level univ P (k+1)).card ≤ U.choose (k+1)) :
    (k+1)*(level univ P (k+1)).card ≤ (U-k)*(level univ P k).card := by
  classical
  let S : Finset (Fin n) := attachFin (range U) fun i hi =>
    (mem_range.mp hi).trans_le hU
  have size : S.card = U := by simp [S]
  -- Initial-segment argument adapted from Mathlib's
  -- Finset.kruskal_katona_lovasz_form (Mehta and Dillies).
  have init : IsInitSeg (S.powersetCard (k+1)) (k+1) := by
    refine ⟨Set.sized_powersetCard _ _, ?_⟩
    simp_rw [mem_powersetCard]
    rintro A B hA ⟨hAB, hb⟩
    refine ⟨fun t ht => ?_, hb⟩
    unfold S
    rw [mem_attachFin, mem_range]
    have ord : toColex (image Fin.val B) < toColex (image Fin.val A) := by
      rwa [toColex_image_lt_toColex_image Fin.val_strictMono]
    apply Finset.Colex.forall_lt_mono ord.le _ t (mem_image.2 ⟨t, ht, rfl⟩)
    simp_rw [mem_image]
    rintro _ ⟨a, ha, hab⟩
    simpa [S, hab] using hA.1 ha
  let F := level univ P (k+1)
  have uniform : (F : Set (Finset (Fin n))).Sized (k+1) :=
    fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  have bound : F.card ≤ (S.powersetCard (k+1)).card := by
    rwa [card_powersetCard, size]
  obtain ⟨C, hC, hc, initC⟩ := prefix_of_size init F.card bound
  have inc : ∂ F ⊆ level univ P k := by
    intro A h
    obtain ⟨B,hB,hAB,hsize⟩ := mem_shadow_iff_exists_mem_card_add_one.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, Nat.add_right_cancel
      (hsize.symm.trans (uniform hB))⟩, down A B hAB (mem_filter.mp hB).2⟩
  have shadow := (kruskal_katona uniform hc.le initC).trans (card_le_card inc)
  have edge := local_shadow S C k hC
  rw [size, hc] at edge
  exact edge.trans (Nat.mul_le_mul_left _ shadow)

#print axioms upperStep
end Bulk
