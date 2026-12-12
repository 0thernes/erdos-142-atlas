/- SPDX-License-Identifier: Apache-2.0
   A finite entropy cost for imposing crossing edges. No analytic hypotheses. -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

namespace E1
open Finset
variable {V : Type*} [DecidableEq V]

def free (U : Finset V) (F : Finset (Finset V)) : Finset (Finset V) :=
  U.powerset.filter fun s => ∀ f ∈ F, ¬ f ⊆ s

theorem mem_free {U s : Finset V} {F : Finset (Finset V)} :
    s ∈ free U F ↔ s ⊆ U ∧ ∀ f ∈ F, ¬ f ⊆ s := by
  simp only [free, mem_filter, mem_powerset]

/-- To impose e, record the old bits on W, set e to one and its exterior
    neighbours to zero. Every old constraint meeting e has a zero outside e. -/
theorem one_edge (U e W : Finset V) (F : Finset (Finset V))
    (he : e ⊆ U) (hw : e ⊆ W)
    (hit : ∀ f ∈ F, (f ∩ e).Nonempty → ∃ v ∈ f, v ∈ W ∧ v ∉ e)
    (b : ℕ) (hb : W.card ≤ b) :
    (free U (insert e F)).card * 2^b ≤ (free U F).card * (2^b - 1) := by
  let A := free U F
  let B := A.filter (fun s => e ⊆ s)
  let code := fun s : Finset V => ((s \ W) ∪ e, s ∩ W)
  have hcard : A.card ≤ (B ×ˢ W.powerset).card := by
    apply card_le_card_of_injOn code
    · intro s hs
      obtain ⟨hsu, hsf⟩ := mem_free.mp hs
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_free.mpr ⟨?_, ?_⟩,
        subset_union_right⟩, mem_powerset.mpr inter_subset_right⟩
      · exact union_subset (Subset.trans sdiff_subset hsu) he
      · intro f hf hsub
        by_cases hi : (f ∩ e).Nonempty
        · obtain ⟨v, hv, hvw, hve⟩ := hit f hf hi
          exact (mem_sdiff.mp ((mem_union.mp (hsub hv)).resolve_right hve)).2 hvw
        · apply hsf f hf
          intro v hv
          have hn : v ∉ e := fun h => hi ⟨v, mem_inter.mpr ⟨hv,h⟩⟩
          exact (mem_sdiff.mp ((mem_union.mp (hsub hv)).resolve_right hn)).1
    · intro s _ t _ h
      have h1 : (s \ W) ∪ e = (t \ W) ∪ e := congrArg Prod.fst h
      have h2 : s ∩ W = t ∩ W := congrArg Prod.snd h
      ext v
      by_cases hv : v ∈ W
      · simpa only [mem_inter, hv, and_true] using (show v ∈ s ∩ W ↔ v ∈ t ∩ W by rw [h2])
      · have hn : v ∉ e := fun h' => hv (hw h')
        simpa only [mem_union, mem_sdiff, hv, hn, not_false_eq_true, and_true, or_false]
          using (show v ∈ (s \ W) ∪ e ↔ v ∈ (t \ W) ∪ e by rw [h1])
  rw [card_product, card_powerset] at hcard
  have hbound : A.card ≤ B.card * 2^b :=
    hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
  have hpart : B.card + (free U (insert e F)).card = A.card := by
    have eq : free U (insert e F) = A.filter (fun s => ¬ e ⊆ s) := by
      ext s
      simp only [A, mem_filter, mem_free, forall_mem_insert]
      exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
    rw [eq]
    exact card_filter_add_card_filter_not _
  change _ ≤ A.card * _
  rw [Nat.mul_sub, Nat.mul_one]
  have hm := congrArg (fun x : ℕ => x * 2^b) hpart
  simp only [Nat.add_mul] at hm
  omega

/-- Exact multiplicative loss for all added constraints. Each neighbourhood
    certificate may use the final family, so it is valid in any order. -/
theorem crossing (U : Finset V) (F C : Finset (Finset V)) (b : ℕ)
    (cert : ∀ e ∈ C, e ⊆ U ∧ ∃ W : Finset V, e ⊆ W ∧ W.card ≤ b ∧
      ∀ f ∈ F ∪ C, f ≠ e → (f ∩ e).Nonempty → ∃ v ∈ f, v ∈ W ∧ v ∉ e)
    (dis : Disjoint F C) :
    (free U (F ∪ C)).card * (2^b)^C.card ≤ (free U F).card * (2^b - 1)^C.card := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert e C he ih =>
    have hd := disjoint_left.mp dis
    have hs : F ∪ C ⊆ F ∪ insert e C := union_subset_union_right (subset_insert _ _)
    obtain ⟨heu,W,hew,hw,hit⟩ := cert e (mem_insert_self _ _)
    have ne : e ∉ F ∪ C := fun h => (mem_union.mp h).elim
      (fun h' => hd h' (mem_insert_self _ _)) he
    have first := one_edge U e W (F ∪ C) heu hew (fun f hf =>
      hit f (hs hf) (fun eq => ne (eq ▸ hf))) b hw
    have prev := ih (fun f hf => by
      obtain ⟨hfu,T,hft,ht,h⟩ := cert f (mem_insert_of_mem hf)
      exact ⟨hfu,T,hft,ht,fun g hg => h g (hs hg)⟩)
      (disjoint_left.mpr fun _ hf hc => hd hf (mem_insert_of_mem hc))
    rw [union_insert, card_insert_of_notMem he, pow_succ, pow_succ (2^b - 1)]
    calc
      _ = (free U (insert e (F ∪ C))).card * 2^b * (2^b)^C.card := by ac_rfl
      _ ≤ (free U (F ∪ C)).card * (2^b - 1) * (2^b)^C.card :=
        Nat.mul_le_mul_right _ first
      _ = (free U (F ∪ C)).card * (2^b)^C.card * (2^b - 1) := by ac_rfl
      _ ≤ _ := by rw [← Nat.mul_assoc (free U F).card]; exact Nat.mul_le_mul_right _ prev

#print axioms one_edge
#print axioms crossing
end E1
