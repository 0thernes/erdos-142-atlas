/- SPDX-License-Identifier: Apache-2.0
   Finite rank-k cover inequality. Based on Tianchi Yang, "Hypergraph containers
   with deferred constraints: counting sets without arithmetic progressions",
   Lemma 5.1. This proof branches on a single vertex of a distinguished edge. -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Ring.Nat

namespace E1.Cover
open Finset
variable {V : Type*} [DecidableEq V]

/-- Allowed covers use vertices of U. Edges need not be subsets of U,
    since vertices previously declared absent are no longer available. -/
def covers (U : Finset V) (F : Finset (Finset V)) :=
  U.powerset.filter fun s => ∀ e ∈ F, ∃ x ∈ e, x ∈ s

theorem mem_covers {U s : Finset V} {F : Finset (Finset V)} :
    s ∈ covers U F ↔ s ⊆ U ∧ ∀ e ∈ F, ∃ x ∈ e, x ∈ s := by
  simp only [covers, mem_filter, mem_powerset]

private theorem combine (a b X Y l : ℕ) (ha : a * X ≤ Y)
    (hb : b * X * 2^l ≤ Y * (2^l - 1)) :
    (a+b) * X * 2^(l+1) ≤ Y * 2 * (2^(l+1) - 1) := by
  have h := Nat.mul_le_mul_right (2^l) ha
  have hp := Nat.mul_le_mul_left Y (show 1 ≤ 2^l from Nat.two_pow_pos l)
  rw [Nat.mul_one] at hp
  rw [Nat.mul_sub, Nat.mul_one] at hb
  rw [Nat.add_mul, pow_succ, ← Nat.mul_assoc, Nat.add_mul,
    Nat.mul_sub, Nat.mul_one]
  rw [show Y * 2 * (2^l * 2) = Y * 2^l * 2 * 2 by ac_rfl]
  omega

private theorem has_edge (U : Finset V) (F : Finset (Finset V)) (u : ℕ)
    (low : ∀ s ∈ covers U F, u + 1 ≤ s.card) : F.Nonempty := by
  by_contra h
  have h0 : ∅ ∈ covers U F := mem_covers.mpr
    ⟨empty_subset _, fun e he => (h ⟨e, he⟩).elim⟩
  have := low ∅ h0
  simp at this

/-- With at least u+1 hits needed and a distinguished edge of residual
    size at most l, the first hit has the improved factor 1 - 2^(-l). -/
theorem distinguished (U : Finset V) (F : Finset (Finset V)) (k u l : ℕ)
    (rank : ∀ e ∈ F, e.card ≤ k)
    (low : ∀ s ∈ covers U F, u + 1 ≤ s.card)
    (small : ∃ e ∈ F, (e ∩ U).card ≤ l) :
    (covers U F).card * (2^k)^u * 2^l ≤
      2^U.card * (2^k - 1)^u * (2^l - 1) := by
  induction U using Finset.strongInductionOn generalizing F u l with
  | _ U ih =>
    obtain ⟨e, he, hs⟩ := small
    by_cases h : (e ∩ U).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hxe, hxu⟩ := mem_inter.mp hx
      let T := U.erase x
      let G := F.filter fun f => x ∉ f
      have ht : T ⊂ U := erase_ssubset hxu
      have hc : U.card = T.card + 1 := (card_erase_add_one hxu).symm
      have lift : ∀ s ∈ covers T G, insert x s ∈ covers U F := by
        intro s hsg
        obtain ⟨hst, hsg'⟩ := mem_covers.mp hsg
        refine mem_covers.mpr ⟨insert_subset hxu (Subset.trans hst ht.1), ?_⟩
        intro f hf
        by_cases hxf : x ∈ f
        · exact ⟨x,hxf,mem_insert_self _ _⟩
        · obtain ⟨y, hy, hy'⟩ := hsg' f (mem_filter.mpr ⟨hf,hxf⟩)
          exact ⟨y,hy,mem_insert_of_mem hy'⟩
      have lowG : ∀ s ∈ covers T G, u ≤ s.card := by
        intro s hsg
        have h' := low _ (lift s hsg)
        have hx' : x ∉ s := fun hxs => notMem_erase _ _ ((mem_covers.mp hsg).1 hxs)
        rw [card_insert_of_notMem hx'] at h'
        omega
      have lowF : ∀ s ∈ covers T F, u + 1 ≤ s.card := by
        intro s hsf
        obtain ⟨hst, hsf'⟩ := mem_covers.mp hsf
        exact low s (mem_covers.mpr ⟨Subset.trans hst ht.1, hsf'⟩)
      have split : (covers U F).card ≤ (covers T G).card + (covers T F).card := by
        rw [← card_filter_add_card_filter_not (s := covers U F) (fun s => x ∈ s)]
        apply Nat.add_le_add
        · apply card_le_card_of_injOn (fun s => s.erase x)
          · intro s hsf
            obtain ⟨hsu, cov⟩ := mem_covers.mp (mem_filter.mp hsf).1
            refine mem_covers.mpr ⟨erase_subset_erase x hsu, ?_⟩
            intro f hf
            obtain ⟨hf', hxf⟩ := mem_filter.mp hf
            obtain ⟨y, hy, hy'⟩ := cov f hf'
            exact ⟨y,hy,mem_erase.mpr ⟨fun eq => hxf (eq ▸ hy),hy'⟩⟩
          · intro s hs' t ht' eq
            exact (insert_erase (mem_filter.mp hs').2).symm.trans
              ((congrArg (insert x) eq).trans (insert_erase (mem_filter.mp ht').2))
        · apply card_le_card
          intro s hsf
          obtain ⟨hsu, cov⟩ := mem_covers.mp (mem_filter.mp hsf).1
          refine mem_covers.mpr ⟨?_, cov⟩
          intro y hy
          exact mem_erase.mpr ⟨fun eq => (mem_filter.mp hsf).2 (eq ▸ hy), hsu hy⟩
      have ha : (covers T G).card * (2^k)^u ≤ 2^T.card * (2^k - 1)^u := by
        cases u with
        | zero =>
          simpa only [pow_zero, Nat.mul_one, card_powerset] using
            (show (covers T G).card ≤ T.powerset.card from card_le_card (filter_subset _ _))
        | succ v =>
          have rg : ∀ f ∈ G, f.card ≤ k := fun f hf => rank f (mem_filter.mp hf).1
          obtain ⟨f,hf⟩ := has_edge T G v lowG
          have a := ih T ht G v k rg lowG ⟨f,hf,(card_le_card inter_subset_left).trans (rg f hf)⟩
          rw [pow_succ, pow_succ (2^k - 1), ← Nat.mul_assoc, ← Nat.mul_assoc]
          exact a
      have heq : e ∩ T = (e ∩ U).erase x := by
        ext y
        simp only [T, mem_inter, mem_erase, and_left_comm]
      have hsize := card_erase_add_one hx
      cases l with
      | zero => omega
      | succ j =>
        have hb := ih T ht F u j rank lowF ⟨e,he,by rw [heq]; omega⟩
        refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ split)).trans ?_
        rw [hc, pow_succ 2 T.card, show 2^T.card * 2 * (2^k - 1)^u =
          2^T.card * (2^k - 1)^u * 2 by ac_rfl]
        exact combine _ _ _ _ j ha hb
    · have hz : covers U F = ∅ := by
        apply eq_empty_of_forall_notMem
        intro s hsf
        obtain ⟨hsu, cov⟩ := mem_covers.mp hsf
        obtain ⟨x, hxe, hxs⟩ := cov e he
        exact h ⟨x,mem_inter.mpr ⟨hxe,hsu hxs⟩⟩
      simp [hz]

theorem cover_bound (U : Finset V) (F : Finset (Finset V)) (k t : ℕ)
    (rank : ∀ e ∈ F, e.card ≤ k) (low : ∀ s ∈ covers U F, t ≤ s.card) :
    (covers U F).card * (2^k)^t ≤ 2^U.card * (2^k - 1)^t := by
  cases t with
  | zero =>
    simpa only [pow_zero, Nat.mul_one, card_powerset] using
      (show (covers U F).card ≤ U.powerset.card from card_le_card (filter_subset _ _))
  | succ u =>
    obtain ⟨e,he⟩ := has_edge U F u low
    rw [pow_succ, pow_succ (2^k - 1), ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact distinguished U F k u k rank low ⟨e,he,(card_le_card inter_subset_left).trans (rank e he)⟩

theorem independent_bound (U : Finset V) (F : Finset (Finset V)) (k t : ℕ)
    (inside : ∀ e ∈ F, e ⊆ U) (rank : ∀ e ∈ F, e.card ≤ k)
    (low : ∀ s ∈ covers U F, t ≤ s.card) :
    (U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card * (2^k)^t ≤
      2^U.card * (2^k - 1)^t := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (cover_bound U F k t rank low)
  apply card_le_card_of_injOn (fun s => U \ s)
  · intro s hs
    refine mem_covers.mpr ⟨sdiff_subset, ?_⟩
    intro e he
    obtain ⟨x, hx, hx'⟩ := not_subset.mp ((mem_filter.mp hs).2 e he)
    exact ⟨x,hx,mem_sdiff.mpr ⟨inside e he hx, hx'⟩⟩
  · intro s hs w hw eq
    change U \ s = U \ w at eq
    have hs' := mem_powerset.mp (mem_filter.mp hs).1
    have hw' := mem_powerset.mp (mem_filter.mp hw).1
    ext x
    by_cases hx : x ∈ U
    · simpa only [mem_sdiff,hx,true_and,not_iff_not] using
        (show x ∈ U \ s ↔ x ∈ U \ w by rw [eq])
    · exact iff_of_false (fun h => hx (hs' h)) (fun h => hx (hw' h))

#print axioms cover_bound
#print axioms independent_bound
end E1.Cover
