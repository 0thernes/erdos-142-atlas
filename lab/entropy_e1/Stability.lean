/- SPDX-License-Identifier: Apache-2.0
   Stability of the rank-k hypergraph cover bound under disjoint pairs. -/
import Cover
import Scalar
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset E1.Cover
namespace E1.Stability
variable {V : Type*} [DecidableEq V]

def q (i : ℕ) : ℚ := 1 - (1/2 : ℚ)^i

theorem q_pos {k : ℕ} (hk : 0 < k) : 0 < q k := by
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hk))

def Traces (U : Finset V) (F L : Finset (Finset V)) : Prop :=
  ∀ e ∈ L, ∃ f ∈ F, f ∩ U = e

def Budget (k : ℕ) (L : Finset (Finset V)) (c : ℚ) : Prop :=
  ∀ (U : Finset V) (F : Finset (Finset V)) (t : ℕ),
    (∀ f ∈ F, f.card ≤ k) → (∀ s ∈ covers U F, t ≤ s.card) → Traces U F L →
    ((covers U F).card : ℚ) ≤ 2^U.card * (q k)^t * c

def Away (e : Finset V) (L : Finset (Finset V)) : Prop :=
  ∀ d ∈ L, ∀ x ∈ e, x ∉ d

theorem base (k : ℕ) : Budget (V := V) k ∅ 1 := by
  intro U F t rank low _
  have h := cover_bound U F k t rank low
  have hp : 1 ≤ (2:ℕ)^k := Nat.two_pow_pos k
  have h' : ((covers U F).card : ℚ) * ((2:ℚ)^k)^t ≤
      2^U.card * ((2:ℚ)^k-1)^t := by
    have m := (Nat.cast_le (α := ℚ)).mpr h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp, Nat.cast_one, Nat.cast_ofNat] using m
  have eq : q k = ((2:ℚ)^k - 1) / 2^k := by
    unfold q
    rw [div_pow, one_pow]
    field_simp
  rw [eq, div_pow, mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h'

private theorem split_count (U : Finset V) (F : Finset (Finset V)) (x : V) :
    (covers U F).card ≤
      (covers (U.erase x) (F.filter fun f => x ∉ f)).card +
      (covers (U.erase x) F).card := by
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

private theorem branch {k : ℕ} (hk : 0 < k) {c d : ℚ} {L M N : Finset (Finset V)}
    (hit : Budget k L c) (miss : Budget k N d) (x : V)
    (occurs : ∃ e ∈ M, x ∈ e) (keep : ∀ e ∈ L, e ∈ M ∧ x ∉ e)
    (res : ∀ e ∈ N, ∃ f ∈ M, f.erase x = e) :
    Budget k M (c / (2 * q k) + d/2) := by
  intro U F t rank low tr
  obtain ⟨e, he, hxe⟩ := occurs
  obtain ⟨f, hf, hfe⟩ := tr e he
  have hxu := (mem_inter.mp (show x ∈ f ∩ U by rwa [hfe])).2
  let T := U.erase x
  let G := F.filter fun g => x ∉ g
  have hc : U.card = T.card + 1 := (card_erase_add_one hxu).symm
  have lowG : ∀ s ∈ covers T G, t - 1 ≤ s.card := by
    intro s hsg
    obtain ⟨hst,hcov⟩ := mem_covers.mp hsg
    have lift : insert x s ∈ covers U F := by
      refine mem_covers.mpr ⟨insert_subset hxu (Subset.trans hst (erase_subset _ _)), ?_⟩
      intro g hg
      by_cases hxg : x ∈ g
      · exact ⟨x,hxg,mem_insert_self _ _⟩
      · obtain ⟨y, hy, hy'⟩ := hcov g (mem_filter.mpr ⟨hg,hxg⟩)
        exact ⟨y,hy,mem_insert_of_mem hy'⟩
    have h' := low _ lift
    have hx' : x ∉ s := fun hxs => notMem_erase _ _ (hst hxs)
    rw [card_insert_of_notMem hx'] at h'
    omega
  have lowF : ∀ s ∈ covers T F, t ≤ s.card := by
    intro s hsf
    obtain ⟨hst, hsf'⟩ := mem_covers.mp hsf
    exact low s (mem_covers.mpr ⟨Subset.trans hst (erase_subset _ _), hsf'⟩)
  have aux : ∀ g : Finset V, g ∩ T = (g ∩ U).erase x := by
    intro g
    ext y
    simp only [T, mem_inter, mem_erase, and_left_comm]
  have trG : Traces T G L := by
    intro a ha
    obtain ⟨hm,hn⟩ := keep a ha
    obtain ⟨g,hg,hga⟩ := tr a hm
    have hng : x ∉ g := fun h => hn (hga ▸ mem_inter.mpr ⟨h,hxu⟩)
    exact ⟨g,mem_filter.mpr ⟨hg,hng⟩,by rw [aux,hga,erase_eq_of_notMem hn]⟩
  have trF : Traces T F N := by
    intro a ha
    obtain ⟨b,hb,hba⟩ := res a ha
    obtain ⟨g,hg,hgb⟩ := tr b hb
    exact ⟨g,hg,by rw [aux,hgb,hba]⟩
  have hhit := hit T G (t-1) (fun g hg => rank g (mem_filter.mp hg).1) lowG trG
  have hmiss := miss T F t rank lowF trF
  have hp := q_pos hk
  have hcp : 0 ≤ c := by
    by_contra! nc
    have hn : 2^T.card * (q k)^(t-1) * c < 0 := mul_neg_of_pos_of_neg (by positivity) nc
    exact (not_lt_of_ge (Nat.cast_nonneg _)) (lt_of_le_of_lt hhit hn)
  have hx : q k^(t-1) * q k ≤ q k^t := by
    cases t with
    | zero =>
      rw [show (0:ℕ) - 1 = 0 by decide,pow_zero,one_mul]
      unfold q
      exact sub_le_self _ (by positivity)
    | succ v => simp [pow_succ]
  have hleft : 2^T.card * q k^(t-1) * c ≤ 2^U.card * q k^t * (c / (2*q k)) := by
    rw [hc, pow_succ 2 T.card]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hx hcp]
  have hright : 2^T.card * q k^t * d = 2^U.card * q k^t * (d / 2) := by
    rw [hc,pow_succ 2 T.card]
    ring
  rw [mul_add]
  have split := (Nat.cast_le (α := ℚ)).mpr (split_count U F x)
  rw [Nat.cast_add] at split
  exact split.trans (add_le_add (hhit.trans hleft) (hmiss.trans_eq hright))

/-- Insert one residual edge, disjoint from all previously protected edges. -/
theorem short {k : ℕ} (hk : 0 < k) {c : ℚ} {L : Finset (Finset V)}
    (baseBound : Budget k L c) (e : Finset V) (sep : Away e L) :
    Budget k (insert e L) (c * q e.card / q k) := by
  induction e using Finset.induction_on with
  | empty =>
    intro U F t _ _ tr
    obtain ⟨f,hf,hf0⟩ := tr ∅ (mem_insert_self _ _)
    have hz : covers U F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hsf
      obtain ⟨hsu,cov⟩ := mem_covers.mp hsf
      obtain ⟨x,hxf,hxs⟩ := cov f hf
      have hx : x ∈ f ∩ U := mem_inter.mpr ⟨hxf,hsu hxs⟩
      rw [hf0] at hx
      exact notMem_empty _ hx
    simp [hz,q]
  | @insert x e hxe ih =>
    have skip : Away e L := fun d hd y hy => sep d hd y (mem_insert_of_mem hy)
    have hn : ∀ d ∈ L, x ∉ d := fun d hd => sep d hd x (mem_insert_self _ _)
    have b := branch (M := insert (insert x e) L) hk baseBound (ih skip) x
      ⟨_,mem_insert_self _ _,mem_insert_self _ _⟩
      (fun d hd => ⟨mem_insert_of_mem hd,hn d hd⟩) (by
        intro d hd
        rcases mem_insert.mp hd with rfl | hm
        · exact ⟨_,mem_insert_self _ _,erase_insert hxe⟩
        · exact ⟨_,mem_insert_of_mem hm,erase_eq_of_notMem (hn d hm)⟩)
    convert b using 1
    rw [card_insert_of_notMem hxe]
    have hp := q_pos hk
    have hq : q (e.card + 1) = (1 + q e.card)/2 := by
      unfold q
      rw [pow_succ]
      ring
    rw [hq]
    field_simp

/-- S is the common part, A and B the two private parts. -/
theorem two {k : ℕ} (hk : 0 < k) {c : ℚ} {L : Finset (Finset V)}
    (baseBound : Budget k L c) (S A B : Finset V)
    (sa : Disjoint S A) (sb : Disjoint S B) (ab : Disjoint A B)
    (ss : Away S L) (aa : Away A L) (bb : Away B L) :
    Budget k (insert (S ∪ A) (insert (S ∪ B) L))
      (c * (q S.card * q k + (1/2 : ℚ)^S.card * q A.card * q B.card) / (q k)^2) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : Away A (insert B L) := by
      intro d hd x hx
      rcases mem_insert.mp hd with rfl | hm
      · exact disjoint_left.mp ab hx
      · exact aa d hm x hx
    rw [empty_union, empty_union]
    have b := short hk (short hk baseBound B bb) A h
    have hp := q_pos hk
    convert b using 1
    rw [card_empty, show q 0 = 0 by norm_num [q]]
    field_simp
    ring
  | @insert x S hxs ih =>
    obtain ⟨hxa,hsa⟩ := disjoint_insert_left.mp sa
    obtain ⟨hxb,hsb⟩ := disjoint_insert_left.mp sb
    have skip : Away S L := fun d hd y hy => ss d hd y (mem_insert_of_mem hy)
    have hn : ∀ d ∈ L, x ∉ d := fun d hd => ss d hd x (mem_insert_self _ _)
    rw [insert_union, insert_union]
    have b := branch (M := insert (insert x (S ∪ A)) (insert (insert x (S ∪ B)) L))
      hk baseBound (ih hsa hsb skip) x ⟨_,mem_insert_self _ _,mem_insert_self _ _⟩
      (fun d hd => ⟨mem_insert_of_mem (mem_insert_of_mem hd),hn d hd⟩) (by
        intro d hd
        rcases mem_insert.mp hd with rfl | hm
        · exact ⟨_,mem_insert_self _ _,erase_insert (by simp [hxs,hxa])⟩
        rcases mem_insert.mp hm with rfl | hm'
        · exact ⟨_,mem_insert_of_mem (mem_insert_self _ _),erase_insert (by simp [hxs,hxb])⟩
        · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem hm'),erase_eq_of_notMem (hn d hm')⟩)
    convert b using 1
    rw [card_insert_of_notMem hxs]
    have hp := q_pos hk
    have hq : q (S.card + 1) = (1 + q S.card)/2 := by
      unfold q
      rw [pow_succ]
      ring
    rw [hq,pow_succ (1/2 : ℚ)]
    field_simp
    ring
/-- Each pair has a shared part S and private parts A and B. Distinct
    pairs have disjoint supports. No isolation from other edges is required. -/
inductive Packing (k : ℕ) : Finset (Finset V) → ℕ → Prop where
  | nil : Packing k ∅ 0
  | cons {L : Finset (Finset V)} {m : ℕ} (prev : Packing k L m)
      (S A B : Finset V) (sa : Disjoint S A) (sb : Disjoint S B) (ab : Disjoint A B)
      (ss : Away S L) (aa : Away A L) (bb : Away B L)
      (hs : 0 < S.card) (hl : S.card < k)
      (ha : A.card = k - S.card) (hb : B.card = k - S.card) :
      Packing k (insert (S ∪ A) (insert (S ∪ B) L)) (m+1)

def gamma (k : ℕ) : ℚ := 1 - (1/2 : ℚ)^k * q (k-1) / (2 * q k^2)

theorem packed {k : ℕ} (hk : 1 < k) {L : Finset (Finset V)} {m : ℕ}
    (pack : Packing k L m) : Budget k L ((gamma k)^m) := by
  have hp : 0 < q k := q_pos (by omega)
  have hg : 0 ≤ gamma k := by
    have h := E1.Scalar.penalty k 1 (by decide) hk
    change q 1 * q k + (1/2:ℚ)^1 * q (k-1)^2 ≤ q k ^ 2 * gamma k at h
    have hq := q_pos (show 0 < 1 by decide)
    exact nonneg_of_mul_nonneg_right (le_trans (by positivity) h) (by positivity)
  induction pack with
  | nil => rw [pow_zero]; exact base k
  | @cons L m prev S A B sa sb ab ss aa bb hs hl ha hb ih =>
    have h := two (by omega) ih S A B sa sb ab ss aa bb
    have h1 := E1.Scalar.penalty k S.card hs hl
    change q S.card * q k + (1/2:ℚ)^S.card * q (k-S.card)^2 ≤ q k^2 * gamma k at h1
    intro U F t rank low tr
    refine le_trans (h U F t rank low tr) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [ha,hb,pow_succ (gamma k) m,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ gamma k ^ m by positivity)]

theorem packed_cover_bound {k : ℕ} (hk : 1 < k) {L : Finset (Finset V)} {m : ℕ}
    (pack : Packing k L m) (U : Finset V) (F : Finset (Finset V)) (t : ℕ)
    (inside : ∀ e ∈ F, e ⊆ U) (sub : L ⊆ F)
    (rank : ∀ e ∈ F, e.card ≤ k) (low : ∀ s ∈ covers U F, t ≤ s.card) :
    ((covers U F).card : ℚ) ≤ 2^U.card * q k^t * gamma k^m := by
  exact packed hk pack U F t rank low (fun e he =>
    ⟨e, sub he, inter_eq_left.mpr (inside e (sub he))⟩)

theorem packed_independent_bound {k : ℕ} (hk : 1 < k) {L : Finset (Finset V)} {m : ℕ}
    (pack : Packing k L m) (U : Finset V) (F : Finset (Finset V)) (t : ℕ)
    (inside : ∀ e ∈ F, e ⊆ U) (sub : L ⊆ F)
    (rank : ∀ e ∈ F, e.card ≤ k) (low : ∀ s ∈ covers U F, t ≤ s.card) :
    ((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℚ) ≤
      2^U.card * q k^t * gamma k^m := by
  refine le_trans ?_ (packed_cover_bound hk pack U F t inside sub rank low)
  apply Nat.cast_le.mpr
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

#print axioms packed_cover_bound
#print axioms packed_independent_bound
end E1.Stability
