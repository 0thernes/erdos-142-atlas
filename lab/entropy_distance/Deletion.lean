/- SPDX-License-Identifier: Apache-2.0
   Deletion to a matching. Adapted from the Atlas item 26 packing proof.
   Every residual short edge must be hit. Only full unqueried edges can
   survive in the final matching. -/
import Cover
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

open Finset E1.Cover
namespace E1.Deletion
variable {V : Type*} [DecidableEq V]

def q (i : ℕ) : ℚ := 1 - (1/2 : ℚ)^i

theorem q_pos {k : ℕ} (hk : 0 < k) : 0 < q k := by
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hk))

def Traces (U : Finset V) (F L : Finset (Finset V)) : Prop :=
  ∀ e ∈ L, ∃ f ∈ F, f ∩ U = e


/-- Deleting S discards every edge meeting S. Edges that survive must
    be disjoint, of full size, and contained in the unqueried part U. -/
def Far (k : ℕ) (U : Finset V) (F : Finset (Finset V)) (m : ℕ) : Prop :=
  ∀ S ⊆ U, (∀ f ∈ F, Disjoint f S → f ⊆ U ∧ f.card = k) →
    (∀ f ∈ F, Disjoint f S → ∀ a ∈ F, Disjoint a S → f ≠ a → Disjoint f a) →
    m ≤ S.card

def Budget (k : ℕ) (g : ℚ) (m : ℕ) (L : Finset (Finset V)) (c : ℚ) : Prop :=
  ∀ (U : Finset V) (F : Finset (Finset V)) (t : ℕ),
    (∀ f ∈ F, f.card ≤ k) → (∀ s ∈ covers U F, t ≤ s.card) →
    Far k U F m → Traces U F L →
    ((covers U F).card : ℚ) ≤ 2^U.card * (q k)^t * g^m * c

def Away (e : Finset V) (L : Finset (Finset V)) : Prop :=
  ∀ d ∈ L, ∀ x ∈ e, x ∉ d

theorem base (k : ℕ) (g : ℚ) : Budget (V := V) k g 0 ∅ 1 := by
  intro U F t rank low _ _
  rw [pow_zero, mul_one]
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


private theorem shift {m : ℕ} {g : ℚ} (_hg : 0 < g) (hl : g ≤ 1) :
    g^(m-1) * g ≤ g^m := by
  cases m with
  | zero => simpa using hl
  | succ n => simp [pow_succ]

private theorem branch {k m : ℕ} (hk : 0 < k) {g : ℚ} (hg : 0 < g) (gl : g ≤ 1)
    {c d : ℚ} {L M N : Finset (Finset V)}
    (hit : Budget k g (m-1) L c) (miss : Budget k g m N d) (x : V)
    (occurs : ∃ e ∈ M, x ∈ e) (keep : ∀ e ∈ L, e ∈ M ∧ x ∉ e)
    (res : ∀ e ∈ N, ∃ f ∈ M, f.erase x = e) :
    Budget k g m M (c / (2 * (q k * g)) + d/2) := by
  intro U F t rank low far tr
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

  have farG : Far k T G (m-1) := by
    intro S hs clean pair
    have lift : ∀ f ∈ F, Disjoint f (insert x S) → f ∈ G ∧ Disjoint f S := by
      intro f hf h
      obtain ⟨hn,hd⟩ := disjoint_insert_right.mp h
      exact ⟨mem_filter.mpr ⟨hf,hn⟩,hd⟩
    have hl := far (insert x S) (insert_subset hxu (Subset.trans hs (erase_subset _ _)))
      (by
        intro f hf h
        obtain ⟨hf',hd⟩ := lift f hf h
        obtain ⟨hft,hk'⟩ := clean f hf' hd
        exact ⟨Subset.trans hft (erase_subset _ _),hk'⟩)
      (by
        intro f hf h a ha h'
        exact pair f (lift f hf h).1 (lift f hf h).2 a (lift a ha h').1 (lift a ha h').2)
    have hx' : x ∉ S := fun h => notMem_erase _ _ (hs h)
    rw [card_insert_of_notMem hx'] at hl
    omega
  have farF : Far k T F m := by
    intro S hs clean pair
    exact far S (Subset.trans hs (erase_subset _ _)) (fun f hf h =>
      ⟨Subset.trans (clean f hf h).1 (erase_subset _ _), (clean f hf h).2⟩) pair
  have hhit := hit T G (t-1) (fun a ha => rank a (mem_filter.mp ha).1) lowG farG trG
  have hmiss := miss T F t rank lowF farF trF
  have hp := q_pos hk
  have hcp : 0 ≤ c := by
    by_contra! nc
    have hn : 2^T.card * (q k)^(t-1) * g^(m-1) * c < 0 := mul_neg_of_pos_of_neg (by positivity) nc
    exact (not_lt_of_ge (Nat.cast_nonneg _)) (lt_of_le_of_lt hhit hn)
  have hx : q k^(t-1) * q k ≤ q k^t := shift hp (by unfold q; exact sub_le_self _ (by positivity))
  have hy : g^(m-1) * g ≤ g^m := shift hg gl
  have hleft : 2^T.card * q k^(t-1) * g^(m-1) * c ≤
      2^U.card * q k^t * g^m * (c / (2*(q k*g))) := by
    rw [hc,pow_succ 2 T.card]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h := mul_le_mul hx hy (by positivity) (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℚ)^T.card * 2 * c by positivity)
    linarith only [h']
  have hright : 2^T.card * q k^t * g^m * d = 2^U.card * q k^t * g^m * (d / 2) := by
    rw [hc,pow_succ 2 T.card]
    ring
  rw [mul_add]
  have split := (Nat.cast_le (α := ℚ)).mpr (split_count U F x)
  rw [Nat.cast_add] at split
  exact split.trans (add_le_add (hhit.trans hleft) (hmiss.trans_eq hright))

/-- Insert one residual edge, disjoint from all previously protected edges. -/
theorem short {k m : ℕ} (hk : 0 < k) {g : ℚ} (hg : 0 < g) (gl : g ≤ 1) {c : ℚ} {L : Finset (Finset V)}
    (baseBound : Budget k g (m-1) L c) (e : Finset V) (sep : Away e L) :
    Budget k g m (insert e L) (c * q e.card / (q k*g)) := by
  induction e using Finset.induction_on with
  | empty =>
    intro U F t _ _ _ tr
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
    have b := branch (M := insert (insert x e) L) hk hg gl baseBound (ih skip) x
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
theorem two {k m : ℕ} (hk : 0 < k) {g : ℚ} (hg : 0 < g) (gl : g ≤ 1) {L : Finset (Finset V)}
    (hit : Budget k g (m-1) L 1) (both : Budget k g (m-1-1) L 1) (S A B : Finset V)
    (sa : Disjoint S A) (sb : Disjoint S B) (ab : Disjoint A B)
    (ss : Away S L) (aa : Away A L) (bb : Away B L) :
    Budget k g m (insert (S ∪ A) (insert (S ∪ B) L))
      ((q S.card * (q k*g) + (1/2 : ℚ)^S.card * q A.card * q B.card) / (q k*g)^2) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : Away A (insert B L) := by
      intro d hd x hx
      rcases mem_insert.mp hd with rfl | hm
      · exact disjoint_left.mp ab hx
      · exact aa d hm x hx
    rw [empty_union, empty_union]
    have b := short (m:=m) hk hg gl (short (m:=m-1) hk hg gl both B bb) A h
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
      hk hg gl hit (ih hsa hsb skip) x ⟨_,mem_insert_self _ _,mem_insert_self _ _⟩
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

def Valid (k : ℕ) (g : ℚ) : Prop :=
  0 < g ∧ g ≤ 1 ∧ q (k-1) ≤ q k*g ∧
    ∀ s, 0 < s → s < k →
      q s * (q k*g) + (1/2:ℚ)^s * q (k-s)^2 ≤ (q k*g)^2

private theorem mono_q {a b : ℕ} (h : a ≤ b) : q a ≤ q b := by
  unfold q
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) _

theorem budget {k : ℕ} (hk : 0 < k) {g : ℚ} (valid : Valid k g) (m : ℕ) :
    Budget (V:=V) k g m ∅ 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      exact base k g
    obtain ⟨hg,gl,hshort,hpair⟩ := valid
    have hp := q_pos hk
    have one := ih (m-1) (by omega)
    have twice := ih (m-1-1) (by omega)
    intro U F t rank low far _
    by_cases full : ∀ f ∈ F, f ⊆ U ∧ f.card = k
    · have clash : ∃ f ∈ F, ∃ a ∈ F, f ≠ a ∧ ¬ Disjoint f a := by
        by_contra h
        have hzero := far ∅ (empty_subset _) (fun f hf _ => full f hf)
          (fun f hf _ a ha _ hn => by
            by_contra h'
            exact h ⟨f,hf,a,ha,hn,h'⟩)
        simp only [card_empty] at hzero
        omega
      obtain ⟨f,hf,a,ha,ne,nd⟩ := clash
      let S := f ∩ a
      let A := f \ a
      let B := a \ f
      have hsa : Disjoint S A := by
        exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
      have hsb : Disjoint S B := by
        exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).1
      have hab : Disjoint A B := by
        exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
      have sf : S ∪ A = f := by ext x; simp [S,A]; tauto
      have sa : S ∪ B = a := by ext x; simp [S,B]; tauto
      have hcf := card_union_of_disjoint hsa
      have hca := card_union_of_disjoint hsb
      rw [sf,(full f hf).2] at hcf
      rw [sa,(full a ha).2] at hca
      have sp : 0 < S.card := by
        apply card_pos.mpr
        by_contra h
        exact nd (disjoint_left.mpr fun x hx hx' => h ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩)
      have sl : S.card < k := by
        by_contra h
        have h0 : A = ∅ := card_eq_zero.mp (by omega)
        have h1 : B = ∅ := card_eq_zero.mp (by omega)
        rw [h0,union_empty] at sf
        rw [h1,union_empty] at sa
        exact ne (sf.symm.trans sa)
      have away (X : Finset V) : Away X ∅ := by simp [Away]
      have est := two (m:=m) hk hg gl one twice S A B hsa hsb hab (away S) (away A) (away B)
      rw [sf,sa] at est
      have tr : Traces U F (insert f (insert a ∅)) := by
        intro e he
        have hmem : e ∈ F := by
          simp only [mem_insert, notMem_empty, or_false] at he
          rcases he with rfl | rfl
          · exact hf
          · exact ha
        exact ⟨e,hmem,inter_eq_left.mpr (full e hmem).1⟩
      refine (est U F t rank low far tr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [show A.card = k-S.card by omega,show B.card = k-S.card by omega,
        div_le_iff₀ (by positivity), one_mul, mul_assoc _ (q _) (q _), ← pow_two]
      exact hpair _ sp sl
    · push Not at full
      obtain ⟨f,hf,bad⟩ := full
      have small : (f ∩ U).card ≤ k-1 := by
        have hsub : f ∩ U ⊆ f := inter_subset_left
        have hc := card_le_card hsub
        have rk := rank f hf
        by_contra h
        have heq := eq_of_subset_of_card_le hsub (by omega)
        exact bad (inter_eq_left.mp heq) (by omega)
      have est := short (m:=m) hk hg gl one (f ∩ U) (by simp [Away])
      have tr : Traces U F (insert (f ∩ U) ∅) := by
        intro a ha
        simp only [mem_insert,notMem_empty,or_false] at ha
        exact ⟨f,hf,ha.symm⟩
      refine (est U F t rank low far tr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [div_le_iff₀ (by positivity),one_mul,one_mul]
      exact (mono_q small).trans hshort

/-- The bound counts actual independent subsets of U. The two certificates
    concern the minimum cover size t and the deletion distance m, respectively. -/
theorem independent {k : ℕ} (hk : 0 < k) {g : ℚ} (valid : Valid k g)
    (U : Finset V) (F : Finset (Finset V)) (t m : ℕ) (inside : ∀ e ∈ F, e ⊆ U)
    (rank : ∀ e ∈ F, e.card ≤ k) (low : ∀ s ∈ covers U F, t ≤ s.card)
    (far : Far k U F m) :
    ((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℚ) ≤
      2^U.card * q k^t * g^m := by
  have h := budget hk valid m U F t rank low far (by simp [Traces])
  rw [mul_one] at h
  refine le_trans ?_ h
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

#print axioms independent
end E1.Deletion
