/- SPDX-License-Identifier: Apache-2.0
   Match the constraints, not their points. Each matched pair is stored
   in one orientation. The propositions below allow either orientation. -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

open Finset
namespace E1.Matching
variable {V : Type*} [DecidableEq V]

abbrev Pairs (V : Type*) := Finset (Finset V × Finset V)

def Adj (a b : Finset V) : Prop := (a ∩ b).Nonempty

def EndAt (e : Finset V × Finset V) (a : Finset V) : Prop :=
  a = e.1 ∨ a = e.2

def Free (M : Pairs V) (a : Finset V) : Prop :=
  ∀ e ∈ M, ¬ EndAt e a

def Exposed (F : Finset (Finset V)) (M : Pairs V) (a : Finset V) : Prop :=
  a ∈ F ∧ Free M a

def Matched (M : Pairs V) (a b : Finset V) : Prop :=
  (a,b) ∈ M ∨ (b,a) ∈ M

structure Valid (F : Finset (Finset V)) (M : Pairs V) : Prop where
  good : ∀ e ∈ M, e.1 ∈ F ∧ e.2 ∈ F ∧ e.1 ≠ e.2 ∧ Adj e.1 e.2
  sep : ∀ e ∈ M, ∀ f ∈ M, ∀ z, EndAt e z → EndAt f z → e = f

def doubles (M : Pairs V) : ℕ :=
  (M.filter (fun e => 2 ≤ (e.1 ∩ e.2).card)).card

structure Best (F : Finset (Finset V)) (M : Pairs V) : Prop extends Valid F M where
  largest : ∀ N, Valid F N → N.card ≤ M.card
  secondary : ∀ N, Valid F N → N.card = M.card → doubles N ≤ doubles M

variable {F : Finset (Finset V)} {M N : Pairs V} {a b c d u v : Finset V}

theorem exists_best (F : Finset (Finset V)) : ∃ M, Best F M := by
  classical
  let A := (F ×ˢ F).powerset.filter (Valid F)
  have memA (N : Pairs V) : N ∈ A ↔ Valid F N := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    intro e he
    exact mem_product.mpr ⟨(h.good e he).1, (h.good e he).2.1⟩
  have ne : A.Nonempty := ⟨∅, (memA _).mpr ⟨by simp, by simp⟩⟩
  obtain ⟨R, hR, hmax⟩ := exists_max_image A card ne
  let B := A.filter fun N => N.card = R.card
  have nb : B.Nonempty := ⟨R, mem_filter.mpr ⟨hR, rfl⟩⟩
  obtain ⟨M, hM, hsec⟩ := exists_max_image B doubles nb
  obtain ⟨hA, heq⟩ := mem_filter.mp hM
  refine ⟨M, (memA _).mp hA, ?_, ?_⟩
  · intro N hN
    exact (hmax N ((memA _).mpr hN)).trans_eq heq.symm
  · intro N hN he
    exact hsec N (mem_filter.mpr ⟨(memA _).mpr hN, he.trans heq⟩)

omit [DecidableEq V] in
theorem Matched.flip (h : Matched M a b) : Matched M b a := h.symm

theorem Matched.data (h : Matched M a b) (hm : Valid F M) :
    a ∈ F ∧ b ∈ F ∧ a ≠ b ∧ Adj a b := by
  rcases h with h | h
  · exact hm.good _ h
  · obtain ⟨hb,ha,hn,had⟩ := hm.good _ h
    exact ⟨ha,hb,Ne.symm hn,by simpa only [Adj, inter_comm b a] using had⟩

omit [DecidableEq V] in
theorem Matched.ne_free (h : Matched M a b) (hu : Free M u) : a ≠ u := by
  rintro rfl
  rcases h with h | h
  · exact hu _ h (.inl rfl)
  · exact hu _ h (.inr rfl)

omit [DecidableEq V] in
theorem Free.mono (h : Free M a) (s : N ⊆ M) : Free N a :=
  fun e he => h e (s he)

theorem Free.add (h : Free M a) (hb : a ≠ b) (hc : a ≠ c) :
    Free (insert (b,c) M) a := by
  intro e he
  rcases mem_insert.mp he with rfl | h'
  · exact fun he' => he'.elim hb hc
  · exact h _ h'

theorem Valid.add (h : Valid F M) (ha : a ∈ F) (hb : b ∈ F)
    (fa : Free M a) (fb : Free M b) (ne : a ≠ b) (ad : Adj a b) :
    Valid F (insert (a,b) M) ∧ (insert (a,b) M).card = M.card + 1 ∧
      doubles (insert (a,b) M) = doubles M + if 2 ≤ (a ∩ b).card then 1 else 0 := by
  have hn : (a,b) ∉ M := fun he => fa _ he (.inl rfl)
  refine ⟨⟨?_,?_⟩, card_insert_of_notMem hn, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he'
    · exact ⟨ha,hb,ne,ad⟩
    · exact h.good _ he'
  · intro e he f hf z hze hzf
    rcases mem_insert.mp he with rfl | he' <;> rcases mem_insert.mp hf with rfl | hf'
    · rfl
    · rcases hze with rfl | rfl
      · exact (fa _ hf' hzf).elim
      · exact (fb _ hf' hzf).elim
    · rcases hzf with rfl | rfl
      · exact (fa _ he' hze).elim
      · exact (fb _ he' hze).elim
    · exact h.sep _ he' _ hf' z hze hzf
  · unfold doubles
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (fun h' => hn (mem_filter.mp h').1)]
    · simp

private theorem pop_aux (h : Valid F M) (he : (a,b) ∈ M) :
    ∃ N : Pairs V, N ⊆ M ∧ Valid F N ∧ Free N a ∧ Free N b ∧
      M.card = N.card + 1 ∧
      doubles M = doubles N + (if 2 ≤ (a ∩ b).card then 1 else 0) ∧
      ∀ c d, Matched M c d → a ≠ c → a ≠ d → Matched N c d := by
  let N := M.erase (a,b)
  have sub : N ⊆ M := erase_subset _ _
  have hn : Valid F N :=
    ⟨fun e h' => h.good e (sub h'), fun e h' f h'' => h.sep _ (sub h') _ (sub h'')⟩
  have free (x) (hx : EndAt (a,b) x) : Free N x := by
    intro f hf hfx
    exact (mem_erase.mp hf).1 (h.sep f (sub hf) _ he x hfx hx)
  have fa := free a (.inl rfl)
  have fb := free b (.inr rfl)
  obtain ⟨ha,hb,ne,ad⟩ := h.good _ he
  have eq := (hn.add ha hb fa fb ne ad).2
  rw [show insert (a,b) N = M from insert_erase he] at eq
  refine ⟨N,sub,hn,fa,fb,eq.1,eq.2,?_⟩
  intro c d hcd hac had
  rcases hcd with hc | hd
  · exact .inl (mem_erase.mpr ⟨fun eq' => hac (congrArg Prod.fst eq'.symm),hc⟩)
  · exact .inr (mem_erase.mpr ⟨fun eq' => had (congrArg Prod.fst eq'.symm),hd⟩)

theorem Valid.pop (h : Valid F M) (he : Matched M a b) :
    ∃ N : Pairs V, N ⊆ M ∧ Valid F N ∧ Free N a ∧ Free N b ∧
      M.card = N.card + 1 ∧
      doubles M = doubles N + (if 2 ≤ (a ∩ b).card then 1 else 0) ∧
      ∀ c d, Matched M c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → Matched N c d := by
  rcases he with he | he
  · obtain ⟨N,s,v',fa,fb,t,k,z⟩ := pop_aux h he
    exact ⟨N,s,v',fa,fb,t,k,fun c d e n l _ _ => z c d e n l⟩
  · obtain ⟨N,s,v',fb,fa,t,k,z⟩ := pop_aux h he
    rw [inter_comm b a] at k
    exact ⟨N,s,v',fa,fb,t,k,fun c d e _ _ n l => z c d e n l⟩

theorem Best.disjoint (h : Best F M) (hu : Exposed F M u) (hv : Exposed F M v) (ne : u ≠ v) :
    Disjoint u v := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra bad
  obtain ⟨w,t,_⟩ := h.toValid.add hu.1 hv.1 hu.2 hv.2 ne (nonempty_iff_ne_empty.mpr bad)
  have := h.largest _ w
  omega

theorem Best.no_double_swap (h : Best F M) (he : Matched M a b)
    (hu : Exposed F M u) (single : (a ∩ b).card < 2) : (a ∩ u).card < 2 := by
  by_contra! bad
  obtain ⟨N, sub, hn, fa, _, t, k, _⟩ := h.toValid.pop he
  obtain ⟨w,t',k'⟩ := hn.add (he.data h.toValid).1 hu.1 fa (hu.2.mono sub)
    (he.ne_free hu.2) (card_pos.mp (by omega : 0 < (a ∩ u).card))
  have aux := h.secondary _ w (t'.trans t.symm)
  rw [ite_eq_right (Nat.not_le_of_lt single)] at k
  rw [ite_eq_left bad] at k'
  omega

theorem Best.common_source (h : Best F M) (he : Matched M a b)
    (hu : Exposed F M u) (hv : Exposed F M v) (au : Adj a u) (bv : Adj b v) : u = v := by
  by_contra ne
  obtain ⟨N, sub, hn, fa, fb, t, _, _⟩ := h.toValid.pop he
  obtain ⟨ha,hb,ab,_⟩ := he.data h.toValid
  obtain ⟨w,t',_⟩ := hn.add ha hu.1 fa (hu.2.mono sub) (he.ne_free hu.2) au
  obtain ⟨w',t'',_⟩ := w.add hb hv.1 (fb.add ab.symm (he.flip.ne_free hu.2))
    ((hv.2.mono sub).add (he.ne_free hv.2).symm (Ne.symm ne)) (he.flip.ne_free hv.2) bv
  have := h.largest _ w'
  omega

#print axioms exists_best
#print axioms Best.disjoint
#print axioms Best.no_double_swap
#print axioms Best.common_source

/-- Delete two distinct matched pairs in order to rematch their endpoints. -/
theorem Valid.pop_two (h : Valid F M) (ha : Matched M a b) (hc : Matched M c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    ∃ N : Pairs V, N ⊆ M ∧ Valid F N ∧ Free N a ∧ Free N b ∧ Free N c ∧ Free N d ∧
      M.card = N.card + 2 ∧ doubles M = doubles N +
      (if 2 ≤ (a ∩ b).card then 1 else 0) + (if 2 ≤ (c ∩ d).card then 1 else 0) := by
  obtain ⟨R,s,hr,fa,fb,t,k,j⟩ := h.pop ha
  obtain ⟨N,s',hn,fc,fd,t',k',_⟩ := hr.pop (j c d hc ac ad bc bd)
  exact ⟨N,Subset.trans s' s,hn,fa.mono s',fb.mono s',fc,fd,by omega,by omega⟩

/-- Two output sides joined by a link can see only the same unmatched node.
    Otherwise the alternating path of length five would enlarge the matching. -/
theorem Best.output_join (h : Best F M) (ha : Matched M a b) (hc : Matched M c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (hu : Exposed F M u) (hv : Exposed F M v) (au : Adj a u) (edge : Adj b c)
    (dv : Adj d v) : u = v := by
  by_contra ne
  obtain ⟨N,s,hn,fa,fb,fc,fd,t,_⟩ := h.toValid.pop_two ha hc ac ad bc bd
  obtain ⟨ha',hb',ab,_⟩ := ha.data h.toValid
  obtain ⟨hc',hd',cd,_⟩ := hc.data h.toValid
  obtain ⟨w,t',_⟩ := hn.add ha' hu.1 fa (hu.2.mono s) (ha.ne_free hu.2) au
  obtain ⟨w',t'',_⟩ := w.add hb' hc' (fb.add ab.symm (ha.flip.ne_free hu.2))
    (fc.add ac.symm (hc.ne_free hu.2)) bc edge
  have df := (fd.add ad.symm (hc.flip.ne_free hu.2)).add bd.symm cd.symm
  have vf := ((hv.2.mono s).add (ha.ne_free hv.2).symm (Ne.symm ne)).add
    (ha.flip.ne_free hv.2).symm (hc.ne_free hv.2).symm
  obtain ⟨w'',t''',_⟩ := w'.add hd' hv.1 df vf (hc.flip.ne_free hv.2) dv
  have := h.largest _ w''
  omega

/-- The two outputs of S cannot terminate at one matched endpoint. A double
    would increase the secondary objective without changing the cardinality. -/
theorem Best.no_double_output (h : Best F M) (ha : Matched M a b) (hc : Matched M c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (hu : Exposed F M u) (au : Adj a u)
    (sa : (a ∩ b).card < 2) (sc : (c ∩ d).card < 2) : (b ∩ c).card < 2 := by
  by_contra! bad
  obtain ⟨N,s,hn,fa,fb,fc,_,t,k⟩ := h.toValid.pop_two ha hc ac ad bc bd
  obtain ⟨ha',hb',ab,_⟩ := ha.data h.toValid
  obtain ⟨w,t',k'⟩ := hn.add ha' hu.1 fa (hu.2.mono s) (ha.ne_free hu.2) au
  obtain ⟨w',t'',k''⟩ := w.add hb' (hc.data h.toValid).1 (fb.add ab.symm (ha.flip.ne_free hu.2))
    (fc.add ac.symm (hc.ne_free hu.2)) bc (card_pos.mp (by omega : 0 < (b ∩ c).card))
  have aux := h.secondary _ w' (by omega)
  rw [ite_eq_right (Nat.not_le_of_lt sa), ite_eq_right (Nat.not_le_of_lt sc)] at k
  rw [ite_eq_left bad] at k''
  omega

#print axioms Best.output_join
#print axioms Best.no_double_output

/-- Different links out of one node occupy disjoint sites at degree at most two. -/
theorem incident_sum (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a ∩ b).card + (a ∩ c).card ≤ a.card := by
  have dis : Disjoint (a ∩ b) (a ∩ c) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    have xc := (mem_inter.mp hy).2
    have sub : ({a,b,c} : Finset (Finset V)) ⊆ F.filter (fun e => x ∈ e) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨ha,xa⟩
      · exact mem_filter.mpr ⟨hb,xb⟩
      · exact mem_filter.mpr ⟨hc,xc⟩
    have aux := (card_le_card sub).trans (sparse x)
    simp [ab,ac,bc] at aux
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

/-- No unmatched node has two links to any fixed endpoint. -/
theorem Best.unmatched_single (h : Best F M)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (ha : Matched M a b) (hu : Exposed F M u) (size : a.card = 3) :
    (a ∩ u).card < 2 := by
  obtain ⟨ha',hb',ab,_⟩ := ha.data h.toValid
  have eq := incident_sum sparse ha' hb' hu.1 ab (ha.ne_free hu.2) (ha.flip.ne_free hu.2)
  by_cases single : (a ∩ b).card < 2
  · exact h.no_double_swap ha hu single
  · omega

/-- A single pair attached at one end to an unmatched node cannot send both
    outputs to a fixed matched endpoint. -/
theorem Best.single_output (h : Best F M)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (ha : Matched M a b) (hc : Matched M c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (hu : Exposed F M u) (au : Adj a u)
    (sa : (a ∩ b).card < 2) (size : c.card = 3) : (b ∩ c).card < 2 := by
  obtain ⟨hc',hd',cd,_⟩ := hc.data h.toValid
  have eq := incident_sum sparse hc' hd' (ha.data h.toValid).2.1 cd bc.symm bd.symm
  rw [inter_comm c b] at eq
  by_cases single : (c ∩ d).card < 2
  · exact h.no_double_output ha hc ac ad bc bd hu au sa single
  · omega

#print axioms Best.unmatched_single
#print axioms Best.single_output

end E1.Matching
