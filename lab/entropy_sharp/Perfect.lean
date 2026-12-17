/- SPDX-License-Identifier: Apache-2.0
   A perfect matching of triples gives the unconditional bound
   (I / 2^v)^2 ≤ (43 / 64)^b under maximum point degree two.
   A pair can share either one or two sites. -/
import Average
import Matching

open Finset E1.Finner E1.Matching
namespace E1.Perfect
variable {V : Type*} [DecidableEq V]

noncomputable section
def allOn (a s : Finset V) : ℝ := if a ⊆ s then 1 else 0

private theorem cut {a b s t : Finset V} (ab : a ⊆ b)
    (h : s ∩ b = t ∩ b) : a ⊆ s ↔ a ⊆ t := by
  constructor
  · intro hs x hx
    have hx' := mem_inter.mpr ⟨hs hx,ab hx⟩
    rw [h] at hx'
    exact (mem_inter.mp hx').1
  · intro ht x hx
    have hx' := mem_inter.mpr ⟨ht hx,ab hx⟩
    rw [← h] at hx'
    exact (mem_inter.mp hx').1

theorem allOn_mean {a u : Finset V} (h : a ⊆ u) :
    avg u (allOn a) = 1 / (2:ℝ)^a.card := by
  rw [avg_restrict h (fun s t hs => by simp only [allOn,cut (a := a) Subset.rfl hs])]
  unfold avg
  rw [sum_eq_single_of_mem a (mem_powerset.mpr Subset.rfl)]
  · simp [allOn]
  · intro s hs ne
    have no : ¬ a ⊆ s := fun sub => ne (Subset.antisymm (mem_powerset.mp hs) sub)
    simp [allOn,no]

def common (e : Finset V × Finset V) := e.1 ∩ e.2
def wings (e : Finset V × Finset V) := (e.1 ∪ e.2) \ common e
def passes (e : Finset V × Finset V) (s : Finset V) : ℝ :=
  if ¬ e.1 ⊆ s ∧ ¬ e.2 ⊆ s then 1 else 0

private theorem both_parts {a b s t : Finset V} (ba : b ⊆ a)
    (dis : Disjoint s b) (sub : t ⊆ b) :
    a ⊆ s ∪ t ↔ b ⊆ t ∧ a \ b ⊆ s := by
  constructor
  · intro h
    constructor
    · intro x hx
      exact (mem_union.mp (h (ba hx))).resolve_left (fun hs => disjoint_left.mp dis hs hx)
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (h ha)).resolve_right (fun ht => hb (sub ht))
  · rintro ⟨bt,as'⟩ x hx
    by_cases xb : x ∈ b
    · exact mem_union_right _ (bt xb)
    · exact mem_union_left _ (as' (mem_sdiff.mpr ⟨hx,xb⟩))

private theorem inner (e : Finset V × Finset V)
    (s : Finset V) (hs : s ⊆ wings e) :
    (avg (common e) fun t => passes e (s ∪ t))^2 =
      1 + (allOn (e.1 \ common e) s + allOn (e.2 \ common e) s - allOn (wings e) s) *
        ((1 - 1 / (2:ℝ)^(common e).card)^2 - 1) := by
  have dis : Disjoint s (common e) := sdiff_disjoint.mono_left hs
  have decomp : wings e = (e.1 \ common e) ∪ (e.2 \ common e) := by
    ext x
    simp only [wings,mem_sdiff,mem_union]
    tauto
  have hit : avg (common e) (fun t => 1 - allOn (common e) t) =
      1 - 1 / (2:ℝ)^(common e).card := by
    rw [← allOn_mean (a := common e) (u := common e) Subset.rfl]
    have hl := avg_const (common e) 1
    unfold avg at hl ⊢
    rw [sum_sub_distrib,sub_div,hl]
  have ha := @both_parts V _ e.1 (common e) s
  have hb := @both_parts V _ e.2 (common e) s
  by_cases h : e.1 \ common e ⊆ s ∨ e.2 \ common e ⊆ s
  · have eq : avg (common e) (fun t => passes e (s ∪ t)) =
        avg (common e) (fun t => 1 - allOn (common e) t) := by
      refine avg_congr _ fun t ht => ?_
      simp only [passes,allOn,ha inter_subset_left dis ht,hb inter_subset_right dis ht]
      by_cases ht' : common e ⊆ t
      · have no : ¬ (¬ e.1 \ common e ⊆ s ∧ ¬ e.2 \ common e ⊆ s) := by tauto
        simp only [ht',true_and, no, ite_false, ite_true, sub_self]
      · simp [ht']
    rw [eq, hit, decomp]
    simp only [allOn, union_subset_iff]
    split_ifs <;> first | tauto | ring
  · have eq : avg (common e) (fun t => passes e (s ∪ t)) =
        avg (common e) (fun _ => 1) := by
      refine avg_congr _ fun t ht => ?_
      simp [passes,ha inter_subset_left dis ht,hb inter_subset_right dis ht,
        (not_or.mp h).1,(not_or.mp h).2]
    rw [eq, avg_const, decomp]
    simp [allOn, union_subset_iff,(not_or.mp h).1,(not_or.mp h).2]

/-- The exact mean square is independent of the type of intersection. -/
theorem pair_moment (e : Finset V × Finset V) (ha : e.1.card = 3)
    (hb : e.2.card = 3) (ne : e.1 ≠ e.2) (adj : Adj e.1 e.2) :
    avg (wings e) (fun s => (avg (common e) (fun t => passes e (s ∪ t)))^2) = 43/64 := by
  have a : common e ⊆ e.1 := inter_subset_left
  have b : common e ⊆ e.2 := inter_subset_right
  have cu : common e ⊆ e.1 ∪ e.2 := Subset.trans a subset_union_left
  have la : e.1 \ common e ⊆ wings e := sdiff_subset_sdiff subset_union_left Subset.rfl
  have lb : e.2 \ common e ⊆ wings e := sdiff_subset_sdiff subset_union_right Subset.rfl
  have ch : (common e).card = 1 ∨ (common e).card = 2 := by
    have lo : 0 < (common e).card := card_pos.mpr adj
    have hi : (common e).card < 3 := by
      by_contra! ge
      exact ne ((eq_of_subset_of_card_le a (ha ▸ ge)).symm.trans
        (eq_of_subset_of_card_le b (hb ▸ ge)))
    omega
  have eq : (wings e).card = 6 - 2 * (common e).card := by
    have h := card_union_add_card_inter e.1 e.2
    unfold wings
    rw [card_sdiff_of_subset cu]
    unfold common
    omega
  rw [avg_congr (wings e) (inner e)]
  have plus (u : Finset V) (f g : Finset V → ℝ) :
      avg u (fun s => f s + g s) = avg u f + avg u g := by
    simp only [avg,sum_add_distrib, add_div]
  have minus (u : Finset V) (f g : Finset V → ℝ) :
      avg u (fun s => f s - g s) = avg u f - avg u g := by
    simp only [avg,sum_sub_distrib, sub_div]
  rw [plus,avg_const,avg_mul,minus,plus,allOn_mean la,allOn_mean lb,
    allOn_mean (a := wings e) Subset.rfl,card_sdiff_of_subset a,card_sdiff_of_subset b,
    ha,hb,eq]
  rcases ch with c | c <;> norm_num [c]

variable {F : Finset (Finset V)} {M : Pairs V}

private theorem whole (e : Finset V × Finset V) : common e ∪ wings e = e.1 ∪ e.2 := by
  unfold wings
  rw [union_comm,sdiff_union_of_subset (Subset.trans (show common e ⊆ e.1 from inter_subset_left)
    subset_union_left)]

private theorem side_of_link (h : Valid F M)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    {e f : Finset V × Finset V} (he : e ∈ M) (hf : f ∈ M)
    {x : V} (hx : x ∈ common e) (hy : x ∈ f.1 ∪ f.2) : e = f := by
  obtain ⟨a,b,n,_⟩ := h.good _ he
  obtain ⟨ax,bx⟩ := mem_inter.mp hx
  have eq : ({e.1,e.2} : Finset (Finset V)) = F.filter (fun t => x ∈ t) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      rcases mem_insert.mp ht with eq | ht'
      · exact eq.symm ▸ mem_filter.mpr ⟨a,ax⟩
      · exact (mem_singleton.mp ht').symm ▸ mem_filter.mpr ⟨b,bx⟩
    · simpa [n] using sparse x
  have pick (z : Finset V) (hz : z ∈ F) (xz : x ∈ z) : EndAt e z := by
    have inpair : z ∈ ({e.1,e.2} : Finset (Finset V)) := by
      rw [eq]
      exact mem_filter.mpr ⟨hz,xz⟩
    simpa only [EndAt,mem_insert,mem_singleton] using inpair
  obtain ⟨c,d,_⟩ := h.good _ hf
  rcases mem_union.mp hy with c' | d'
  · exact h.sep e he f hf _ (pick _ c c') (Or.inl rfl)
  · exact h.sep e he f hf _ (pick _ d d') (Or.inr rfl)

private theorem at_most_two (h : Valid F M)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (x : V) : (M.filter fun e => x ∈ wings e).card ≤ 2 := by
  let g := fun e : Finset V × Finset V => if x ∈ e.1 then e.1 else e.2
  have ends (e) : EndAt e (g e) := by
    unfold g EndAt
    split <;> simp
  refine le_trans (card_le_card_of_injOn g ?_ ?_) (sparse x)
  · intro e he
    obtain ⟨hm,hx⟩ := mem_filter.mp he
    obtain ⟨a,b,_⟩ := h.good _ hm
    have alt := mem_union.mp (mem_sdiff.mp hx).1
    change g e ∈ F.filter (fun t => x ∈ t)
    by_cases ex : x ∈ e.1
    · simp only [g,ite_eq_left ex]
      exact mem_filter.mpr ⟨a,ex⟩
    · simp only [g,ite_eq_right ex]
      exact mem_filter.mpr ⟨b,alt.resolve_left ex⟩
  · intro e he f hf eq
    exact h.sep e (mem_filter.mp he).1 f (mem_filter.mp hf).1 _ (ends e) (eq.symm ▸ ends f)

theorem product_bound (U : Finset V) (h : Valid F M)
    (full : ∀ e ∈ F, e ⊆ U ∧ e.card = 3)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2) :
    (avg U fun s => ∏ e ∈ M, passes e s)^2 ≤ (43/64 : ℝ)^M.card := by
  have nn : ∀ e ∈ M, ∀ s, 0 ≤ passes e s := by
    intro e _ s
    unfold passes
    split <;> norm_num
  have dep : ∀ e ∈ M, ∀ s t, s ∩ (common e ∪ wings e) = t ∩ (common e ∪ wings e) →
      passes e s = passes e t := by
    intro e _ s t he
    rw [whole] at he
    simp only [passes, cut subset_union_left he,cut subset_union_right he]
  have inside : ∀ e ∈ M, common e ∪ wings e ⊆ U := by
    intro e he
    rw [whole]
    obtain ⟨a,b,_⟩ := h.good _ he
    exact union_subset (full _ a).1 (full _ b).1
  have sep : ∀ e ∈ M, ∀ f ∈ M, Disjoint (common e) (wings f) := by
    intro e he f hf
    rw [disjoint_left]
    intro x hx hy
    have eq := side_of_link h sparse he hf hx (mem_sdiff.mp hy).1
    exact (mem_sdiff.mp hy).2 (eq ▸ hx)
  have pair : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (common e) (common f) := by
    intro e he f hf ne
    rw [disjoint_left]
    intro x hx hy
    exact ne (side_of_link h sparse he hf hx (mem_union_left _ (mem_inter.mp hy).1))
  refine (private_public U M common wings passes nn dep inside sep pair
    (fun x _ => at_most_two h sparse x)).trans_eq ?_
  rw [← prod_const]
  refine prod_congr rfl fun e he => ?_
  obtain ⟨a,b,ne,adj⟩ := h.good _ he
  exact pair_moment e (full _ a).2 (full _ b).2 ne adj

/-- Unconditional bound for a perfect pairing of the triples. Each point
    lies in at most two triples. The mean is over all subsets of U. -/
theorem independent (U : Finset V) (h : Valid F M)
    (full : ∀ e ∈ F, e ⊆ U ∧ e.card = 3)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (perfect : ∀ a ∈ F, ∃ e ∈ M, EndAt e a) :
    (((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℝ) / 2^U.card)^2 ≤
      (43/64 : ℝ)^M.card := by
  have eq : ∀ s : Finset V, (∏ e ∈ M, passes e s) = if ∀ a ∈ F, ¬ a ⊆ s
      then (1:ℝ) else 0 := by
    intro s
    split
    · rename_i hs
      refine prod_eq_one fun e he => ?_
      obtain ⟨a,b,_⟩ := h.good _ he
      exact ite_eq_left ⟨hs _ a,hs _ b⟩
    · rename_i hs
      push Not at hs
      obtain ⟨a,ha,sub⟩ := hs
      obtain ⟨e,he,en⟩ := perfect a ha
      refine prod_eq_zero he ?_
      unfold passes
      refine ite_eq_right ?_
      intro hn
      rcases en with rfl | rfl
      · exact hn.1 sub
      · exact hn.2 sub
  have p := product_bound U h full sparse
  unfold avg at p
  simp only [eq,sum_boole] at p
  exact p

#print axioms pair_moment
#print axioms independent
end
end E1.Perfect
