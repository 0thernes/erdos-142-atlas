/- SPDX-License-Identifier: Apache-2.0
   Eliminate any subset of the exposed triples in a maximum pairing.
   This lemma applies in particular to the exposed triples outside the
   closed three- and five-node pieces. -/
import CoverMatching
import Perfect
import Masks

open Finset E1.Finner E1.Matching E1.Perfect
namespace E1.Reduce
noncomputable section
variable {V : Type*} [DecidableEq V]

def sites (J : Finset (Finset V)) : Finset V := J.biUnion id

@[simp] theorem mem_sites {J : Finset (Finset V)} {x : V} :
    x ∈ sites J ↔ ∃ e ∈ J, x ∈ e := by simp [sites]

def active (F J : Finset (Finset V)) := sites J ∩ sites (F \ J)
def weight (A s : Finset V) := bias A (fun _ => 3/7) s

theorem weight_nn (A s : Finset V) : 0 ≤ weight A s :=
  bias_nonneg _ (by intros; norm_num) _

theorem one_mass (a : Finset V) (size : a.card = 3) :
    avg a (admissible {a}) = 7/8 := by
  have eq : avg a (admissible {a}) = avg a (fun s => 1 - allOn a s) := by
    apply avg_congr
    intro t _
    by_cases h : a ⊆ t <;> simp [admissible,allOn,h]
  have on := allOn_mean (a := a) (u := a) Subset.rfl
  rw [eq]
  unfold avg at on ⊢
  rw [sum_sub_distrib,sub_div,on,sum_const,card_powerset,size]
  norm_num

theorem one_forced (a R : Finset V) (size : a.card = 3) (sub : R ⊆ a) :
    forced a R (admissible {a}) ≤ (7/8:ℝ)*(4/7)^R.card := by
  by_cases h : R = ∅
  · subst R
    simpa [forced] using (one_mass a size).le
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
  have f : forced a R (admissible {a}) = forced a R (bias a (fun _ => 1/2)) := by
    apply avg_congr
    intro t _
    by_cases ht : Disjoint t R
    · have no : ¬ a ⊆ t := fun hh => disjoint_left.mp ht (hh (sub hx)) hx
      have one : bias a (fun _ => 1/2) t = 1 := by
        unfold bias
        apply prod_eq_one
        intro i _
        split <;> norm_num
      rw [ite_eq_left ht,ite_eq_left ht,one]
      simp [admissible,no]
    · simp [ht]
  rw [f,forced_bias,inter_eq_right.mpr sub,prod_const]
  obtain ⟨n,nn⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr ⟨x,hx⟩)
  rw [nn,pow_succ,pow_succ]
  have le : (1-1/2:ℝ)^n ≤ (4/7:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  linarith

theorem weight_test (a P R : Finset V) (size : a.card = 3)
    (pa : P ⊆ a) (rp : R ⊆ P) :
    forced a R (admissible {a}) ≤ forced a R (fun s => (7/8:ℝ) * weight P s) := by
  have eq : forced a R (fun s => (7/8:ℝ) * weight P s) =
      forced P R (fun s => (7/8:ℝ) * weight P s) := by
    apply avg_restrict pa
    intro s t h
    have d : Disjoint s R ↔ Disjoint t R := by
      simp only [disjoint_left]
      constructor
      · intro m x xt xr
        have z := mem_inter.mpr ⟨xt,rp xr⟩
        rw [← h] at z
        exact m (mem_inter.mp z).1 xr
      · intro m x xs xr
        have z := mem_inter.mpr ⟨xs,rp xr⟩
        rw [h] at z
        exact m (mem_inter.mp z).1 xr
    have w : weight P s = weight P t := by
      apply prod_congr rfl
      intro x hx
      have hx' : x ∈ s ↔ x ∈ t := by
        simpa [hx] using (show x ∈ s ∩ P ↔ x ∈ t ∩ P by rw [h])
      simp only [hx']
    simp only [d,w]
  rw [eq]
  unfold weight
  rw [forced_scaled_bias _ _ _ _ rp,prod_const]
  norm_num
  exact one_forced a R size (Subset.trans rp pa)

theorem split_indicator (F J : Finset (Finset V)) (sub : J ⊆ F) (s : Finset V) :
    admissible F s =
    (∏ a ∈ J, admissible {a} (s ∩ a)) * admissible (F \ J) s := by
  by_cases h : ∀ e ∈ F, ¬ e ⊆ s
  · have ok : ∀ e ∈ F \ J, ¬ e ⊆ s := fun e he => h e (mem_sdiff.mp he).1
    have hh : (∏ a ∈ J, admissible {a} (s ∩ a)) = 1 := by
      apply prod_eq_one
      intro a ha
      have no : ¬ a ⊆ s ∩ a := fun m => h a (sub ha) (Subset.trans m inter_subset_left)
      simp [admissible,no]
    rw [hh,one_mul,admissible,admissible,ite_eq_left h,ite_eq_left ok]
  · rw [admissible,ite_eq_right h]
    push Not at h
    obtain ⟨e,he,hs⟩ := h
    by_cases j : e ∈ J
    · have yes : e ⊆ s ∩ e := subset_inter hs Subset.rfl
      rw [prod_eq_zero j (show admissible {e} (s ∩ e) = 0 by simp [admissible,yes]),zero_mul]
    · have no : ¬ ∀ a ∈ F \ J, ¬ a ⊆ s := fun hh => hh e (mem_sdiff.mpr ⟨he,j⟩) hs
      rw [admissible,ite_eq_right no,mul_zero]

variable {U : Finset V} {F J : Finset (Finset V)} {M : Pairs V}

/-- Every residual constraint touches any one selected exposed node
    in at most one site, even when the other node is itself exposed. -/
theorem outside (best : Best F M) (full : ∀ e ∈ F, e ⊆ U ∧ e.card = 3)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (sel : J ⊆ exposedSet F M) (a : Finset V) (ha : a ∈ J) :
    Masked a (a ∩ active F J) (admissible (F \ J)) := by
  have ex := mem_exposedSet.mp (sel ha)
  apply admissible_masked
  · intro e he
    obtain ⟨ef,ej⟩ := mem_sdiff.mp he
    by_cases free : Free M e
    · have dis := best.disjoint (u := e) ⟨ef,free⟩ ex (fun h => ej (h ▸ ha))
      simp [disjoint_iff_inter_eq_empty.mp dis]
    · unfold Free at free
      push Not at free
      obtain ⟨p,hp,en⟩ := free
      have h : ∃ b, Matched M e b := by
        rcases en with rfl | rfl
        · exact ⟨p.2,Or.inl hp⟩
        · exact ⟨p.1,Or.inr hp⟩
      obtain ⟨b,hb⟩ := h
      exact Nat.le_of_lt_succ (best.unmatched_single sparse hb ex (full e ef).2)
  · intro e he x hx
    obtain ⟨xe,xa⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨xa,mem_inter.mpr ⟨mem_sites.mpr ⟨a,ha,xa⟩,mem_sites.mpr ⟨e,he,xe⟩⟩⟩

theorem weight_partition {ι : Type*} (I : Finset ι) (A : ι → Finset V)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (s : Finset V) :
    (∏ i ∈ I, weight (A i) s) = weight (I.biUnion A) s := by
  unfold weight bias
  rw [prod_biUnion]
  exact fun i hi j hj ne => pair i hi j hj ne

/-- Extract a factor 7/8 per chosen exposed node. The only change to
    the remaining constraints is an independent bias on the shared sites. -/
theorem eliminate_exposed (best : Best F M) (full : ∀ e ∈ F, e ⊆ U ∧ e.card = 3)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (sel : J ⊆ exposedSet F M) :
    avg U (admissible F) ≤ (7/8:ℝ)^J.card *
      avg U (fun s => weight (active F J) s * admissible (F \ J) s) := by
  have sub : J ⊆ F := fun _ he => (mem_exposedSet.mp (sel he)).1
  have pair : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → Disjoint a b :=
    fun _ ha _ hb => best.disjoint (mem_exposedSet.mp (sel ha)) (mem_exposedSet.mp (sel hb))
  let P := fun a => a ∩ active F J
  have reduction := eliminate_masks U J id P (fun a => admissible {a})
    (fun a t => (7/8:ℝ)*weight (P a) t) (admissible (F \ J))
    (fun a ha => (full a (sub ha)).1) pair
    (fun _ _ t _ => admissible_nn _ t)
    (fun _ _ t _ => mul_nonneg (by norm_num) (weight_nn _ t))
    (admissible_nn _) (outside best full sparse sel)
    (fun a ha R hr => weight_test a _ R (full a (sub ha)).2 inter_subset_left hr)
  refine le_trans (le_of_eq (avg_congr _ (fun s _ => split_indicator F J sub s))) ?_
  refine reduction.trans_eq ?_
  rw [mul_comm,← avg_mul]
  refine avg_congr _ fun s _ => ?_
  have psep : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → Disjoint (P a) (P b) :=
    fun a ha b hb n => (pair a ha b hb n).mono inter_subset_left inter_subset_left
  have uni : J.biUnion P = active F J := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,_,h⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp h).2
    · intro hx
      obtain ⟨a,ha,hxa⟩ := mem_sites.mp (mem_inter.mp hx).1
      exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hxa,hx⟩⟩
  have eq : (∏ a ∈ J, weight (P a) (s ∩ id a)) = weight (active F J) s := by
    have tmp := weight_partition J P psep s
    rw [uni] at tmp
    refine Eq.trans ?_ tmp
    apply prod_congr rfl
    intro a _
    apply prod_congr rfl
    intro x hx
    simp only [id,mem_inter,(mem_inter.mp hx).1,and_true]
  rw [prod_mul_distrib,prod_const,eq]
  ring

#print axioms outside
#print axioms eliminate_exposed
end
end E1.Reduce
