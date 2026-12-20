/- SPDX-License-Identifier: Apache-2.0
   Single-site sources and residual pair moments.
   A closed reduction for all pairings with ordinary endpoints. -/
import BiasedPair
import Unmatched

open Finset E1.Finner E1.Matching E1.Perfect E1.Reduce E1.Biased
namespace E1.Residual
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {F : Finset (Finset V)} {M : Pairs V} {U : Finset V}
variable {e f : Finset V × Finset V} {x : V}

def T (F : Finset (Finset V)) (M : Pairs V) := active F (exposedSet F M)

private theorem endpoints (h : Valid F M) (he : e ∈ M)
    (xe : x ∈ e.1 ∪ e.2) : ∃ a ∈ F, EndAt e a ∧ x ∈ a := by
  obtain ⟨u,v,_⟩ := h.good _ he
  rcases mem_union.mp xe with l | r
  · exact ⟨_,u,Or.inl rfl,l⟩
  · exact ⟨_,v,Or.inr rfl,r⟩

private theorem incident
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    {a b d : Finset V} (ha : a ∈ F) (hb : b ∈ F) (nd : a ≠ b)
    (ax : x ∈ a) (bx : x ∈ b) (hd : d ∈ F) (dx : x ∈ d) : d = a ∨ d = b := by
  have eq : ({a,b} : Finset (Finset V)) = F.filter (fun t => x ∈ t) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      rcases mem_insert.mp ht with hh | hh
      · exact hh.symm ▸ mem_filter.mpr ⟨ha,ax⟩
      · exact (mem_singleton.mp hh).symm ▸ mem_filter.mpr ⟨hb,bx⟩
    · simpa [nd] using sparse x
  have m : d ∈ ({a,b} : Finset (Finset V)) := eq.symm ▸ mem_filter.mpr ⟨hd,dx⟩
  simpa only [mem_insert,mem_singleton] using m

theorem private_link (h : Valid F M)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (he : e ∈ M) : Disjoint (common e) (T F M) := by
  refine disjoint_left.mpr fun y hy yt => ?_
  obtain ⟨u,hu,yu⟩ := mem_sites.mp (mem_inter.mp yt).1
  obtain ⟨uf,free⟩ := mem_exposedSet.mp hu
  obtain ⟨a,b,n,_⟩ := h.good _ he
  exact free _ he (incident sparse a b n (mem_inter.mp hy).1 (mem_inter.mp hy).2 uf yu)

theorem private_owner (h : Valid F M)
    (sparse : ∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2)
    (he : e ∈ M) (hf : f ∈ M) (xe : x ∈ internal (T F M) e)
    (xf : x ∈ f.1 ∪ f.2) : e = f := by
  obtain ⟨a,ha,en,xa⟩ := endpoints h hf xf
  rcases mem_union.mp xe with link | src
  · obtain ⟨l,r,n,_⟩ := h.good _ he
    exact h.sep _ he _ hf a
      (incident sparse l r n (mem_inter.mp link).1 (mem_inter.mp link).2 ha xa) en
  · obtain ⟨b,hb,bend,xb⟩ := endpoints h he (mem_inter.mp src).1
    obtain ⟨u,hu,xu⟩ := mem_sites.mp (mem_inter.mp (mem_inter.mp src).2).1
    obtain ⟨uf,free⟩ := mem_exposedSet.mp hu
    have ne : b ≠ u := fun eq => free _ he (eq ▸ bend)
    have eq : a = b := (incident sparse hb uf ne xb xu ha xa).resolve_right
      (fun eq => free _ hf (eq ▸ en))
    exact h.sep _ he _ hf a (eq.symm ▸ bend) en

theorem all_ports (F : Finset (Finset V)) (M : Pairs V) :
    M.biUnion (tilted (T F M)) = T F M := by
  ext y
  constructor
  · intro hy
    obtain ⟨_,_,hx⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp hx).2
  · intro hy
    obtain ⟨a,ha,ya⟩ := mem_sites.mp (mem_inter.mp hy).2
    obtain ⟨af,an⟩ := mem_sdiff.mp ha
    have used : ¬ Free M a := fun v => an (mem_exposedSet.mpr ⟨af,v⟩)
    unfold Free at used
    push Not at used
    obtain ⟨p,hp,en⟩ := used
    refine mem_biUnion.mpr ⟨p,hp,mem_inter.mpr ⟨?_,hy⟩⟩
    rcases en with rfl | rfl
    · exact mem_union_left _ ya
    · exact mem_union_right _ ya

private theorem rest_prod (h : Valid F M) (s : Finset V) :
    (∏ e ∈ M, passes e s) = admissible (F \ exposedSet F M) s := by
  unfold admissible
  split
  · rename_i hs
    apply prod_eq_one
    intro p hp
    obtain ⟨a,b,_⟩ := h.good _ hp
    have l : p.1 ∉ exposedSet F M := fun t =>
      (mem_exposedSet.mp t).2 _ hp (Or.inl rfl)
    have r : p.2 ∉ exposedSet F M := fun t =>
      (mem_exposedSet.mp t).2 _ hp (Or.inr rfl)
    exact ite_eq_left ⟨hs _ (mem_sdiff.mpr ⟨a,l⟩),hs _ (mem_sdiff.mpr ⟨b,r⟩)⟩
  · rename_i hs
    push Not at hs
    obtain ⟨a,ha,sub⟩ := hs
    obtain ⟨af,an⟩ := mem_sdiff.mp ha
    have used : ¬ Free M a := fun v => an (mem_exposedSet.mpr ⟨af,v⟩)
    unfold Free at used
    push Not at used
    obtain ⟨p,hp,en⟩ := used
    refine prod_eq_zero hp ?_
    unfold passes
    refine ite_eq_right ?_
    intro hn
    rcases en with rfl | rfl
    · exact hn.1 sub
    · exact hn.2 sub

theorem extraction (h : Best F M) (full : ∀ a ∈ F, a ⊆ U ∧ a.card = 3)
    (sparse : ∀ y : V, (F.filter fun a => y ∈ a).card ≤ 2) :
    avg U (admissible F) ≤ (7/8:ℝ)^(exposedSet F M).card *
      avg U (fun s => ∏ p ∈ M, factor (T F M) p s) := by
  refine (eliminate_exposed h full sparse (J := exposedSet F M) Subset.rfl).trans_eq ?_
  refine congrArg (fun v : ℝ => (7/8:ℝ)^(exposedSet F M).card * v)
    (avg_congr _ fun s _ => ?_)
  have sep : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (tilted (T F M) p) (tilted (T F M) q) := by
    intro p hp q hq n
    exact disjoint_left.mpr fun y yp yq =>
      n (private_owner h.toValid sparse hp hq (mem_union_right _ yp) (mem_inter.mp yq).1)
  have w := weight_partition M (tilted (T F M)) sep s
  rw [all_ports F M] at w
  unfold factor
  rw [prod_mul_distrib,rest_prod h.toValid]
  exact congrArg (fun v : ℝ => v * admissible (F \ exposedSet F M) s) w.symm

private theorem at_most_two (h : Valid F M)
    (sparse : ∀ y : V, (F.filter fun a => y ∈ a).card ≤ 2) (y : V) :
    (M.filter fun p => y ∈ publicSites (T F M) p).card ≤ 2 := by
  let g := fun p : Finset V × Finset V => if y ∈ p.1 then p.1 else p.2
  have ends (p) : EndAt p (g p) := by
    unfold g EndAt
    split <;> simp
  refine le_trans (card_le_card_of_injOn g ?_ ?_) (sparse y)
  · intro p hp
    obtain ⟨hm,hy⟩ := mem_filter.mp hp
    obtain ⟨a,b,_⟩ := h.good _ hm
    have alt := mem_union.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    change g p ∈ F.filter (fun t => y ∈ t)
    by_cases ex : y ∈ p.1
    · simp only [g,ite_eq_left ex]
      exact mem_filter.mpr ⟨a,ex⟩
    · simp only [g,ite_eq_right ex]
      exact mem_filter.mpr ⟨b,alt.resolve_left ex⟩
  · intro p hp q hq eq
    exact h.sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 _ (ends p) (eq.symm ▸ ends q)

private theorem whole (S : Finset V) (p : Finset V × Finset V) :
    internal S p ∪ publicSites S p = p.1 ∪ p.2 := by
  ext y
  simp only [internal,common,tilted,publicSites,wings,mem_union,mem_sdiff,mem_inter]
  tauto

private theorem dep (S : Finset V) (p : Finset V × Finset V) (s t : Finset V)
    (eq : s ∩ (internal S p ∪ publicSites S p) = t ∩ (internal S p ∪ publicSites S p)) :
    factor S p s = factor S p t := by
  rw [whole] at eq
  have agree (y : V) (hy : y ∈ p.1 ∪ p.2) : y ∈ s ↔ y ∈ t := by
    simpa [hy] using (show y ∈ s ∩ (p.1 ∪ p.2) ↔ y ∈ t ∩ (p.1 ∪ p.2) by rw [eq])
  have cut (a : Finset V) (sub : a ⊆ p.1 ∪ p.2) : a ⊆ s ↔ a ⊆ t :=
    ⟨fun h y hy => (agree y (sub hy)).mp (h hy),fun h y hy => (agree y (sub hy)).mpr (h hy)⟩
  unfold factor
  refine congrArg₂ (· * ·) ?_ ?_
  · apply prod_congr rfl
    intro y hy
    simp only [agree y (mem_inter.mp hy).1]
  · simp only [passes,cut _ subset_union_left,cut _ subset_union_right]

def moment (S : Finset V) (p : Finset V × Finset V) :=
  avg (publicSites S p) (fun s => (avg (internal S p) (fun t => factor S p (s ∪ t)))^2)

theorem product (h : Valid F M) (full : ∀ a ∈ F, a ⊆ U ∧ a.card = 3)
    (sparse : ∀ y : V, (F.filter fun a => y ∈ a).card ≤ 2) :
    (avg U (fun s => ∏ p ∈ M, factor (T F M) p s))^2 ≤
      ∏ p ∈ M, moment (T F M) p := by
  have nn : ∀ p ∈ M, ∀ s, 0 ≤ factor (T F M) p s := by
    intro p _ s
    refine mul_nonneg (weight_nn _ _) ?_
    unfold passes
    split <;> norm_num
  have inside : ∀ p ∈ M, internal (T F M) p ∪ publicSites (T F M) p ⊆ U := by
    intro p hp
    rw [whole]
    obtain ⟨a,b,_⟩ := h.good _ hp
    exact union_subset (full _ a).1 (full _ b).1
  have sep : ∀ p ∈ M, ∀ q ∈ M, Disjoint (internal (T F M) p) (publicSites (T F M) q) := by
    intro p hp q hq
    refine disjoint_left.mpr fun y yp yq => ?_
    obtain ⟨w,nt⟩ := mem_sdiff.mp yq
    have eq := private_owner h sparse hp hq yp (mem_sdiff.mp w).1
    subst q
    rcases mem_union.mp yp with a | b
    · exact (mem_sdiff.mp w).2 a
    · exact nt (mem_inter.mp b).2
  have pair : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (internal (T F M) p) (internal (T F M) q) := by
    intro p hp q hq n
    refine disjoint_left.mpr fun y yp yq => n (private_owner h sparse hp hq yp ?_)
    rw [← whole (T F M)]
    exact mem_union_left _ yq
  exact private_public U M _ _ _ nn (fun p _ => dep _ p) inside sep pair
    (fun y _ => at_most_two h sparse y)

theorem count_product (h : Best F M) (full : ∀ a ∈ F, a ⊆ U ∧ a.card = 3)
    (sparse : ∀ y : V, (F.filter fun a => y ∈ a).card ≤ 2) :
    (((U.powerset.filter (fun s => ∀ a ∈ F, ¬ a ⊆ s)).card : ℝ) / 2^U.card)^2 ≤
      ((7/8:ℝ)^(exposedSet F M).card)^2 * ∏ p ∈ M, moment (T F M) p := by
  have n : 0 ≤ avg U (admissible F) := avg_nonneg _ (admissible_nn _)
  have b := pow_le_pow_left₀ n (extraction h full sparse) 2
  rw [mul_pow] at b
  have c := b.trans (mul_le_mul_of_nonneg_left (product h.toValid full sparse) (sq_nonneg _))
  unfold avg admissible at c
  simp only [sum_boole] at c
  exact c

#print axioms extraction
#print axioms product
#print axioms count_product
end
end E1.Residual
