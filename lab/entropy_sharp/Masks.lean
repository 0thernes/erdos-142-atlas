/- SPDX-License-Identifier: Apache-2.0
   Local comparisons on forced-zero coordinate sets, lifted to a cube.
   The exposed coordinates P may be a proper subset of the block A.
-/
import Average

open Finset
namespace E1.Finner
variable {V ι : Type*} [DecidableEq V]

/-- Unnormalised mass surviving when all coordinates of R must be zero. -/
noncomputable def forced (A R : Finset V) (f : Finset V → ℝ) : ℝ :=
  avg A (fun t => if Disjoint t R then f t else 0)

/-- After fixing sites outside A, the remaining factor is constant up
    to a requirement that certain exposed coordinates of A be zero. -/
def Masked (A P : Finset V) (h : Finset V → ℝ) : Prop :=
  ∀ s, Disjoint s A → ∃ R ⊆ P, ∀ t ⊆ A,
    h (s ∪ t) = if Disjoint t R then h s else 0

variable {A P U : Finset V} {h : Finset V → ℝ}

theorem Masked.mul_left (hm : Masked A P h) (w : Finset V → ℝ)
    (fixed : ∀ s t, t ⊆ A → w (s ∪ t) = w s) :
    Masked A P (fun s => w s * h s) := by
  intro s hs
  obtain ⟨R,sub,m⟩ := hm s hs
  refine ⟨R, sub, fun t ht => ?_⟩
  dsimp only
  rw [fixed s t ht, m t ht, mul_ite, mul_zero]

private theorem slice (f : Finset V → ℝ) {s R : Finset V}
    (hs : Disjoint s A)
    (m : ∀ t ⊆ A, h (s ∪ t) = if Disjoint t R then h s else 0) :
    avg A (fun t => f ((s ∪ t) ∩ A) * h (s ∪ t)) = forced A R f * h s := by
  unfold forced
  rw [← avg_mul]
  refine avg_congr _ fun t ht => ?_
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hs, empty_union,
    inter_eq_left.mpr ht, m t ht, ite_mul, zero_mul, mul_ite, mul_zero]

/-- Pointwise mask domination implies expectation domination in any
    nonnegative surrounding factor exhibiting those masks. -/
theorem eliminate_mask (ha : A ⊆ U) (hm : Masked A P h)
    (nn : ∀ s, 0 ≤ h s) {f g : Finset V → ℝ}
    (test : ∀ R ⊆ P, forced A R f ≤ forced A R g) :
    avg U (fun s => f (s ∩ A) * h s) ≤ avg U (fun s => g (s ∩ A) * h s) := by
  rw [avg_split ha, avg_split ha]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun s hs => ?_
  have dis : Disjoint s A := sdiff_disjoint.mono_left (mem_powerset.mp hs)
  obtain ⟨R,hR,m⟩ := hm s dis
  rw [slice f dis m, slice g dis m]
  exact mul_le_mul_of_nonneg_right (test R hR) (nn s)

/-- Simultaneous replacement on disjoint blocks. Neither the outside
    factor nor its forced sets need to factor over the blocks. -/
theorem eliminate_masks (U : Finset V) (I : Finset ι) (A P : ι → Finset V)
    (f g : ι → Finset V → ℝ) (h : Finset V → ℝ)
    (inside : ∀ i ∈ I, A i ⊆ U)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (nf : ∀ i ∈ I, ∀ t ⊆ A i, 0 ≤ f i t)
    (ng : ∀ i ∈ I, ∀ t ⊆ A i, 0 ≤ g i t)
    (nh : ∀ s, 0 ≤ h s) (hm : ∀ i ∈ I, Masked (A i) (P i) h)
    (test : ∀ i ∈ I, ∀ R ⊆ P i, forced (A i) R (f i) ≤ forced (A i) R (g i)) :
    avg U (fun s => (∏ i ∈ I, f i (s ∩ A i)) * h s) ≤
      avg U (fun s => (∏ i ∈ I, g i (s ∩ A i)) * h s) := by
  classical
  let mix := fun (J : Finset ι) i s => if i ∈ J then g i (s ∩ A i) else f i (s ∩ A i)
  have aux : ∀ J ⊆ I,
      avg U (fun s => (∏ i ∈ I, f i (s ∩ A i)) * h s) ≤
      avg U (fun s => (∏ i ∈ I, mix J i s) * h s) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simp [mix]
    | @insert i J ni ih =>
      intro sub
      obtain ⟨hi,hJ⟩ := insert_subset_iff.mp sub
      refine (ih hJ).trans ?_
      let w := fun s => ∏ j ∈ I.erase i, mix J j s
      have fixed : ∀ s t, t ⊆ A i → w (s ∪ t) = w s := by
        intro s t ht
        refine prod_congr rfl fun j hj => ?_
        obtain ⟨hne,hjI⟩ := mem_erase.mp hj
        have dis := (pair i hi j hjI hne.symm).mono_left ht
        unfold mix
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp dis, union_empty]
      have nw : ∀ s, 0 ≤ w s * h s := by
        intro s
        refine mul_nonneg (prod_nonneg fun j hj => ?_) (nh s)
        have hjI := (mem_erase.mp hj).2
        unfold mix
        split
        · exact ng j hjI _ inter_subset_right
        · exact nf j hjI _ inter_subset_right
      calc
        _ = avg U (fun s => f i (s ∩ A i) * (w s * h s)) := by
          refine avg_congr _ fun s _ => ?_
          rw [← mul_prod_erase I (fun j => mix J j s) hi, mul_assoc]
          simp only [mix, w, ni, ite_false]
        _ ≤ avg U (fun s => g i (s ∩ A i) * (w s * h s)) :=
          eliminate_mask (inside i hi) ((hm i hi).mul_left w fixed) nw (test i hi)
        _ = _ := by
          refine avg_congr _ fun s _ => ?_
          rw [← mul_prod_erase I (fun j => mix (insert i J) j s) hi, mul_assoc]
          have eq : mix (insert i J) i s = g i (s ∩ A i) := by simp [mix]
          have rest : (∏ j ∈ I.erase i, mix (insert i J) j s) = w s := by
            refine prod_congr rfl fun j hj => ?_
            simp only [mix, mem_insert, (mem_erase.mp hj).1, false_or]
          rw [eq, rest]
  refine (aux I Subset.rfl).trans_eq (avg_congr _ fun s _ => ?_)
  refine congrArg (· * h s) (prod_congr rfl fun i hi => ?_)
  simp [mix, hi]


/-- Indicator that the selected sites contain no entire forbidden set. -/
noncomputable def admissible (F : Finset (Finset V)) (s : Finset V) : ℝ :=
  if ∀ e ∈ F, ¬ e ⊆ s then 1 else 0

theorem admissible_nn (F : Finset (Finset V)) (s : Finset V) : 0 ≤ admissible F s := by
  unfold admissible
  split <;> norm_num

/-- If every outside edge meets the block in at most one coordinate,
    and only on its exposed ports, avoiding those edges is a mask. -/
theorem admissible_masked (F : Finset (Finset V))
    (linear : ∀ e ∈ F, (e ∩ A).card ≤ 1)
    (ports : ∀ e ∈ F, e ∩ A ⊆ P) : Masked A P (admissible F) := by
  intro s _
  let R := A.filter fun x => ∃ e ∈ F, x ∈ e ∧ e ⊆ insert x s
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    obtain ⟨ha,e,he,hxe,_⟩ := mem_filter.mp hx
    exact ports e he (mem_inter.mpr ⟨hxe,ha⟩)
  intro t ht
  by_cases dis : Disjoint t R
  · have iff : (∀ e ∈ F, ¬ e ⊆ s ∪ t) ↔ ∀ e ∈ F, ¬ e ⊆ s := by
      constructor
      · exact fun h e he sub => h e he (Subset.trans sub subset_union_left)
      intro h e he sub
      obtain ⟨x,hxe,hxs⟩ := not_subset.mp (h e he)
      have hxt := (mem_union.mp (sub hxe)).resolve_left hxs
      apply disjoint_left.mp dis hxt
      refine mem_filter.mpr ⟨ht hxt,e,he,hxe,?_⟩
      intro y hye
      rcases mem_union.mp (sub hye) with hys | hyt
      · exact mem_insert_of_mem hys
      · have hyx := card_le_one_iff.mp (linear e he)
          (mem_inter.mpr ⟨hye,ht hyt⟩) (mem_inter.mpr ⟨hxe,ht hxt⟩)
        exact mem_insert.mpr (.inl hyx)
    rw [ite_eq_left dis]
    unfold admissible
    simp only [iff]
  · obtain ⟨x,hxt,hxr⟩ := not_disjoint_iff.mp dis
    obtain ⟨_,e,he,_,hes⟩ := mem_filter.mp hxr
    have bad : ¬ ∀ a ∈ F, ¬ a ⊆ s ∪ t :=
      fun h => h e he (Subset.trans hes
        (insert_subset_iff.mpr ⟨mem_union.mpr (.inr hxt),subset_union_left⟩))
    rw [ite_eq_right dis, admissible, ite_eq_right bad]

/-- Density relative to the uniform law of independent sites with
    selection probabilities q. The identity below is algebraic. -/
noncomputable def bias (A : Finset V) (q : V → ℝ) (s : Finset V) : ℝ :=
  ∏ x ∈ A, if x ∈ s then 2 * q x else 2 * (1 - q x)

theorem bias_nonneg (q : V → ℝ) (hq : ∀ x ∈ A, 0 ≤ q x ∧ q x ≤ 1)
    (s : Finset V) : 0 ≤ bias A q s := by
  refine prod_nonneg fun x hx => ?_
  obtain ⟨lo,hi⟩ := hq x hx
  split
  · positivity
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hi)

theorem forced_bias (A R : Finset V) (q : V → ℝ) :
    forced A R (bias A q) = ∏ x ∈ A ∩ R, (1 - q x) := by
  induction A using Finset.induction_on with
  | empty => simp [forced, avg, bias, filter_singleton]
  | @insert x A hx ih =>
    have ins : forced (insert x A) R (bias (insert x A) q) =
        forced A R (bias A q) * (if x ∈ R then 1 - q x else 1) := by
      unfold forced
      rw [avg_insert hx, ← avg_mul]
      refine avg_congr _ fun t ht => ?_
      have hxt : x ∉ t := fun h => hx (ht h)
      have eq : bias A q (insert x t) = bias A q t := by
        refine prod_congr rfl fun y hy => ?_
        have ne : y ≠ x := fun h => hx (h ▸ hy)
        simp only [mem_insert, ne, false_or]
      have h0 : bias (insert x A) q t = 2 * (1 - q x) * bias A q t := by
        unfold bias
        rw [prod_insert hx, ite_eq_right hxt]
      have h1 : bias (insert x A) q (insert x t) = 2 * q x * bias A q t := by
        rw [← eq]
        unfold bias
        rw [prod_insert hx, ite_eq_left (mem_insert_self _ _)]
      rw [h0,h1]
      by_cases h : x ∈ R <;> by_cases d : Disjoint t R <;>
        simp [disjoint_insert_left, h, d] <;> ring
    rw [ins, ih]
    by_cases h : x ∈ R
    · have eq : insert x A ∩ R = insert x (A ∩ R) := by
        ext y
        by_cases hy : y = x <;> simp [hy,h]
      rw [eq, prod_insert (by simp [hx]), ite_eq_left h, mul_comm]
    · have eq : insert x A ∩ R = A ∩ R := by
        ext y
        by_cases hy : y = x <;> simp [hy,h]
      rw [eq, ite_eq_right h, mul_one]

theorem forced_scaled_bias (A R : Finset V) (q : V → ℝ) (c : ℝ) (sub : R ⊆ A) :
    forced A R (fun s => c * bias A q s) = c * ∏ x ∈ R, (1 - q x) := by
  have eq : forced A R (fun s => c * bias A q s) = forced A R (bias A q) * c := by
    unfold forced
    rw [← avg_mul]
    refine avg_congr _ fun t _ => ?_
    dsimp only
    rw [ite_mul,zero_mul,mul_comm c]
  rw [eq, forced_bias, inter_eq_right.mpr sub, mul_comm]

#print axioms eliminate_masks
#print axioms admissible_masked
#print axioms forced_scaled_bias
end E1.Finner
