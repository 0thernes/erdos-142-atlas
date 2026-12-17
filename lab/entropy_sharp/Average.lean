/- SPDX-License-Identifier: Apache-2.0
   Integration of private sites before the read-twice inequality.
-/
import Finner

open Finset
namespace E1.Finner
variable {V ι : Type*}

theorem avg_congr (U : Finset V) {f g : Finset V → ℝ}
    (h : ∀ s ⊆ U, f s = g s) : avg U f = avg U g := by
  unfold avg
  rw [sum_congr rfl (fun s hs => h s (mem_powerset.mp hs))]

@[simp] theorem avg_const (U : Finset V) (c : ℝ) : avg U (fun _ => c) = c := by
  simp only [avg, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem avg_mul (U : Finset V) (f : Finset V → ℝ) (c : ℝ) :
    avg U (fun s => f s * c) = avg U f * c := by
  unfold avg
  rw [← sum_mul]
  ring

variable [DecidableEq V]

/-- Integrate a uniform Boolean cube as two disjoint cubes. -/
theorem avg_union {A B : Finset V} (h : Disjoint A B) (f : Finset V → ℝ) :
    avg (A ∪ B) f = avg A (fun s => avg B (fun t => f (s ∪ t))) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [avg]
  | @insert x B hx ih =>
    obtain ⟨hxA, hAB⟩ := disjoint_insert_right.mp h
    have hxAB : x ∉ A ∪ B := by simp [hxA, hx]
    rw [union_insert, avg_insert hxAB, ih hAB]
    refine avg_congr _ fun s _ => ?_
    rw [avg_insert hx]
    simp only [union_insert]

/-- The same splitting with the inner cube specified by inclusion. -/
theorem avg_split {A U : Finset V} (ha : A ⊆ U) (f : Finset V → ℝ) :
    avg U f = avg (U \ A) (fun s => avg A (fun t => f (s ∪ t))) := by
  have h := avg_union (A := U \ A) (B := A) sdiff_disjoint f
  rwa [sdiff_union_of_subset ha] at h


/-- Removing independent irrelevant bits leaves a mean unchanged. -/
theorem avg_restrict {A U : Finset V} (ha : A ⊆ U) {f : Finset V → ℝ}
    (dep : ∀ s t, s ∩ A = t ∩ A → f s = f t) : avg U f = avg A f := by
  rw [avg_split ha, ← avg_const (U \ A) (avg A f)]
  refine avg_congr _ fun s hs => avg_congr _ fun t _ => dep _ _ ?_
  have h : Disjoint s A := sdiff_disjoint.mono_left hs
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp h, empty_union]

private theorem skip {A B t : Finset V} (h : Disjoint A B) (ht : t ⊆ A) (s : Finset V) :
    (s ∪ t) ∩ B = s ∩ B := by
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (h.mono_left ht), union_empty]

/-- Replace one factor by its private average while holding a factor
    independent of these private coordinates fixed. -/
theorem avg_replace {A B U : Finset V} (ha : A ⊆ U) (sep : Disjoint A B)
    (f h : Finset V → ℝ)
    (dep : ∀ s t, s ∩ (A ∪ B) = t ∩ (A ∪ B) → f s = f t)
    (fixed : ∀ s t, t ⊆ A → h (s ∪ t) = h s) :
    avg U (fun s => f s * h s) =
      avg U (fun s => avg A (fun t => f ((s ∩ B) ∪ t)) * h s) := by
  rw [avg_split ha, avg_split ha]
  refine avg_congr _ fun s hs => ?_
  have dis : Disjoint s A := sdiff_disjoint.mono_left hs
  have clip : s ∩ (A ∪ B) = s ∩ B := by
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp dis, empty_union]
  have sub : s ∩ B ⊆ A ∪ B := Subset.trans inter_subset_right subset_union_right
  calc
    _ = avg A (fun t => f ((s ∩ B) ∪ t) * h s) := by
      refine avg_congr _ fun t ht => ?_
      rw [fixed s t ht]
      refine congrArg (fun v => v * h s) (dep _ _ ?_)
      rw [union_inter_distrib_right, union_inter_distrib_right, clip, inter_eq_left.mpr sub]
    _ = avg A (fun t => f ((s ∩ B) ∪ t)) * h s := avg_mul _ _ _
    _ = _ := by
      rw [← avg_const A (avg A (fun t => f ((s ∩ B) ∪ t)) * h s)]
      refine avg_congr _ fun t ht => ?_
      rw [fixed s t ht, skip sep ht]

/-- Integrate all private supports. Private supports are mutually
    disjoint and disjoint from the public supports of *all* factors. -/
theorem avg_prod_private (U : Finset V) (I : Finset ι) (A B : ι → Finset V)
    (f : ι → Finset V → ℝ)
    (dep : ∀ i ∈ I, ∀ s t, s ∩ (A i ∪ B i) = t ∩ (A i ∪ B i) → f i s = f i t)
    (inside : ∀ i ∈ I, A i ∪ B i ⊆ U)
    (sep : ∀ i ∈ I, ∀ j ∈ I, Disjoint (A i) (B j))
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) :
    avg U (fun s => ∏ i ∈ I, f i s) =
      avg U (fun s => ∏ i ∈ I, avg (A i) (fun t => f i ((s ∩ B i) ∪ t))) := by
  classical
  let g := fun i s => avg (A i) (fun t => f i ((s ∩ B i) ∪ t))
  let mix := fun (J : Finset ι) i s => if i ∈ J then g i s else f i s
  have aux : ∀ J ⊆ I, avg U (fun s => ∏ i ∈ I, f i s) =
      avg U (fun s => ∏ i ∈ I, mix J i s) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simp [mix]
    | @insert i J ni ih =>
      intro sub
      obtain ⟨hi, hJ⟩ := insert_subset_iff.mp sub
      rw [ih hJ]
      let h := fun s => ∏ j ∈ I.erase i, mix J j s
      have fixed : ∀ s t, t ⊆ A i → h (s ∪ t) = h s := by
        intro s t ht
        refine prod_congr rfl fun j hj => ?_
        obtain ⟨hne, hjI⟩ := mem_erase.mp hj
        have dist := sep i hi j hjI
        have dis := disjoint_union_right.mpr ⟨pair i hi j hjI hne.symm, dist⟩
        unfold mix
        split
        · unfold g
          rw [skip dist ht]
        · exact dep j hjI _ _ (skip dis ht s)
      have ha := (union_subset_iff.mp (inside i hi)).1
      calc
        _ = avg U (fun s => f i s * h s) := by
          refine avg_congr _ fun s _ => ?_
          rw [← mul_prod_erase I (fun j => mix J j s) hi]
          simp only [h, mix, ni, ite_false]
        _ = avg U (fun s => g i s * h s) :=
          avg_replace ha (sep i hi i hi) (f i) h (dep i hi) fixed
        _ = _ := by
          refine avg_congr _ fun s _ => ?_
          rw [← mul_prod_erase I (fun j => mix (insert i J) j s) hi]
          have eq : mix (insert i J) i s = g i s := by simp [mix]
          rw [eq]
          refine congrArg (g i s * ·) (prod_congr rfl fun j hj => ?_)
          simp only [mix, mem_insert, (mem_erase.mp hj).1, false_or]
  refine (aux I Subset.rfl).trans (avg_congr _ fun s _ => prod_congr rfl fun i hi => ?_)
  simp [mix, hi, g]

/-- A block may depend on any number of private sites and on sites
    shared by at most two blocks. First average privately, then square. -/
theorem private_public (U : Finset V) (I : Finset ι) (A B : ι → Finset V)
    (f : ι → Finset V → ℝ)
    (nn : ∀ i ∈ I, ∀ s, 0 ≤ f i s)
    (dep : ∀ i ∈ I, ∀ s t, s ∩ (A i ∪ B i) = t ∩ (A i ∪ B i) → f i s = f i t)
    (inside : ∀ i ∈ I, A i ∪ B i ⊆ U)
    (sep : ∀ i ∈ I, ∀ j ∈ I, Disjoint (A i) (B j))
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (two : ∀ x ∈ U, (I.filter fun i => x ∈ B i).card ≤ 2) :
    (avg U fun s => ∏ i ∈ I, f i s)^2 ≤
      ∏ i ∈ I, avg (B i) (fun s => (avg (A i) (fun t => f i (s ∪ t)))^2) := by
  let g := fun i s => avg (A i) (fun t => f i ((s ∩ B i) ∪ t))
  have ng : ∀ i ∈ I, ∀ s, 0 ≤ g i s :=
    fun i hi _ => avg_nonneg _ fun _ => nn i hi _
  have dg : ∀ i ∈ I, ∀ s t, s ∩ B i = t ∩ B i → g i s = g i t := by
    intro i _ s t he
    unfold g
    rw [he]
  rw [avg_prod_private U I A B f dep inside sep pair]
  refine (read_twice U I B g ng dg two).trans_eq ?_
  refine prod_congr rfl fun i hi => ?_
  have hb := (union_subset_iff.mp (inside i hi)).2
  rw [avg_restrict hb (f := fun s => (g i s)^2)
    (fun s t h => congrArg (· ^ 2) (dg i hi s t h))]
  refine avg_congr _ fun s hs => ?_
  unfold g
  rw [inter_eq_left.mpr hs]

#print axioms private_public
end E1.Finner
