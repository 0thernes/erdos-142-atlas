import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
import UnconditionalLasserre.Constants
import UnconditionalLasserre.CharacterAndOverlap

namespace UnconditionalLasserre

open scoped BigOperators

/-!
# Lemma 4: Linear-Independence Toggling Involution & Crossing 3-AP Characterization

1. Over any field `K` and any `K`-module `G`, given `N` nonzero linear forms
   `v : Fin N → (Fin d → K)`, the union indicator `1_{∃ i, ⟨v_i, z⟩ = 0}` equals
   `∑ S ∈ survivingForms v, (-1)^(|S|-1) * 1_{∀ i ∈ S, ⟨v_i, z⟩ = 0}`
   where every `S ∈ survivingForms v` is nonempty, linearly independent (`1 ≤ |S| ≤ d`),
   and `(survivingForms v).card ≤ (N + 1)^d`.

2. For active rows `I = H ∪ X` and `J = H ∪ Y` over `F_q^n` (`q` odd prime),
   `I ∪ J` contains a nontrivial 3-AP if and only if some crossing triple form
   vanishes on `(h, x, y)`, and every crossing triple has a singleton slot on
   at least one of the two sides (`x` or `y`) with nonzero coefficient `1` or `-2`.
-/

section LinearIndepToggle

variable {K G : Type*} [Field K] [DecidableEq K] [AddCommGroup G] [DecidableEq G] [Module K G]

def evalLinForm {d : ℕ} (u : Fin d → K) (z : Fin d → G) : G :=
  ∑ j : Fin d, u j • z j

omit [DecidableEq K] [DecidableEq G] in
lemma evalLinForm_zero_of_mem_span {d : ℕ} {S : Set (Fin d → K)} {u : Fin d → K}
    (hu : u ∈ Submodule.span K S) {z : Fin d → G}
    (hS : ∀ w ∈ S, evalLinForm w z = 0) :
    evalLinForm u z = 0 := by
  induction hu using Submodule.span_induction with
  | mem w hw => exact hS w hw
  | zero =>
    unfold evalLinForm
    simp
  | add w1 w2 _ _ ih1 ih2 =>
    unfold evalLinForm at ih1 ih2 ⊢
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ih1, ih2, add_zero]
  | smul c w _ ih =>
    unfold evalLinForm at ih ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ih, smul_zero]

noncomputable def earlierImage {d N : ℕ} (v : Fin N → (Fin d → K))
    (S : Finset (Fin N)) (i : Fin N) : Set (Fin d → K) :=
  v '' {j : Fin N | j ∈ S ∧ j < i}

def isDepIndex {d N : ℕ} (v : Fin N → (Fin d → K)) (S : Finset (Fin N)) (i : Fin N) : Prop :=
  v i ∈ Submodule.span K (earlierImage v S i)

noncomputable def survivingSubsets {d N : ℕ} (v : Fin N → (Fin d → K)) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.filter (fun S : Finset (Fin N) => S.Nonempty ∧ ∀ i : Fin N, ¬ isDepIndex v S i)

lemma linearIndependent_of_no_dep {d N : ℕ} (v : Fin N → (Fin d → K))
    (S : Finset (Fin N)) (hno : ∀ i ∈ S, ¬ isDepIndex v S i) :
    LinearIndependent K (fun i : S => v i.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  let supp : Finset (Fin N) := (s.filter (fun x => g x ≠ 0)).image Subtype.val
  have hsupp_ne : supp.Nonempty := by
    rcases hne with ⟨x, hx, hgx⟩
    exact ⟨x.1, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hgx⟩, rfl⟩⟩
  let imax : Fin N := supp.max' hsupp_ne
  have himax_mem : imax ∈ supp := Finset.max'_mem supp hsupp_ne
  rcases Finset.mem_image.mp himax_mem with ⟨xmax, hxmax_f, hxmax_eq⟩
  have hxmax_s : xmax ∈ s := (Finset.mem_filter.mp hxmax_f).1
  have hgmax_ne : g xmax ≠ 0 := (Finset.mem_filter.mp hxmax_f).2
  have himax_S : imax ∈ S := by rw [← hxmax_eq]; exact xmax.2
  apply hno imax himax_S
  unfold isDepIndex
  have hsplit : g xmax • v xmax.1 + ∑ x ∈ s.erase xmax, g x • v x.1 = 0 := by
    rwa [Finset.add_sum_erase s (fun x => g x • v x.1) hxmax_s]
  have hvmax : v imax = ∑ x ∈ s.erase xmax, (-(g xmax)⁻¹ * g x) • v x.1 := by
    rw [← hxmax_eq]
    have h1 : g xmax • v xmax.1 = -(∑ x ∈ s.erase xmax, g x • v x.1) :=
      eq_neg_of_add_eq_zero_left hsplit
    have h2 : v xmax.1 = (g xmax)⁻¹ • (-(∑ x ∈ s.erase xmax, g x • v x.1)) := by
      rw [← h1, inv_smul_smul₀ hgmax_ne]
    rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [neg_mul, neg_smul, mul_smul]
  rw [hvmax]
  refine Submodule.sum_mem _ (fun x hx => ?_)
  by_cases hgx : g x = 0
  · simp [hgx]
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨x.1, ⟨x.2, ?_⟩, rfl⟩
    have hx_supp : x.1 ∈ supp :=
      Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx, hgx⟩, rfl⟩
    have hle : x.1 ≤ imax := Finset.le_max' supp x.1 hx_supp
    have hneq : x.1 ≠ imax := by
      intro heq
      apply (Finset.mem_erase.mp hx).1
      exact Subtype.ext (heq.trans hxmax_eq.symm)
    exact lt_of_le_of_ne hle hneq

lemma card_le_of_mem_surviving {d N : ℕ} (v : Fin N → (Fin d → K))
    {S : Finset (Fin N)} (hS : S ∈ survivingSubsets v) :
    1 ≤ S.card ∧ S.card ≤ d := by
  classical
  unfold survivingSubsets at hS
  have hmem := (Finset.mem_filter.mp hS).2
  refine ⟨Finset.card_pos.mpr hmem.1, ?_⟩
  have hli := linearIndependent_of_no_dep v S (fun i _ => hmem.2 i)
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_fin_fun] at hcard
  exact hcard

lemma card_survivingSubsets_le {d N : ℕ} (v : Fin N → (Fin d → K)) :
    (survivingSubsets v).card ≤ (N + 1) ^ d := by
  classical
  let encode : Finset (Fin N) → (Fin d → Option (Fin N)) := fun S k =>
    (S.sort (· ≤ ·))[k.1]?
  have hinj : Set.InjOn encode (survivingSubsets v : Set (Finset (Fin N))) := by
    intro S1 hS1 S2 hS2 heq
    have h1 : S1.card ≤ d := (card_le_of_mem_surviving v hS1).2
    have h2 : S2.card ≤ d := (card_le_of_mem_surviving v hS2).2
    have hlist : S1.sort (· ≤ ·) = S2.sort (· ≤ ·) := by
      refine List.ext_getElem? (fun n => ?_)
      by_cases hn : n < d
      · exact congrFun heq ⟨n, hn⟩
      · have hlen1 : (S1.sort (· ≤ ·)).length ≤ n := by rw [Finset.length_sort]; omega
        have hlen2 : (S2.sort (· ≤ ·)).length ≤ n := by rw [Finset.length_sort]; omega
        rw [List.getElem?_eq_none hlen1, List.getElem?_eq_none hlen2]
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), hlist, Finset.mem_sort]
  calc (survivingSubsets v).card
      = ((survivingSubsets v).image encode).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin d → Option (Fin N))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (Fin d → Option (Fin N)) := Finset.card_univ
    _ = (N + 1) ^ d := by simp [Fintype.card_pi, Fintype.card_option, Fintype.card_fin]

/-- Standard inclusion-exclusion for a finite union of propositions. -/
lemma inclusion_exclusion_exists {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (if ∃ i : Fin N, P i then (1 : ℤ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter Finset.Nonempty,
        (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, P i then (1 : ℤ) else 0) := by
  classical
  let A : Finset (Fin N) := Finset.univ.filter P
  have hrew :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter Finset.Nonempty,
        (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, P i then (1 : ℤ) else 0) =
      ∑ S ∈ A.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (S.card - 1) := by
    have hif :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter Finset.Nonempty,
          (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, P i then (1 : ℤ) else 0) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter Finset.Nonempty,
          if ∀ i ∈ S, P i then (-1 : ℤ) ^ (S.card - 1) else 0 :=
      Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
    rw [hif, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, A]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2 i hi⟩, h1⟩
    · intro ⟨h1, h2⟩
      exact ⟨h2, fun i hi => (Finset.mem_filter.mp (h1 hi)).2⟩
  rw [hrew]
  by_cases hA : A.Nonempty
  · have hex : ∃ i : Fin N, P i := by
      rcases hA with ⟨i, hi⟩
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    simp only [hex, ↓reduceIte]
    have hzero : ∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card = 0 := by
      have hbin : (∑ S ∈ A.powerset, ∏ _i ∈ S, (-1 : ℤ)) = ∏ _i ∈ A, ((-1 : ℤ) + 1) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl (fun S _ => by simp)
      simp only [Finset.prod_const, neg_add_cancel] at hbin
      rw [hbin, zero_pow (Finset.card_ne_zero.mpr hA)]
    have hsplit : A.powerset = insert ∅ (A.powerset.filter Finset.Nonempty) := by
      ext S
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro hSA
        by_cases h0 : S = ∅
        · left; exact h0
        · right; exact ⟨hSA, Finset.nonempty_iff_ne_empty.mpr h0⟩
      · rintro (rfl | ⟨hSA, _⟩)
        · exact Finset.empty_subset A
        · exact hSA
    have hnotmem : (∅ : Finset (Fin N)) ∉ A.powerset.filter Finset.Nonempty := by simp
    rw [hsplit, Finset.sum_insert hnotmem] at hzero
    simp only [Finset.card_empty, pow_zero] at hzero
    have hneg : ∑ S ∈ A.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ S.card =
        -(∑ S ∈ A.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (S.card - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.mem_filter.mp hS).2
      have hpow : S.card = (S.card - 1) + 1 := by omega
      conv_lhs => rw [hpow, pow_succ]
      ring
    linarith
  · have hno : ¬ ∃ i : Fin N, P i := by
      rintro ⟨i, hi⟩
      exact hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    simp only [hno, ↓reduceIte]
    have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [hAempty]
    have hempty : (∅ : Finset (Fin N)).powerset.filter Finset.Nonempty = ∅ := by
      ext S; simp
    rw [hempty, Finset.sum_empty]

theorem lemma_short_ie {d N : ℕ} (v : Fin N → (Fin d → K)) (hv : ∀ i, v i ≠ 0)
    (z : Fin d → G) :
    (if ∃ i : Fin N, evalLinForm (v i) z = 0 then (1 : ℤ) else 0) =
      ∑ S ∈ survivingSubsets v,
        (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, evalLinForm (v i) z = 0 then (1 : ℤ) else 0) := by
  classical
  rw [inclusion_exclusion_exists (fun i => evalLinForm (v i) z = 0)]
  let NonE : Finset (Finset (Fin N)) := Finset.univ.filter Finset.Nonempty
  let Dep : Finset (Finset (Fin N)) := NonE.filter (fun S => ∃ i : Fin N, isDepIndex v S i)
  have hpart :
      ∑ S ∈ NonE,
        (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, evalLinForm (v i) z = 0 then (1 : ℤ) else 0) =
      ∑ S ∈ survivingSubsets v,
        (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, evalLinForm (v i) z = 0 then (1 : ℤ) else 0) +
      ∑ S ∈ Dep,
        (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, evalLinForm (v i) z = 0 then (1 : ℤ) else 0) := by
    have hdisj : Disjoint (survivingSubsets v) Dep := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      unfold survivingSubsets at h1
      have hno := (Finset.mem_filter.mp h1).2.2
      rcases (Finset.mem_filter.mp h2).2 with ⟨i, hi⟩
      exact hno i hi
    have hunion : NonE = survivingSubsets v ∪ Dep := by
      ext S
      simp only [survivingSubsets, Dep, NonE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hne
        by_cases hd : ∃ i, isDepIndex v S i
        · exact Or.inr ⟨hne, hd⟩
        · exact Or.inl ⟨hne, fun i hi => hd ⟨i, hi⟩⟩
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
    rw [hunion, Finset.sum_union hdisj]
  rw [hpart]
  suffices hdep_zero :
      ∑ S ∈ Dep,
        (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, evalLinForm (v i) z = 0 then (1 : ℤ) else 0) = 0 by
    linarith
  -- Construct the earliest-dependent-index toggle involution on Dep
  let firstDep (S : Finset (Fin N)) (hS : S ∈ Dep) : Fin N :=
    (Finset.univ.filter (fun i => isDepIndex v S i)).min' (by
      rcases (Finset.mem_filter.mp hS).2 with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  let toggle (S : Finset (Fin N)) (hS : S ∈ Dep) : Finset (Fin N) :=
    let i0 := firstDep S hS
    if i0 ∈ S then S.erase i0 else insert i0 S
  have hfirst_dep : ∀ S hS, isDepIndex v S (firstDep S hS) := fun S hS =>
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hfirst_min : ∀ S hS i, isDepIndex v S i → firstDep S hS ≤ i := fun S hS i hi =>
    Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hearlier_eq : ∀ S hS i, i ≤ firstDep S hS →
      earlierImage v (toggle S hS) i = earlierImage v S i := by
    intro S hS i hi
    unfold earlierImage toggle
    dsimp only
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq]
    have hjne : j < i → j ≠ firstDep S hS := fun hlt => ne_of_lt (lt_of_lt_of_le hlt hi)
    by_cases hmem : firstDep S hS ∈ S
    · simp only [hmem, ↓reduceIte, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hjS⟩, hji⟩; exact ⟨hjS, hji⟩
      · rintro ⟨hjS, hji⟩; exact ⟨⟨hjne hji, hjS⟩, hji⟩
    · simp only [hmem, ↓reduceIte, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hjS, hji⟩
        · exact absurd rfl (hjne hji)
        · exact ⟨hjS, hji⟩
      · rintro ⟨hjS, hji⟩; exact ⟨Or.inr hjS, hji⟩
  have htoggle_mem : ∀ S hS, toggle S hS ∈ Dep := by
    intro S hS
    unfold Dep NonE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ⟨firstDep S hS, ?_⟩⟩
    · unfold toggle
      dsimp only
      by_cases hmem : firstDep S hS ∈ S
      · simp only [hmem, ↓reduceIte]
        by_contra hempty
        have hsub : S.erase (firstDep S hS) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
        have hearly_empty : earlierImage v S (firstDep S hS) = ∅ := by
          unfold earlierImage
          ext w
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro j ⟨hjS, hjlt⟩ _
          have hjmem : j ∈ S.erase (firstDep S hS) :=
            Finset.mem_erase.mpr ⟨ne_of_lt hjlt, hjS⟩
          rw [hsub] at hjmem
          exact Finset.notMem_empty j hjmem
        have hdep := hfirst_dep S hS
        unfold isDepIndex at hdep
        rw [hearly_empty, Submodule.span_empty, Submodule.mem_bot] at hdep
        exact hv (firstDep S hS) hdep
      · simp only [hmem, ↓reduceIte]
        exact Finset.insert_nonempty _ _
    · unfold isDepIndex
      rw [hearlier_eq S hS (firstDep S hS) le_rfl]
      exact hfirst_dep S hS
  have hfirst_toggle : ∀ S hS, firstDep (toggle S hS) (htoggle_mem S hS) = firstDep S hS := by
    intro S hS
    apply le_antisymm
    · apply hfirst_min (toggle S hS) (htoggle_mem S hS) (firstDep S hS)
      unfold isDepIndex
      rw [hearlier_eq S hS (firstDep S hS) le_rfl]
      exact hfirst_dep S hS
    · by_contra hlt
      push Not at hlt
      have hdep_t := hfirst_dep (toggle S hS) (htoggle_mem S hS)
      unfold isDepIndex at hdep_t
      rw [hearlier_eq S hS _ (le_of_lt hlt)] at hdep_t
      have hle := hfirst_min S hS _ hdep_t
      exact not_lt_of_ge hle hlt
  refine Finset.sum_involution toggle ?_ ?_ htoggle_mem ?_
  · intro S hS
    have hzero_iff : (∀ j ∈ S, evalLinForm (v j) z = 0) ↔
        (∀ j ∈ toggle S hS, evalLinForm (v j) z = 0) := by
      have hfrom_early : (∀ j ∈ S, j < firstDep S hS → evalLinForm (v j) z = 0) →
          evalLinForm (v (firstDep S hS)) z = 0 := by
        intro h1
        refine evalLinForm_zero_of_mem_span (hfirst_dep S hS) ?_
        rintro _ ⟨j, ⟨hjS, hjlt⟩, rfl⟩
        exact h1 j hjS hjlt
      unfold toggle
      dsimp only
      by_cases hmem : firstDep S hS ∈ S
      · simp only [hmem, ↓reduceIte]
        constructor
        · intro hall j hj
          exact hall j (Finset.mem_of_mem_erase hj)
        · intro hall j hjS
          by_cases hji : j = firstDep S hS
          · subst hji
            exact hfrom_early (fun k hkS hklt => hall k (Finset.mem_erase.mpr ⟨ne_of_lt hklt, hkS⟩))
          · exact hall j (Finset.mem_erase.mpr ⟨hji, hjS⟩)
      · simp only [hmem, ↓reduceIte]
        constructor
        · intro hall j hj
          rcases Finset.mem_insert.mp hj with rfl | hjS
          · exact hfrom_early (fun k hkS _ => hall k hkS)
          · exact hall j hjS
        · intro hall j hjS
          exact hall j (Finset.mem_insert_of_mem hjS)
    have hcard_parity : (-1 : ℤ) ^ ((toggle S hS).card - 1) = -((-1 : ℤ) ^ (S.card - 1)) := by
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
      have hTpos : 1 ≤ (toggle S hS).card :=
        Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (htoggle_mem S hS)).1).2
      unfold toggle
      dsimp only
      by_cases hmem : firstDep S hS ∈ S
      · simp only [hmem, ↓reduceIte]
        have hce : (S.erase (firstDep S hS)).card = S.card - 1 := Finset.card_erase_of_mem hmem
        have hSge2 : 2 ≤ S.card := by
          have : 1 ≤ (S.erase (firstDep S hS)).card := by
            simpa [toggle, hmem] using hTpos
          omega
        have hpow : S.card - 1 = (S.card - 2) + 1 := by omega
        have hpow2 : (S.erase (firstDep S hS)).card - 1 = S.card - 2 := by omega
        rw [hpow2, hpow, pow_succ]
        ring
      · simp only [hmem, ↓reduceIte]
        have hci : (insert (firstDep S hS) S).card = S.card + 1 := Finset.card_insert_of_notMem hmem
        have hpow : (insert (firstDep S hS) S).card - 1 = (S.card - 1) + 1 := by omega
        rw [hpow, pow_succ]
        ring
    rw [hcard_parity]
    simp only [hzero_iff]
    ring
  · intro S hS _
    intro heq
    unfold toggle at heq
    dsimp only at heq
    by_cases hmem : firstDep S hS ∈ S
    · simp only [hmem, ↓reduceIte] at heq
      have hnot : firstDep S hS ∉ S.erase (firstDep S hS) := Finset.notMem_erase _ _
      rw [heq] at hnot
      exact hnot hmem
    · simp only [hmem, ↓reduceIte] at heq
      have hin : firstDep S hS ∈ insert (firstDep S hS) S := Finset.mem_insert_self _ _
      rw [heq] at hin
      exact hmem hin
  · intro S hS
    unfold toggle
    dsimp only
    rw [hfirst_toggle S hS]
    by_cases hmem : firstDep S hS ∈ S
    · simp only [hmem, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase hmem]
    · simp only [hmem, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert hmem]

end LinearIndepToggle

/-!
## Crossing 3-AP Triples on `(h, x, y)` Slots
-/

section CrossingTriples

def has3AP {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + c = (2 : ℤ) • b

abbrev Slot (s m l : ℕ) := Fin s ⊕ Fin m ⊕ Fin l

def isXSlot {s m l : ℕ} : Slot s m l → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

def isYSlot {s m l : ℕ} : Slot s m l → Bool
  | Sum.inr (Sum.inr _) => true
  | _ => false

abbrev CrossingTriple (s m l : ℕ) :=
  {t : Slot s m l × Slot s m l × Slot s m l //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    (isXSlot t.1 || isXSlot t.2.1 || isXSlot t.2.2) = true ∧
    (isYSlot t.1 || isYSlot t.2.1 || isYSlot t.2.2) = true}

lemma card_CrossingTriple_le {r s m l : ℕ} (hsm : s + m ≤ r) (hsl : s + l ≤ r) :
    Fintype.card (CrossingTriple s m l) ≤ B_const r := by
  unfold CrossingTriple B_const
  calc Fintype.card {t : Slot s m l × Slot s m l × Slot s m l // _}
      ≤ Fintype.card (Slot s m l × Slot s m l × Slot s m l) := Fintype.card_subtype_le _
    _ = (s + (m + l)) ^ 3 := by
        simp [Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
        ring
    _ ≤ (2 * r) ^ 3 := Nat.pow_le_pow_left (by omega) 3

def slotEquiv (s m l : ℕ) : Slot s m l ≃ Fin (s + (m + l)) :=
  (Equiv.sumCongr (Equiv.refl (Fin s)) finSumFinEquiv).trans finSumFinEquiv

def slotVal {G : Type*} {s m l : ℕ} (h : Fin s → G) (x : Fin m → G) (y : Fin l → G) :
    Slot s m l → G
  | Sum.inl i => h i
  | Sum.inr (Sum.inl j) => x j
  | Sum.inr (Sum.inr k) => y k

def crossingVec (q : ℕ) {s m l : ℕ} (t : CrossingTriple s m l) (p : Slot s m l) : ZMod q :=
  (if p = t.1.1 then (1 : ZMod q) else 0) +
  (if p = t.1.2.2 then (1 : ZMod q) else 0) -
  (if p = t.1.2.1 then (2 : ZMod q) else 0)

lemma crossingVec_ne_zero {q : ℕ} [Fact q.Prime] {s m l : ℕ} (t : CrossingTriple s m l) :
    crossingVec q t ≠ 0 := by
  intro h0
  have h1 := congrFun h0 t.1.1
  unfold crossingVec at h1
  have h12 : t.1.1 ≠ t.1.2.1 := t.2.1
  have h13 : t.1.1 ≠ t.1.2.2 := t.2.2.1
  simp only [↓reduceIte, h12, h13, add_zero, sub_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

lemma sum_crossingVec_smul {q n s m l : ℕ} (t : CrossingTriple s m l)
    (h : Fin s → (Fin n → ZMod q)) (x : Fin m → (Fin n → ZMod q)) (y : Fin l → (Fin n → ZMod q)) :
    ∑ p : Slot s m l, (crossingVec q t p) • slotVal h x y p =
      slotVal h x y t.1.1 + slotVal h x y t.1.2.2 - (2 : ZMod q) • slotVal h x y t.1.2.1 := by
  unfold crossingVec
  simp only [sub_smul, add_smul, ite_smul, zero_smul, one_smul,
             Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
             ↓reduceIte]

lemma crossing_iff_exists_triple {q n s m l : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {V : Finset (Fin n → ZMod q)}
    (h : Fin s → V) (x : Fin m → V) (y : Fin l → V)
    (hinjx : Function.Injective (Fin.append h x))
    (hinjy : Function.Injective (Fin.append h y))
    (hactI : ¬ has3AP (tupleSet h ∪ tupleSet x))
    (hactJ : ¬ has3AP (tupleSet h ∪ tupleSet y)) :
    has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) ↔
      ∃ t : CrossingTriple s m l,
        ∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun i => (h i).1) (fun j => (x j).1) (fun k => (y k).1) p = 0 := by
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hqge : 2 ≤ q := (Fact.out : q.Prime).two_le
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    exact hq2 (le_antisymm hle hqge)
  have htwo_eq : ∀ u : Fin n → ZMod q, (2 : ℤ) • u = (2 : ZMod q) • u := fun u => by
    ext i; simp [two_smul, two_mul]
  have hval_mem : ∀ v, v ∈ (tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y) →
      ∃ p : Slot s m l, slotVal (fun i => (h i).1) (fun j => (x j).1) (fun k => (y k).1) p = v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hI | hJ
    · rcases Finset.mem_union.mp hI with hh | hx
      · rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩; exact ⟨Sum.inl i, rfl⟩
      · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact ⟨Sum.inr (Sum.inl j), rfl⟩
    · rcases Finset.mem_union.mp hJ with hh | hy
      · rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩; exact ⟨Sum.inl i, rfl⟩
      · rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact ⟨Sum.inr (Sum.inr k), rfl⟩
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hap⟩
    -- At least one of {a, b, c} is outside I (so in tupleSet y), and one outside J (so in tupleSet x)
    have hnotI : a ∉ tupleSet h ∪ tupleSet x ∨ b ∉ tupleSet h ∪ tupleSet x ∨ c ∉ tupleSet h ∪ tupleSet x := by
      by_contra h1; push Not at h1
      exact hactI ⟨a, h1.1, b, h1.2.1, c, h1.2.2, hab, hac, hbc, hap⟩
    have hnotJ : a ∉ tupleSet h ∪ tupleSet y ∨ b ∉ tupleSet h ∪ tupleSet y ∨ c ∉ tupleSet h ∪ tupleSet y := by
      by_contra h1; push Not at h1
      exact hactJ ⟨a, h1.1, b, h1.2.1, c, h1.2.2, hab, hac, hbc, hap⟩
    have pickSlot : ∀ v, v ∈ (tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y) →
        ∃ p : Slot s m l,
          slotVal (fun i => (h i).1) (fun j => (x j).1) (fun k => (y k).1) p = v ∧
          (v ∉ tupleSet h ∪ tupleSet y → isXSlot p = true) ∧
          (v ∉ tupleSet h ∪ tupleSet x → isYSlot p = true) := by
      intro v hv
      by_cases hvy : v ∉ tupleSet h ∪ tupleSet y
      · have hvI : v ∈ tupleSet h ∪ tupleSet x := (Finset.mem_union.mp hv).resolve_right hvy
        have hvx : v ∈ tupleSet x := (Finset.mem_union.mp hvI).resolve_left (fun hh => hvy (Finset.mem_union_left _ hh))
        rcases Finset.mem_image.mp hvx with ⟨j, _, rfl⟩
        exact ⟨Sum.inr (Sum.inl j), rfl, fun _ => rfl, fun hnot => absurd hvI hnot⟩
      · by_cases hvx : v ∉ tupleSet h ∪ tupleSet x
        · have hvJ : v ∈ tupleSet h ∪ tupleSet y := (Finset.mem_union.mp hv).resolve_left hvx
          have hvy' : v ∈ tupleSet y := (Finset.mem_union.mp hvJ).resolve_left (fun hh => hvx (Finset.mem_union_left _ hh))
          rcases Finset.mem_image.mp hvy' with ⟨k, _, rfl⟩
          exact ⟨Sum.inr (Sum.inr k), rfl, fun hnot => absurd hvJ hnot, fun _ => rfl⟩
        · rcases hval_mem v hv with ⟨p, hp⟩
          exact ⟨p, hp, fun h1 => absurd h1 (not_not.mpr (not_not.mp hvy)),
                  fun h1 => absurd h1 (not_not.mpr (not_not.mp hvx))⟩
    rcases pickSlot a ha with ⟨pa, hpa, hpaX, hpaY⟩
    rcases pickSlot b hb with ⟨pb, hpb, hpbX, hpbY⟩
    rcases pickSlot c hc with ⟨pc, hpc, hpcX, hpcY⟩
    have hpab : pa ≠ pb := fun heq => hab (by rw [← hpa, ← hpb, heq])
    have hpac : pa ≠ pc := fun heq => hac (by rw [← hpa, ← hpc, heq])
    have hpbc : pb ≠ pc := fun heq => hbc (by rw [← hpb, ← hpc, heq])
    have hX : (isXSlot pa || isXSlot pb || isXSlot pc) = true := by
      rcases hnotJ with h1 | h1 | h1
      · simp [hpaX h1]
      · simp [hpbX h1]
      · simp [hpcX h1]
    have hY : (isYSlot pa || isYSlot pb || isYSlot pc) = true := by
      rcases hnotI with h1 | h1 | h1
      · simp [hpaY h1]
      · simp [hpbY h1]
      · simp [hpcY h1]
    refine ⟨⟨(pa, pb, pc), hpab, hpac, hpbc, hX, hY⟩, ?_⟩
    rw [sum_crossingVec_smul]
    dsimp only
    rw [hpa, hpb, hpc, ← htwo_eq, hap, sub_self]
  · rintro ⟨t, ht0⟩
    rw [sum_crossingVec_smul] at ht0
    set fV := slotVal (fun i => (h i).1) (fun j => (x j).1) (fun k => (y k).1)
    set a := fV t.1.1
    set b := fV t.1.2.1
    set c := fV t.1.2.2
    have hap : a + c = (2 : ℤ) • b := by
      rw [htwo_eq]
      exact sub_eq_zero.mp ht0
    have hmem : ∀ p : Slot s m l, fV p ∈ (tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y) := by
      intro p
      cases p with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      | inr p' =>
        cases p' with
        | inl j => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        | inr k => exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    -- No two of a, b, c can be equal because any two equal forces a = b = c,
    -- whereas among 3 distinct slots at least 2 lie in the same injective row (h++x or h++y)!
    have hnot_all_eq : ¬ (a = b ∧ b = c) := by
      rintro ⟨hab, hbc⟩
      have hac : a = c := hab.trans hbc
      have hx_inj : ∀ p1 p2 : Slot s m l, p1 ≠ p2 → isYSlot p1 = false → isYSlot p2 = false → fV p1 ≠ fV p2 := by
        intro p1 p2 hpne hy1 hy2 hfeq
        apply hpne
        let toApp : ∀ p : Slot s m l, isYSlot p = false → Fin (s + m) := fun p hp =>
          match p with
          | Sum.inl i => Fin.castAdd m i
          | Sum.inr (Sum.inl j) => Fin.natAdd s j
          | Sum.inr (Sum.inr _) => by simp [isYSlot] at hp
        have hval : ∀ p (hp : isYSlot p = false), (Fin.append h x (toApp p hp)).1 = fV p := by
          intro p hp
          cases p with
          | inl i => simp [toApp, fV, slotVal, Fin.append_left]
          | inr p' => cases p' with
            | inl j => simp [toApp, fV, slotVal, Fin.append_right]
            | inr k => simp [isYSlot] at hp
        have heq_app : Fin.append h x (toApp p1 hy1) = Fin.append h x (toApp p2 hy2) :=
          Subtype.ext ((hval p1 hy1).trans (hfeq.trans (hval p2 hy2).symm))
        have hidx := hinjx heq_app
        cases p1 with
        | inl i1 =>
          cases p2 with
          | inl i2 =>
            simp only [toApp] at hidx
            rw [Fin.ext (by simpa using congrArg Fin.val hidx : i1.val = i2.val)]
          | inr p2' => cases p2' with
            | inl j2 =>
              simp only [toApp] at hidx
              have hlt : (Fin.castAdd m i1).val < s := i1.isLt
              have hge : s ≤ (Fin.natAdd s j2).val := Nat.le_add_right s j2.val
              rw [hidx] at hlt; omega
            | inr k2 => simp [isYSlot] at hy2
        | inr p1' => cases p1' with
          | inl j1 =>
            cases p2 with
            | inl i2 =>
              simp only [toApp] at hidx
              have hlt : (Fin.castAdd m i2).val < s := i2.isLt
              have hge : s ≤ (Fin.natAdd s j1).val := Nat.le_add_right s j1.val
              rw [← hidx] at hlt; omega
            | inr p2' => cases p2' with
              | inl j2 =>
                simp only [toApp] at hidx
                rw [Fin.ext (by have := congrArg Fin.val hidx; simp at this; omega : j1.val = j2.val)]
              | inr k2 => simp [isYSlot] at hy2
          | inr k1 => simp [isYSlot] at hy1
      have hy_inj : ∀ p1 p2 : Slot s m l, p1 ≠ p2 → isYSlot p1 = true → isYSlot p2 = true → fV p1 ≠ fV p2 := by
        intro p1 p2 hpne hy1 hy2 hfeq
        apply hpne
        cases p1 with
        | inl _ => simp [isYSlot] at hy1
        | inr p1' => cases p1' with
          | inl _ => simp [isYSlot] at hy1
          | inr k1 =>
            cases p2 with
            | inl _ => simp [isYSlot] at hy2
            | inr p2' => cases p2' with
              | inl _ => simp [isYSlot] at hy2
              | inr k2 =>
                have hky : Function.Injective y := ((injective_append_iff h y).mp hinjy).2.1
                have hk : y k1 = y k2 := Subtype.ext hfeq
                rw [hky hk]
      cases h1 : isYSlot t.1.1 <;> cases h2 : isYSlot t.1.2.1 <;> cases h3 : isYSlot t.1.2.2
      · exact hx_inj t.1.1 t.1.2.1 t.2.1 h1 h2 hab
      · exact hx_inj t.1.1 t.1.2.1 t.2.1 h1 h2 hab
      · exact hx_inj t.1.1 t.1.2.2 t.2.2.1 h1 h3 hac
      · exact hy_inj t.1.2.1 t.1.2.2 t.2.2.2.1 h2 h3 hbc
      · exact hx_inj t.1.2.1 t.1.2.2 t.2.2.2.1 h2 h3 hbc
      · exact hy_inj t.1.1 t.1.2.2 t.2.2.1 h1 h3 hac
      · exact hy_inj t.1.1 t.1.2.1 t.2.1 h1 h2 hab
      · exact hy_inj t.1.1 t.1.2.1 t.2.1 h1 h2 hab
    have hab : a ≠ b := by
      intro h1
      apply hnot_all_eq
      refine ⟨h1, ?_⟩
      rw [h1, htwo_eq, two_smul] at hap
      exact (add_left_cancel hap).symm
    have hbc : b ≠ c := by
      intro h1
      apply hnot_all_eq
      refine ⟨?_, h1⟩
      rw [← h1, htwo_eq, two_smul] at hap
      exact add_right_cancel hap
    have hac : a ≠ c := by
      intro h1
      apply hnot_all_eq
      have h2a : a + a = (2 : ZMod q) • a := by ext i; simp [two_mul]
      rw [← h1, h2a, htwo_eq] at hap
      have h2eq : (2 : ZMod q) • (a - b) = 0 := by rw [smul_sub, hap, sub_self]
      have hab' : a = b := sub_eq_zero.mp ((smul_eq_zero.mp h2eq).resolve_left h2ne)
      exact ⟨hab', hab'.symm.trans h1⟩
    exact ⟨a, hmem t.1.1, b, hmem t.1.2.1, c, hmem t.1.2.2, hab, hac, hbc, hap⟩

/-- Every crossing triple `t` has a singleton slot on at least one of the two sides (`x` or `y`),
    with coefficient `1` or `-2` (both nonzero in `ZMod q` for odd prime `q`). -/
lemma crossing_has_singleton_side {s m l : ℕ} (t : CrossingTriple s m l) :
    (∃ j0 : Fin m,
      (∀ j : Fin m, j ≠ j0 →
        t.1.1 ≠ Sum.inr (Sum.inl j) ∧ t.1.2.1 ≠ Sum.inr (Sum.inl j) ∧ t.1.2.2 ≠ Sum.inr (Sum.inl j)) ∧
      (t.1.1 = Sum.inr (Sum.inl j0) ∨ t.1.2.1 = Sum.inr (Sum.inl j0) ∨ t.1.2.2 = Sum.inr (Sum.inl j0))) ∨
    (∃ k0 : Fin l,
      (∀ k : Fin l, k ≠ k0 →
        t.1.1 ≠ Sum.inr (Sum.inr k) ∧ t.1.2.1 ≠ Sum.inr (Sum.inr k) ∧ t.1.2.2 ≠ Sum.inr (Sum.inr k)) ∧
      (t.1.1 = Sum.inr (Sum.inr k0) ∨ t.1.2.1 = Sum.inr (Sum.inr k0) ∨ t.1.2.2 = Sum.inr (Sum.inr k0))) := by
  rcases t with ⟨⟨p1, p2, p3⟩, h12, h13, h23, hX, hY⟩
  cases p1 with
  | inl i1 =>
    cases p2 with
    | inl i2 => simp [isXSlot] at hX; cases p3 with
      | inl _ => simp at hX
      | inr p3' => cases p3' with
        | inl _ => simp [isYSlot] at hY
        | inr _ => simp at hX
    | inr p2' => cases p2' with
      | inl j2 =>
        cases p3 with
        | inl _ => simp [isYSlot] at hY
        | inr p3' => cases p3' with
          | inl _ => simp [isYSlot] at hY
          | inr k3 =>
            left
            refine ⟨j2, fun j hj => ⟨by simp, by simp [Ne.symm hj], by simp⟩, Or.inr (Or.inl rfl)⟩
      | inr k2 =>
        cases p3 with
        | inl _ => simp [isXSlot] at hX
        | inr p3' => cases p3' with
          | inl j3 =>
            left
            refine ⟨j3, fun j hj => ⟨by simp, by simp, by simp [Ne.symm hj]⟩, Or.inr (Or.inr rfl)⟩
          | inr _ => simp [isXSlot] at hX
  | inr p1' => cases p1' with
    | inl j1 =>
      cases p2 with
      | inl _ =>
        cases p3 with
        | inl _ => simp [isYSlot] at hY
        | inr p3' => cases p3' with
          | inl _ => simp [isYSlot] at hY
          | inr k3 =>
            left
            refine ⟨j1, fun j hj => ⟨by simp [Ne.symm hj], by simp, by simp⟩, Or.inl rfl⟩
      | inr p2' => cases p2' with
        | inl j2 =>
          cases p3 with
          | inl _ => simp [isYSlot] at hY
          | inr p3' => cases p3' with
            | inl _ => simp [isYSlot] at hY
            | inr k3 =>
              right
              refine ⟨k3, fun k hk => ⟨by simp, by simp, by simp [Ne.symm hk]⟩, Or.inr (Or.inr rfl)⟩
        | inr k2 =>
          cases p3 with
          | inl _ =>
            left
            refine ⟨j1, fun j hj => ⟨by simp [Ne.symm hj], by simp, by simp⟩, Or.inl rfl⟩
          | inr p3' => cases p3' with
            | inl j3 =>
              right
              refine ⟨k2, fun k hk => ⟨by simp, by simp [Ne.symm hk], by simp⟩, Or.inr (Or.inl rfl)⟩
            | inr k3 =>
              left
              refine ⟨j1, fun j hj => ⟨by simp [Ne.symm hj], by simp, by simp⟩, Or.inl rfl⟩
    | inr k1 =>
      cases p2 with
      | inl _ =>
        cases p3 with
        | inl _ => simp [isXSlot] at hX
        | inr p3' => cases p3' with
          | inl j3 =>
            left
            refine ⟨j3, fun j hj => ⟨by simp, by simp, by simp [Ne.symm hj]⟩, Or.inr (Or.inr rfl)⟩
          | inr _ => simp [isXSlot] at hX
      | inr p2' => cases p2' with
        | inl j2 =>
          cases p3 with
          | inl _ =>
            left
            refine ⟨j2, fun j hj => ⟨by simp, by simp [Ne.symm hj], by simp⟩, Or.inr (Or.inl rfl)⟩
          | inr p3' => cases p3' with
            | inl j3 =>
              right
              refine ⟨k1, fun k hk => ⟨by simp [Ne.symm hk], by simp, by simp⟩, Or.inl rfl⟩
            | inr k3 =>
              left
              refine ⟨j2, fun j hj => ⟨by simp, by simp [Ne.symm hj], by simp⟩, Or.inr (Or.inl rfl)⟩
        | inr k2 =>
          cases p3 with
          | inl _ => simp [isXSlot] at hX
          | inr p3' => cases p3' with
            | inl j3 =>
              left
              refine ⟨j3, fun j hj => ⟨by simp, by simp, by simp [Ne.symm hj]⟩, Or.inr (Or.inr rfl)⟩
            | inr _ => simp [isXSlot] at hX

end CrossingTriples

end UnconditionalLasserre
