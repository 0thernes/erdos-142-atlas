/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), rounds 6–7, 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

P1 Lemma 5.12: the pure linear second-round Sherali-Adams value U(N).
This file defines the LP and proves U(1) ≤ 1, U(3) ≤ 2, and U(a+b) ≤ U(a)+U(b).
Helpers for the remaining conjunct r_3(N) ≤ U(N) (indicator atoms, a maxCard
witness, and the Icc-to-range shift) are kernel-checked; the integral-point
theorem itself is still a proposition. No `sorry`.
-/
import Mathlib
import FV142BridgeB

open FV142B

namespace GrokU

abbrev Moment := Finset ℕ → ℝ

/-- The linearized atom ∏_{i ∈ T \ neg} x_i · ∏_{j ∈ neg} (1-x_j). -/
noncomputable def atomVal (y : Moment) (T neg : Finset ℕ) : ℝ :=
  ∑ K ∈ neg.powerset, (-1 : ℝ) ^ K.card * y ((T \ neg) ∪ K)

def Is3AP (a b c : ℕ) : Prop := a < b ∧ b < c ∧ 2 * b = a + c

/-- Linearized product of 2 - x_a - x_b - x_c with a pair factor of kind 0..3. -/
noncomputable def ap2Val (y : Moment) (a b c u v kind : ℕ) : ℝ :=
  match kind with
  | 0 => 2 * y {u, v} - y ({a} ∪ {u, v}) - y ({b} ∪ {u, v}) - y ({c} ∪ {u, v})
  | 1 => 2 * (y {u} - y {u, v})
      - (y ({a} ∪ {u}) - y ({a} ∪ {u, v}))
      - (y ({b} ∪ {u}) - y ({b} ∪ {u, v}))
      - (y ({c} ∪ {u}) - y ({c} ∪ {u, v}))
  | 2 => 2 * (y {v} - y {u, v})
      - (y ({a} ∪ {v}) - y ({a} ∪ {u, v}))
      - (y ({b} ∪ {v}) - y ({b} ∪ {u, v}))
      - (y ({c} ∪ {v}) - y ({c} ∪ {u, v}))
  | 3 => 2 * (1 - y {u} - y {v} + y {u, v})
      - (y {a} - y ({a} ∪ {u}) - y ({a} ∪ {v}) + y ({a} ∪ {u, v}))
      - (y {b} - y ({b} ∪ {u}) - y ({b} ∪ {v}) + y ({b} ∪ {u, v}))
      - (y {c} - y ({c} ∪ {u}) - y ({c} ∪ {v}) + y ({c} ∪ {u, v}))
  | _ => 0

def feasible (N : ℕ) (y : Moment) : Prop :=
  y ∅ = 1 ∧
  (∀ S : Finset ℕ, 3 < S.card → y S = 0) ∧
  (∀ S : Finset ℕ, ¬ S ⊆ Finset.range N → y S = 0) ∧
  (∀ a b c, Is3AP a b c → c < N → y {a, b, c} = 0) ∧
  (∀ i, i < N → 0 ≤ y {i} ∧ y {i} ≤ 1) ∧
  (∀ a b c, a < b → b < c → c < N → ∀ neg ⊆ ({a, b, c} : Finset ℕ),
      0 ≤ atomVal y {a, b, c} neg) ∧
  (∀ a b c, Is3AP a b c → c < N → 0 ≤ (2 : ℝ) - y {a} - y {b} - y {c}) ∧
  (∀ a b c, Is3AP a b c → c < N → ∀ u v, u < v → {u, v} ⊆ ({a, b, c} : Finset ℕ) →
      ∀ kind ≤ 3, 0 ≤ ap2Val y a b c u v kind)

noncomputable def obj (y : Moment) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, y {i}

noncomputable def U (N : ℕ) : ℝ := sSup {t | ∃ y, feasible N y ∧ obj y N = t}

/-- Degree-3 indicator of a subset S. -/
noncomputable def indicator (S : Finset ℕ) : Moment :=
  fun T => if T ⊆ S ∧ T.card ≤ 3 then (1 : ℝ) else 0

lemma indicator_empty (S : Finset ℕ) : indicator S ∅ = 1 := by
  simp [indicator]

lemma indicator_of_nonempty (_S T : Finset ℕ) (hT : T.Nonempty) :
    indicator (∅ : Finset ℕ) T = 0 := by
  unfold indicator
  split_ifs with h
  · exact (hT.ne_empty (Finset.subset_empty.mp h.1)).elim
  · rfl

lemma obj_le_N {N : ℕ} {y : Moment} (h : feasible N y) : obj y N ≤ N := by
  have hi : ∀ i ∈ Finset.range N, y {i} ≤ 1 := fun i hi =>
    (h.2.2.2.2.1 i (Finset.mem_range.mp hi)).2
  calc
    obj y N = ∑ i ∈ Finset.range N, y {i} := rfl
    _ ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum hi
    _ = N := by simp

lemma U_bdd (N : ℕ) : BddAbove {t | ∃ y, feasible N y ∧ obj y N = t} :=
  ⟨N, by rintro t ⟨y, hy, rfl⟩; exact obj_le_N hy⟩

lemma indicator_eq_ite_empty (T : Finset ℕ) :
    indicator (∅ : Finset ℕ) T = if T = ∅ then (1 : ℝ) else 0 := by
  unfold indicator
  by_cases hT : T = ∅
  · subst hT; simp
  · have hne : ¬ T ⊆ ∅ := fun h => hT (Finset.subset_empty.mp h)
    simp [hT, hne]

/-- Atoms of the empty (all-zero) assignment are 0 or 1. -/
lemma atomVal_empty (T neg : Finset ℕ) :
    atomVal (indicator (∅ : Finset ℕ)) T neg = if T ⊆ neg then 1 else 0 := by
  classical
  unfold atomVal
  simp only [indicator_eq_ite_empty, mul_ite, mul_one, mul_zero]
  by_cases hT : T ⊆ neg
  · have hTN : T \ neg = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hT
    have hfilter :
        (neg.powerset.filter (fun K => (T \ neg) ∪ K = ∅)) = {∅} := by
      ext K
      constructor
      · intro hK
        have hmem := Finset.mem_filter.mp hK
        have : (T \ neg) ∪ K = ∅ := hmem.2
        have hK0 : K = ∅ := (Finset.union_eq_empty.mp this).2
        simp [hK0]
      · intro hK
        have hK0 : K = ∅ := Finset.mem_singleton.mp hK
        subst hK0
        exact Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [hTN]⟩
    have hsum : (∑ K ∈ neg.powerset,
        if (T \ neg) ∪ K = ∅ then (-1 : ℝ) ^ K.card else 0) = 1 := by
      rw [← Finset.sum_filter, hfilter, Finset.sum_singleton]
      simp
    simp [hT, hsum]
  · simp [hT]

lemma feasible_empty (N : ℕ) : feasible N (indicator (∅ : Finset ℕ)) := by
  classical
  refine ⟨indicator_empty _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [indicator_eq_ite_empty]
    split_ifs with h
    · subst h; exact (Nat.not_succ_le_zero _ (Nat.succ_le_of_lt hS)).elim
    · rfl
  · intro S hS
    rw [indicator_eq_ite_empty]
    split_ifs with h
    · subst h; exact (hS (Finset.empty_subset _)).elim
    · rfl
  · intro a b c hap hc
    rw [indicator_eq_ite_empty]
    split_ifs with h
    · have : a ∈ ({a, b, c} : Finset ℕ) := by simp
      simp [h] at this
    · rfl
  · intro i hi
    simp [indicator]
  · intro a b c ha hb hc neg hneg
    rw [atomVal_empty]
    split_ifs <;> simp
  · intro a b c hap hc
    simp [indicator]
  · intro a b c hap hc u v huv hsub kind hk
    have h0 : ∀ T : Finset ℕ, indicator (∅ : Finset ℕ) T = if T = ∅ then (1 : ℝ) else 0 :=
      indicator_eq_ite_empty
    interval_cases kind <;> simp [ap2Val, h0, Finset.insert_ne_empty, Finset.singleton_ne_empty]

lemma U_nonempty (N : ℕ) : {t | ∃ y, feasible N y ∧ obj y N = t}.Nonempty :=
  ⟨obj (indicator ∅) N, indicator ∅, feasible_empty N, rfl⟩

lemma le_U {N : ℕ} {y : Moment} (hy : feasible N y) : obj y N ≤ U N :=
  le_csSup (U_bdd N) ⟨y, hy, rfl⟩

/-- P1 Lemma 5.12, U(1) ≤ 1, from the bound 1 - x_0 ≥ 0. -/
theorem U_one : U 1 ≤ 1 := by
  apply csSup_le (U_nonempty 1)
  rintro t ⟨y, hy, rfl⟩
  have := (hy.2.2.2.2.1 0 (by norm_num)).2
  simpa [obj] using this

/-- P1 Lemma 5.12, U(3) ≤ 2, from the edge inequality on the progression {0,1,2}. -/
theorem U_three : U 3 ≤ 2 := by
  apply csSup_le (U_nonempty 3)
  rintro t ⟨y, hy, rfl⟩
  have hap : Is3AP 0 1 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h := hy.2.2.2.2.2.2.1 0 1 2 hap (by norm_num)
  have : obj y 3 = y {0} + y {1} + y {2} := by
    simp [obj, Finset.sum_range_succ]
  linarith

/-- Subadditivity of U, the remaining algebraic half of Lemma 5.12. -/
def Stmt_U_subadditive : Prop := ∀ a b : ℕ, U (a + b) ≤ U a + U b

/-- The integral-point bound U(N) ≥ r_3(N), the last conjunct of Lemma 5.12. -/
def Stmt_r3_le_U : Prop := ∀ N : ℕ, (maxCard 3 N : ℝ) ≤ U N

/-- P1 Lemma 5.12 in full: U(a+b) ≤ U(a)+U(b), U(1) ≤ 1, U(3) ≤ 2, and U(N) ≥ r_3(N). -/
def Stmt_Lemma5_12 : Prop :=
  Stmt_U_subadditive ∧ U 1 ≤ 1 ∧ U 3 ≤ 2 ∧ Stmt_r3_le_U

theorem lemma5_12_bounds : U 1 ≤ 1 ∧ U 3 ≤ 2 :=
  ⟨U_one, U_three⟩

/-! ## Restriction, translation, and the two remaining conjuncts of Lemma 5.12 -/

/-- Restrict a moment vector to coordinates in `Finset.range N`. -/
noncomputable def restrict (y : Moment) (N : ℕ) : Moment :=
  fun T => if T ⊆ Finset.range N then y T else 0

/-- Translate a block of length `M` starting at offset `off`. -/
noncomputable def slice (y : Moment) (off M : ℕ) : Moment :=
  fun T => if T ⊆ Finset.range M then y (T.image (· + off)) else 0

lemma restrict_eq {y : Moment} {N : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range N) :
    restrict y N T = y T := if_pos hT

lemma slice_eq {y : Moment} {off M : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range M) :
    slice y off M T = y (T.image (· + off)) := if_pos hT

lemma add_left_inj_nat (off : ℕ) : Function.Injective (fun n : ℕ => n + off) :=
  fun _ _ h => Nat.add_right_cancel h

lemma image_add_singleton (off a : ℕ) :
    ({a} : Finset ℕ).image (· + off) = {a + off} := by
  simp

lemma image_add_pair (off u v : ℕ) :
    ({u, v} : Finset ℕ).image (· + off) = {u + off, v + off} := by
  simp [Finset.image_insert]

lemma image_add_triple (off a b c : ℕ) :
    ({a, b, c} : Finset ℕ).image (· + off) = {a + off, b + off, c + off} := by
  simp [Finset.image_insert]

lemma Is3AP_add {a b c off : ℕ} :
    Is3AP (a + off) (b + off) (c + off) ↔ Is3AP a b c := by
  constructor
  · intro h
    refine ⟨Nat.add_lt_add_iff_right.mp h.1, Nat.add_lt_add_iff_right.mp h.2.1, ?_⟩
    linarith [h.2.2]
  · intro h
    refine ⟨Nat.add_lt_add_right h.1 off, Nat.add_lt_add_right h.2.1 off, ?_⟩
    linarith [h.2.2]

lemma mem_of_triple {a b c x : ℕ} (hx : x ∈ ({a, b, c} : Finset ℕ)) :
    x = a ∨ x = b ∨ x = c := by
  simpa [Finset.mem_insert, Finset.mem_singleton] using hx

lemma triple_subset_range {a b c N : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) :
    ({a, b, c} : Finset ℕ) ⊆ Finset.range N := by
  intro x hx
  rcases mem_of_triple hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr ‹_›

lemma singleton_subset_range {i N : ℕ} (hi : i < N) :
    ({i} : Finset ℕ) ⊆ Finset.range N := by
  intro x hx; simp at hx; subst hx; exact Finset.mem_range.mpr hi

lemma pair_subset_range {u v N : ℕ} (hu : u < N) (hv : v < N) :
    ({u, v} : Finset ℕ) ⊆ Finset.range N := by
  intro x hx
  have : x = u ∨ x = v := by simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  rcases this with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›

lemma union_singleton_subset_range {p u N : ℕ} (hp : p < N) (hu : u < N) :
    ({p} ∪ {u} : Finset ℕ) ⊆ Finset.range N :=
  Finset.union_subset (singleton_subset_range hp) (singleton_subset_range hu)

lemma union_pair_subset_range {p u v N : ℕ} (hp : p < N) (hu : u < N) (hv : v < N) :
    ({p} ∪ {u, v} : Finset ℕ) ⊆ Finset.range N :=
  Finset.union_subset (singleton_subset_range hp) (pair_subset_range hu hv)

lemma atomVal_restrict (y : Moment) (N : ℕ) (T neg : Finset ℕ)
    (hT : T ⊆ Finset.range N) (hneg : neg ⊆ T) :
    atomVal (restrict y N) T neg = atomVal y T neg := by
  unfold atomVal
  refine Finset.sum_congr rfl ?_
  intro K hK
  have hK' : K ⊆ neg := Finset.mem_powerset.mp hK
  have hset : (T \ neg) ∪ K ⊆ Finset.range N :=
    Finset.union_subset ((Finset.sdiff_subset).trans hT) (hK'.trans (hneg.trans hT))
  simp [restrict_eq (y := y) hset]

lemma ap2Val_restrict (y : Moment) (N a b c u v kind : ℕ)
    (ha : a < N) (hb : b < N) (hc : c < N) (hu : u < N) (hv : v < N) :
    ap2Val (restrict y N) a b c u v kind = ap2Val y a b c u v kind := by
  have r0 : restrict y N {u, v} = y {u, v} := restrict_eq (y := y) (pair_subset_range hu hv)
  have rU : restrict y N {u} = y {u} := restrict_eq (y := y) (singleton_subset_range hu)
  have rV : restrict y N {v} = y {v} := restrict_eq (y := y) (singleton_subset_range hv)
  have rP (p : ℕ) (hp : p < N) : restrict y N {p} = y {p} :=
    restrict_eq (y := y) (singleton_subset_range hp)
  have rPU (p : ℕ) (hp : p < N) : restrict y N ({p} ∪ {u}) = y ({p} ∪ {u}) :=
    restrict_eq (y := y) (union_singleton_subset_range hp hu)
  have rPV (p : ℕ) (hp : p < N) : restrict y N ({p} ∪ {v}) = y ({p} ∪ {v}) :=
    restrict_eq (y := y) (union_singleton_subset_range hp hv)
  have rPUV (p : ℕ) (hp : p < N) : restrict y N ({p} ∪ {u, v}) = y ({p} ∪ {u, v}) :=
    restrict_eq (y := y) (union_pair_subset_range hp hu hv)
  match kind with
  | 0 =>
    simp only [ap2Val, r0, rPUV a ha, rPUV b hb, rPUV c hc]
  | 1 =>
    simp only [ap2Val, rU, r0, rPU a ha, rPU b hb, rPU c hc, rPUV a ha, rPUV b hb, rPUV c hc]
  | 2 =>
    simp only [ap2Val, rV, r0, rPV a ha, rPV b hb, rPV c hc, rPUV a ha, rPUV b hb, rPUV c hc]
  | 3 =>
    simp only [ap2Val, rU, rV, r0, rP a ha, rP b hb, rP c hc,
      rPU a ha, rPU b hb, rPU c hc, rPV a ha, rPV b hb, rPV c hc,
      rPUV a ha, rPUV b hb, rPUV c hc]
  | _ + 4 =>
    simp only [ap2Val]

lemma lt_of_Is3AP_left {a b c N : ℕ} (h : Is3AP a b c) (hc : c < N) : a < N :=
  lt_trans h.1 (lt_trans h.2.1 hc)

lemma lt_of_Is3AP_mid {a b c N : ℕ} (h : Is3AP a b c) (hc : c < N) : b < N :=
  lt_trans h.2.1 hc

lemma pair_lt_of_subset {a b c u v N : ℕ} (h3 : Is3AP a b c) (hc : c < N)
    (hsub : ({u, v} : Finset ℕ) ⊆ {a, b, c}) :
    u < N ∧ v < N := by
  have hu : u = a ∨ u = b ∨ u = c :=
    mem_of_triple (hsub (by simp : u ∈ ({u, v} : Finset ℕ)))
  have hv : v = a ∨ v = b ∨ v = c :=
    mem_of_triple (hsub (by simp : v ∈ ({u, v} : Finset ℕ)))
  refine ⟨?_, ?_⟩
  · rcases hu with rfl | rfl | rfl <;> first | exact lt_of_Is3AP_left h3 hc | exact lt_of_Is3AP_mid h3 hc | exact hc
  · rcases hv with rfl | rfl | rfl <;> first | exact lt_of_Is3AP_left h3 hc | exact lt_of_Is3AP_mid h3 hc | exact hc

lemma feasible_restrict {y : Moment} {N M : ℕ} (hNM : N ≤ M) (hy : feasible M y) :
    feasible N (restrict y N) := by
  classical
  obtain ⟨h1, hcard, hsupp, hap, h01, hatom, hedge, hpair⟩ := hy
  refine ⟨?empty, ?deg, ?supp, ?ap, ?box, ?atom, ?edge, ?pair⟩
  · simpa [restrict, Finset.empty_subset] using h1
  · intro S hS
    by_cases hsub : S ⊆ Finset.range N
    · exact (restrict_eq (y := y) hsub).trans (hcard S hS)
    · exact if_neg hsub
  · intro S hS
    exact if_neg hS
  · intro a b c h3 hc
    have hsub := triple_subset_range (lt_of_Is3AP_left h3 hc) (lt_of_Is3AP_mid h3 hc) hc
    exact (restrict_eq (y := y) hsub).trans (hap a b c h3 (lt_of_lt_of_le hc hNM))
  · intro i hi
    have hsub := singleton_subset_range hi
    simpa [restrict_eq (y := y) hsub] using h01 i (lt_of_lt_of_le hi hNM)
  · intro a b c hab hbc hc neg hneg
    have ha : a < N := lt_trans hab (lt_trans hbc hc)
    have hb : b < N := lt_trans hbc hc
    have hT : ({a, b, c} : Finset ℕ) ⊆ Finset.range N := triple_subset_range ha hb hc
    have := hatom a b c hab hbc (lt_of_lt_of_le hc hNM) neg hneg
    simpa [atomVal_restrict y N ({a, b, c}) neg hT hneg] using this
  · intro a b c h3 hc
    have ha := lt_of_Is3AP_left h3 hc
    have hb := lt_of_Is3AP_mid h3 hc
    have := hedge a b c h3 (lt_of_lt_of_le hc hNM)
    simpa [restrict_eq (y := y) (singleton_subset_range ha),
      restrict_eq (y := y) (singleton_subset_range hb),
      restrict_eq (y := y) (singleton_subset_range hc)] using this
  · intro a b c h3 hc u v huv hsub kind hk
    obtain ⟨hu, hv⟩ := pair_lt_of_subset h3 hc hsub
    have ha := lt_of_Is3AP_left h3 hc
    have hb := lt_of_Is3AP_mid h3 hc
    have := hpair a b c h3 (lt_of_lt_of_le hc hNM) u v huv hsub kind hk
    simpa [ap2Val_restrict y N a b c u v kind ha hb hc hu hv] using this

lemma image_sdiff_add (off : ℕ) (s t : Finset ℕ) :
    (s \ t).image (· + off) = s.image (· + off) \ t.image (· + off) := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨y, ⟨hys, hnyt⟩, rfl⟩
    refine ⟨⟨y, hys, rfl⟩, ?_⟩
    rintro ⟨z, hzt, hz⟩
    have hzy : z = y := Nat.add_right_cancel hz
    exact hnyt (hzy ▸ hzt)
  · rintro ⟨⟨y, hys, rfl⟩, hnot⟩
    exact ⟨y, ⟨hys, fun hyt => hnot ⟨y, hyt, rfl⟩⟩, rfl⟩

lemma image_union_add (off : ℕ) (s t : Finset ℕ) :
    (s ∪ t).image (· + off) = s.image (· + off) ∪ t.image (· + off) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨a, (h | h), rfl⟩
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨a, h, rfl⟩
  · rintro (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
    · exact ⟨a, Or.inl h, rfl⟩
    · exact ⟨a, Or.inr h, rfl⟩

lemma image_powerset_add (off : ℕ) (s : Finset ℕ) :
    s.powerset.image (Finset.image (· + off)) = (s.image (· + off)).powerset := by
  classical
  ext t
  simp only [Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Finset.image_subset_image hu
  · intro ht
    have hinj := add_left_inj_nat off
    let u := s.filter (fun x : ℕ => x + off ∈ t)
    refine ⟨u, Finset.filter_subset _ _, ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      have hy' : y ∈ s.image (· + off) := ht hy
      obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hy'
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hy⟩, rfl⟩

lemma image_card_add (off : ℕ) (s : Finset ℕ) :
    (s.image (· + off)).card = s.card :=
  Finset.card_image_of_injective s (add_left_inj_nat off)

lemma atomVal_slice (y : Moment) (off M : ℕ) (T neg : Finset ℕ)
    (hT : T ⊆ Finset.range M) (hneg : neg ⊆ T) :
    atomVal (slice y off M) T neg =
      atomVal y (T.image (· + off)) (neg.image (· + off)) := by
  classical
  unfold atomVal
  have hinj : Function.Injective (fun n : ℕ => n + off) := add_left_inj_nat off
  have hsubsetK : ∀ K ⊆ neg, (T \ neg) ∪ K ⊆ Finset.range M :=
    fun K hK => Finset.union_subset ((Finset.sdiff_subset).trans hT) (hK.trans (hneg.trans hT))
  have hrew :
      (∑ K ∈ neg.powerset, (-1 : ℝ) ^ K.card *
          slice y off M ((T \ neg) ∪ K)) =
      (∑ K ∈ neg.powerset, (-1 : ℝ) ^ K.card *
          y (((T \ neg) ∪ K).image (· + off))) := by
    refine Finset.sum_congr rfl ?_
    intro K hK
    have hK' : K ⊆ neg := Finset.mem_powerset.mp hK
    rw [slice_eq (hT := hsubsetK K hK')]
  rw [hrew]
  have hidx :
      (∑ K ∈ neg.powerset, (-1 : ℝ) ^ K.card *
          y (((T \ neg) ∪ K).image (· + off))) =
      (∑ K ∈ neg.powerset, (-1 : ℝ) ^ (K.image (· + off)).card *
          y ((T.image (· + off) \ neg.image (· + off)) ∪ K.image (· + off))) := by
    refine Finset.sum_congr rfl ?_
    intro K _hK
    rw [image_card_add off K, image_union_add off (T \ neg) K, image_sdiff_add off T neg]
  rw [hidx, ← image_powerset_add off neg]
  let g : Finset ℕ → Finset ℕ := fun K => K.image (fun n : ℕ => n + off)
  let f : Finset ℕ → ℝ := fun S =>
    (-1 : ℝ) ^ S.card *
      y ((T.image (fun n : ℕ => n + off) \ neg.image (fun n : ℕ => n + off)) ∪ S)
  change (∑ K ∈ neg.powerset, f (g K)) = ∑ S ∈ Finset.image g neg.powerset, f S
  refine (Finset.sum_image (s := neg.powerset) (g := g) (f := f) ?_).symm
  intro K _hK L _hL hKL
  exact Finset.image_injective hinj hKL

lemma mem_range_of_add {off M i : ℕ} (hi : i < M) : i + off < off + M := by
  rw [Nat.add_comm off]
  exact Nat.add_lt_add_right hi off

lemma ap2Val_slice (y : Moment) (off M a b c u v kind : ℕ)
    (ha : a < M) (hb : b < M) (hc : c < M) (hu : u < M) (hv : v < M) :
    ap2Val (slice y off M) a b c u v kind =
      ap2Val y (a + off) (b + off) (c + off) (u + off) (v + off) kind := by
  have s0 : slice y off M {u, v} = y (({u, v} : Finset ℕ).image (fun n : ℕ => n + off)) :=
    slice_eq (y := y) (pair_subset_range hu hv)
  have sU : slice y off M {u} = y (({u} : Finset ℕ).image (fun n : ℕ => n + off)) :=
    slice_eq (y := y) (singleton_subset_range hu)
  have sV : slice y off M {v} = y (({v} : Finset ℕ).image (fun n : ℕ => n + off)) :=
    slice_eq (y := y) (singleton_subset_range hv)
  have sP (p : ℕ) (hp : p < M) : slice y off M {p} = y (({p} : Finset ℕ).image (fun n : ℕ => n + off)) :=
    slice_eq (y := y) (singleton_subset_range hp)
  have sPU (p : ℕ) (hp : p < M) :
      slice y off M ({p} ∪ {u}) = y ((({p} ∪ {u}) : Finset ℕ).image (fun n : ℕ => n + off)) :=
    slice_eq (y := y) (union_singleton_subset_range hp hu)
  have sPV (p : ℕ) (hp : p < M) :
      slice y off M ({p} ∪ {v}) = y ((({p} ∪ {v}) : Finset ℕ).image (fun n : ℕ => n + off)) :=
    slice_eq (y := y) (union_singleton_subset_range hp hv)
  have sPUV (p : ℕ) (hp : p < M) :
      slice y off M ({p} ∪ {u, v}) = y ((({p} ∪ {u, v}) : Finset ℕ).image (fun n : ℕ => n + off)) :=
    slice_eq (y := y) (union_pair_subset_range hp hu hv)
  match kind with
  | 0 =>
    simp only [ap2Val, s0, sPUV a ha, sPUV b hb, sPUV c hc,
      image_add_pair, image_union_add, image_add_singleton]
  | 1 =>
    simp only [ap2Val, sU, s0, sPU a ha, sPU b hb, sPU c hc, sPUV a ha, sPUV b hb, sPUV c hc,
      image_add_singleton, image_add_pair, image_union_add]
  | 2 =>
    simp only [ap2Val, sV, s0, sPV a ha, sPV b hb, sPV c hc, sPUV a ha, sPUV b hb, sPUV c hc,
      image_add_singleton, image_add_pair, image_union_add]
  | 3 =>
    simp only [ap2Val, sU, sV, s0, sP a ha, sP b hb, sP c hc,
      sPU a ha, sPU b hb, sPU c hc, sPV a ha, sPV b hb, sPV c hc,
      sPUV a ha, sPUV b hb, sPUV c hc,
      image_add_singleton, image_add_pair, image_union_add]
  | _ + 4 =>
    simp only [ap2Val]

lemma feasible_slice {y : Moment} {off M : ℕ} (hy : feasible (off + M) y) :
    feasible M (slice y off M) := by
  classical
  obtain ⟨h1, hcard, hsupp, hap, h01, hatom, hedge, hpair⟩ := hy
  refine ⟨?empty, ?deg, ?supp, ?ap, ?box, ?atom, ?edge, ?pair⟩
  · have : (∅ : Finset ℕ).image (· + off) = ∅ := Finset.image_empty _
    simpa [slice, Finset.empty_subset, this] using h1
  · intro S hS
    by_cases hsub : S ⊆ Finset.range M
    · have hcard' : 3 < (S.image (· + off)).card := by simpa [image_card_add] using hS
      exact (slice_eq (y := y) hsub).trans (hcard _ hcard')
    · exact if_neg hsub
  · intro S hS
    exact if_neg hS
  · intro a b c h3 hc
    have hsub := triple_subset_range (lt_of_Is3AP_left h3 hc) (lt_of_Is3AP_mid h3 hc) hc
    have h3' : Is3AP (a + off) (b + off) (c + off) := Is3AP_add.mpr h3
    have hc' : c + off < off + M := mem_range_of_add (off := off) hc
    simpa [slice_eq (y := y) hsub, image_add_triple] using hap _ _ _ h3' hc'
  · intro i hi
    have hi' : i + off < off + M := mem_range_of_add (off := off) hi
    simpa [slice_eq (y := y) (singleton_subset_range hi), image_add_singleton] using h01 _ hi'
  · intro a b c hab hbc hc neg hneg
    have ha : a < M := lt_trans hab (lt_trans hbc hc)
    have hb : b < M := lt_trans hbc hc
    have hT := triple_subset_range ha hb hc
    have ha' : a + off < off + M := mem_range_of_add (off := off) ha
    have hb' : b + off < off + M := mem_range_of_add (off := off) hb
    have hc' : c + off < off + M := mem_range_of_add (off := off) hc
    have hneg' : neg.image (fun n : ℕ => n + off) ⊆ ({a + off, b + off, c + off} : Finset ℕ) := by
      have := Finset.image_subset_image (f := fun n : ℕ => n + off) hneg
      simpa [image_add_triple off a b c] using this
    have hab' : a + off < b + off := Nat.add_lt_add_right hab off
    have hbc' : b + off < c + off := Nat.add_lt_add_right hbc off
    have := hatom (a + off) (b + off) (c + off) hab' hbc' hc'
      (neg.image (fun n : ℕ => n + off)) hneg'
    simpa [atomVal_slice y off M ({a, b, c}) neg hT hneg, image_add_triple] using this
  · intro a b c h3 hc
    have ha := lt_of_Is3AP_left h3 hc
    have hb := lt_of_Is3AP_mid h3 hc
    have h3' : Is3AP (a + off) (b + off) (c + off) := Is3AP_add.mpr h3
    have hc' : c + off < off + M := mem_range_of_add (off := off) hc
    have := hedge _ _ _ h3' hc'
    simpa [slice_eq (y := y) (singleton_subset_range ha),
      slice_eq (y := y) (singleton_subset_range hb),
      slice_eq (y := y) (singleton_subset_range hc),
      image_add_singleton] using this
  · intro a b c h3 hc u v huv hsub kind hk
    obtain ⟨hu, hv⟩ := pair_lt_of_subset h3 hc hsub
    have ha := lt_of_Is3AP_left h3 hc
    have hb := lt_of_Is3AP_mid h3 hc
    have h3' : Is3AP (a + off) (b + off) (c + off) := Is3AP_add.mpr h3
    have hc' : c + off < off + M := mem_range_of_add (off := off) hc
    have huv' : u + off < v + off := Nat.add_lt_add_right huv _
    have hsub' : ({u + off, v + off} : Finset ℕ) ⊆ {a + off, b + off, c + off} := by
      have := Finset.image_subset_image (f := fun n : ℕ => n + off) hsub
      simpa [image_add_pair off u v, image_add_triple off a b c] using this
    have := hpair _ _ _ h3' hc' (u + off) (v + off) huv' hsub' kind hk
    simpa [ap2Val_slice y off M a b c u v kind ha hb hc hu hv] using this

lemma obj_restrict (y : Moment) (N : ℕ) :
    obj (restrict y N) N = ∑ i ∈ Finset.range N, y {i} := by
  unfold obj
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact restrict_eq (y := y) (singleton_subset_range (Finset.mem_range.mp hi))

lemma obj_slice (y : Moment) (off M : ℕ) :
    obj (slice y off M) M = ∑ i ∈ Finset.range M, y {i + off} := by
  unfold obj
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [slice_eq (y := y) (singleton_subset_range (Finset.mem_range.mp hi)), image_add_singleton]

lemma obj_split (y : Moment) (a b : ℕ) :
    obj y (a + b) = obj (restrict y a) a + obj (slice y a b) b := by
  rw [obj, obj_restrict, obj_slice, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _hi
  simp [Nat.add_comm]

/-- Subadditivity of U: restrict and translate a feasible moment on a concatenated interval. -/
theorem U_subadditive : Stmt_U_subadditive := by
  intro a b
  apply csSup_le (U_nonempty (a + b))
  rintro t ⟨y, hy, rfl⟩
  have h1 : feasible a (restrict y a) := feasible_restrict (Nat.le_add_right a b) hy
  have h2 : feasible b (slice y a b) := feasible_slice (off := a) (M := b) hy
  have hsplit := obj_split y a b
  have := add_le_add (le_U h1) (le_U h2)
  linarith


/-! ## Integral points: r₃(N) ≤ U(N), the last conjunct of Lemma 5.12 -/

lemma indicator_of_card_le_three (S T : Finset ℕ) (h : T.card ≤ 3) :
    indicator S T = if T ⊆ S then (1 : ℝ) else 0 := by
  simp [indicator, h]

lemma indicator_singleton (S : Finset ℕ) (i : ℕ) :
    indicator S {i} = if i ∈ S then (1 : ℝ) else 0 := by
  have : ({i} : Finset ℕ).card ≤ 3 := by simp
  simp [indicator_of_card_le_three S {i} this, Finset.singleton_subset_iff]

lemma sum_powerset_neg_one (s : Finset ℕ) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = if s = ∅ then (1 : ℝ) else 0 := by
  classical
  have h := Finset.prod_one_add (s := s) (f := fun _ : ℕ => (-1 : ℝ))
  have hr : (∑ t ∈ s.powerset, ∏ _i ∈ t, (-1 : ℝ)) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card := by
    refine Finset.sum_congr rfl ?_
    intro t _
    simp [Finset.prod_const]
  have hl : (∏ _i ∈ s, ((1 : ℝ) + (-1))) = if s = ∅ then (1 : ℝ) else 0 := by
    simp only [add_neg_cancel, Finset.prod_const]
    by_cases hs : s = ∅
    · subst hs; simp
    · have hpos : s.card ≠ 0 := Finset.card_eq_zero.not.mpr hs
      rw [if_neg hs, zero_pow hpos]
  calc
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = ∏ _i ∈ s, ((1 : ℝ) + (-1)) := by rw [← hr, ← h]
    _ = if s = ∅ then 1 else 0 := hl

lemma atomVal_indicator (S T neg : Finset ℕ) (hT : T.card ≤ 3) (hneg : neg ⊆ T) :
    atomVal (indicator S) T neg =
      if (T \ neg) ⊆ S ∧ Disjoint neg S then (1 : ℝ) else 0 := by
  classical
  unfold atomVal
  have hsubK (K : Finset ℕ) (hK : K ⊆ neg) : (T \ neg) ∪ K ⊆ T :=
    Finset.union_subset Finset.sdiff_subset (hK.trans hneg)
  have hcard (K : Finset ℕ) (hK : K ⊆ neg) : ((T \ neg) ∪ K).card ≤ 3 :=
    (Finset.card_le_card (hsubK K hK)).trans hT
  have hsum :
      (∑ K ∈ neg.powerset, (-1 : ℝ) ^ K.card * indicator S ((T \ neg) ∪ K)) =
      (∑ K ∈ neg.powerset, if (T \ neg) ∪ K ⊆ S then (-1 : ℝ) ^ K.card else 0) := by
    refine Finset.sum_congr rfl ?_
    intro K hK
    have hK' : K ⊆ neg := Finset.mem_powerset.mp hK
    rw [indicator_of_card_le_three S _ (hcard K hK')]
    split_ifs <;> ring
  rw [hsum]
  by_cases hrest : (T \ neg) ⊆ S
  · have hiff (K : Finset ℕ) (hK : K ⊆ neg) :
        ((T \ neg) ∪ K ⊆ S) ↔ K ⊆ S := by
      constructor
      · intro h; exact Finset.subset_union_right.trans h
      · intro hKs; exact Finset.union_subset hrest hKs
    have hfilter :
        (neg.powerset.filter (fun K => (T \ neg) ∪ K ⊆ S)) = (neg ∩ S).powerset := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      constructor
      · intro ⟨hK, hsub⟩
        exact ⟨hK, (hiff K hK).mp hsub⟩
      · intro ⟨hK, hKS⟩
        exact ⟨hK, (hiff K hK).mpr hKS⟩
    have hrew :
        (∑ K ∈ neg.powerset, if (T \ neg) ∪ K ⊆ S then (-1 : ℝ) ^ K.card else 0) =
          ∑ K ∈ (neg ∩ S).powerset, (-1 : ℝ) ^ K.card := by
      calc
        (∑ K ∈ neg.powerset, if (T \ neg) ∪ K ⊆ S then (-1 : ℝ) ^ K.card else 0) =
            ∑ K ∈ neg.powerset.filter (fun K => (T \ neg) ∪ K ⊆ S),
              (-1 : ℝ) ^ K.card := by
          simp [Finset.sum_filter]
        _ = ∑ K ∈ (neg ∩ S).powerset, (-1 : ℝ) ^ K.card := by rw [hfilter]
    rw [hrew, sum_powerset_neg_one]
    by_cases hdis : Disjoint neg S
    · have : neg ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdis
      simp [hrest, hdis, this]
    · have : neg ∩ S ≠ ∅ := by
        intro h; exact hdis (Finset.disjoint_iff_inter_eq_empty.mpr h)
      simp [hrest, hdis, this]
  · have hrew :
        (∑ K ∈ neg.powerset, if (T \ neg) ∪ K ⊆ S then (-1 : ℝ) ^ K.card else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro K hK
      have : ¬ ((T \ neg) ∪ K ⊆ S) := fun h =>
        hrest (Finset.subset_union_left.trans h)
      simp [this]
    simp [hrest, hrew]

lemma card_triple {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset ℕ).card = 3 := by
  have ha : a ∉ ({b, c} : Finset ℕ) := by
    simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]
  have hb : b ∉ ({c} : Finset ℕ) := by simp [ne_of_lt hbc]
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]

lemma card_pair {u v : ℕ} (huv : u < v) :
    ({u, v} : Finset ℕ).card = 2 := by
  have : u ∉ ({v} : Finset ℕ) := by simp [ne_of_lt huv]
  rw [Finset.card_insert_of_notMem this, Finset.card_singleton]

lemma is3AP_isAP {a b c : ℕ} (h : Is3AP a b c) :
    IsAPOfLength ({a, b, c} : Set ℕ) (3 : ℕ∞) := by
  rcases h with ⟨hab, hbc, hsum⟩
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  have hb : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt hab)
  have hc : a + 2 * (b - a) = c := by omega
  have hset : ({a, b, c} : Set ℕ) =
      {a + n • (b - a) | (n : ℕ) (_ : (n : ℕ∞) < (3 : ℕ∞))} := by
    ext x
    constructor
    · intro hx
      have hx' : x = a ∨ x = b ∨ x = c := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
      rcases hx' with rfl | rfl | rfl
      · exact ⟨0, by exact_mod_cast (by norm_num : (0 : ℕ) < 3), by simp⟩
      · refine ⟨1, by exact_mod_cast (by norm_num : (1 : ℕ) < 3), ?_⟩
        simp [smul_eq_mul, hb]
      · refine ⟨2, by exact_mod_cast (by norm_num : (2 : ℕ) < 3), ?_⟩
        simp [smul_eq_mul, hc]
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 3 := by exact_mod_cast hn
      have hn'' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn'' with rfl | rfl | rfl
      · simp
      · simp [smul_eq_mul, hb]
      · simp [smul_eq_mul, hc]
  rw [hset]
  exact fc_isAPOfLength_of_pos hd

lemma indicator_triple_zero_of_free {S : Finset ℕ} {a b c : ℕ}
    (hfree : IsAPOfLengthFree (S : Set ℕ) 3) (h : Is3AP a b c) :
    indicator S {a, b, c} = 0 := by
  have hcard : ({a, b, c} : Finset ℕ).card ≤ 3 := le_of_eq (card_triple h.1 h.2.1)
  rw [indicator_of_card_le_three S _ hcard]
  split_ifs with hsub
  · have ht : ({a, b, c} : Set ℕ) ⊆ (S : Set ℕ) := by
      intro x hx
      have hx' : x ∈ ({a, b, c} : Finset ℕ) := by simpa using hx
      exact hsub hx'
    have hle : ((3 : ℕ) : ℕ∞) ≤ 1 := hfree _ ht (is3AP_isAP h)
    have : 3 ≤ 1 := by exact_mod_cast hle
    omega
  · rfl

lemma sum_indicators_le_two_of_free {S : Finset ℕ} {a b c : ℕ}
    (hfree : IsAPOfLengthFree (S : Set ℕ) 3) (h : Is3AP a b c) :
    indicator S {a} + indicator S {b} + indicator S {c} ≤ 2 := by
  have h0 := indicator_triple_zero_of_free hfree h
  have hcard : ({a, b, c} : Finset ℕ).card ≤ 3 := le_of_eq (card_triple h.1 h.2.1)
  have hnot : ¬ ({a, b, c} : Finset ℕ) ⊆ S := by
    intro hsub
    have : indicator S {a, b, c} = 1 := by
      rw [indicator_of_card_le_three S _ hcard, if_pos hsub]
    simp [h0] at this
  have hnot' : ¬ (a ∈ S ∧ b ∈ S ∧ c ∈ S) := by
    intro ⟨ha, hb, hc⟩
    apply hnot
    intro x hx
    rcases mem_of_triple hx with rfl | rfl | rfl <;> assumption
  simp only [indicator_singleton]
  by_cases ha : a ∈ S
    <;> by_cases hb : b ∈ S
      <;> by_cases hc : c ∈ S
        <;> simp [ha, hb, hc] at hnot' ⊢
          <;> try linarith

lemma empty_apFree : OAI.APFree ((∅ : Finset ℕ) : Set ℕ) 3 := by
  rintro ⟨a, d, _hd, hall⟩
  have : a + 0 * d ∈ ((∅ : Finset ℕ) : Set ℕ) := hall 0 (by norm_num)
  simpa using this

lemma exists_maxCard_witness (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      IsAPOfLengthFree (S : Set ℕ) (3 : ℕ∞) ∧ S.card = maxCard 3 N := by
  classical
  have hk : (2 : ℕ) ≤ 3 := by omega
  let s : Finset (Finset ℕ) :=
    (Finset.Icc 1 N).powerset.filter (fun T : Finset ℕ => OAI.APFree (T : Set ℕ) 3)
  have hempty : (∅ : Finset ℕ) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, empty_apFree⟩
  have hne : s.Nonempty := ⟨∅, hempty⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image s Finset.card hne
  have hsup : s.sup Finset.card = S.card :=
    le_antisymm (Finset.sup_le (fun T hT => hmax T hT)) (Finset.le_sup hS)
  have hS' := Finset.mem_filter.mp hS
  refine ⟨S, Finset.mem_powerset.mp hS'.1, isAPOfLengthFree_of_apFree hk hS'.2, ?_⟩
  rw [maxCard_eq_extremalNumber hk]
  exact (show s.sup Finset.card = OAI.extremalNumber 3 N by rfl) ▸ hsup.symm

lemma shift_subset {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    S.image (fun x : ℕ => x - 1) ⊆ Finset.range N := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hxI := Finset.mem_Icc.mp (hS hx)
  have : x - 1 < N := by omega
  exact Finset.mem_range.mpr this

lemma shift_card {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (fun x : ℕ => x - 1)).card = S.card := by
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  have hx' : x ∈ S := by simpa using hx
  have hy' : y ∈ S := by simpa using hy
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hS hx')).1
  have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (hS hy')).1
  calc
    x = x - 1 + 1 := (Nat.sub_add_cancel hx1).symm
    _ = y - 1 + 1 := by
        have : x - 1 = y - 1 := hxy
        rw [this]
    _ = y := Nat.sub_add_cancel hy1

lemma apFree_shift {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : OAI.APFree (S : Set ℕ) 3) :
    OAI.APFree ((S.image (fun x : ℕ => x - 1) : Finset ℕ) : Set ℕ) 3 := by
  rintro ⟨a, d, hd, hall⟩
  apply hfree
  refine ⟨a + 1, d, hd, ?_⟩
  intro i hi
  have him : a + i * d ∈ (S.image (fun x : ℕ => x - 1) : Set ℕ) := hall i hi
  have : ∃ x ∈ S, x - 1 = a + i * d := by
    simpa [Set.mem_image, Finset.mem_coe] using him
  obtain ⟨x, hx, hxe⟩ := this
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hS hx)).1
  have hxeq : x = a + i * d + 1 := by
    calc
      x = x - 1 + 1 := (Nat.sub_add_cancel hx1).symm
      _ = a + i * d + 1 := by
        have : x - 1 = a + i * d := hxe
        rw [this]
  simpa [hxeq, add_assoc, add_left_comm, add_comm] using hx

lemma obj_indicator_subset {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    obj (indicator S) N = S.card := by
  unfold obj
  have hsum : ∑ i ∈ Finset.range N, indicator S {i} =
      ∑ i ∈ Finset.range N, if i ∈ S then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    exact indicator_singleton S i
  rw [hsum, ← Finset.sum_filter]
  have hfilter : (Finset.range N).filter (fun i => i ∈ S) = S := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).2
    · intro hx
      exact Finset.mem_filter.mpr ⟨hS hx, hx⟩
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]

end GrokU

#print axioms GrokU.U_one
#print axioms GrokU.U_three
#print axioms GrokU.U_subadditive
