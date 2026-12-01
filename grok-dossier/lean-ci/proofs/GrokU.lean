/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), round 6, 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

P1 Lemma 5.12: the pure linear second-round Sherali-Adams value U(N).
This file defines the LP and proves U(1) ≤ 1 and U(3) ≤ 2. The remaining
conjuncts of the lemma (subadditivity, and r_3(N) ≤ U(N)) are recorded as
propositions, not as unproved theorems. No `sorry`.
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

end GrokU

#print axioms GrokU.U_one
#print axioms GrokU.U_three
