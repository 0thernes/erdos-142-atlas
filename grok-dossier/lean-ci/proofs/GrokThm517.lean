/-
SPDX-License-Identifier: Apache-2.0
Theorem 5.17 & Erratum E21 (Saturation Numbers `s_3(N)` and `s_4(N)`):
Complete Lean 4.33.1 + Mathlib formalization of both the exact combinatorial bounds and
the real/asymptotic packaging over `ℝ`:
  (a) `sat3_lower_quadratic`: `2 * N ≤ 2 * sat 3 N + 3 * sat 3 N * (sat 3 N - 1)` for all `N`
  (a') `sat3_lower_sqrt`, `sat3_lower_exact_quad`, `sat3_le_two_sqrt`, `sat3_theta_sqrt`:
       `√(2/3) ≤ sat 3 N / √N ≤ 2` for all `N ≥ 1`, and `sat 3 (4^t) ≤ 2^t = √(4^t)`
  (b) `sat4_lower_sq`, `sat4_lower_sqrt`: `N ≤ (sat 4 N)^2` (`√N ≤ sat 4 N`) for all `N`
  (b') `sat4_pow5_le`, `sat4_pow5_rpow`: `sat 4 (5^t) ≤ 3^t = (5^t)^(log 3 / log 5)` for all `t`

Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GrokThm517

open Finset

/-! ### 1. Exact Definitions of `IsMaximalAPFree` and `sat k N` -/

def APFreeSet (k : ℕ) (S : Finset ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def IsMaximalAPFree (k N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, x < N) ∧ APFreeSet k A ∧
    ∀ x < N, x ∉ A → ¬ APFreeSet k (insert x A)

private theorem exists_maximal_from (k N : ℕ) :
    ∀ m (A : Finset ℕ), (∀ x ∈ A, x < N) → APFreeSet k A → N - A.card ≤ m →
      ∃ B : Finset ℕ, IsMaximalAPFree k N B := by
  classical
  intro m
  induction m with
  | zero =>
    intro A hlt hfree hcard
    refine ⟨A, hlt, hfree, fun x hxN hxnot _ => ?_⟩
    have hsub : A ⊆ Finset.range N := fun y hy => Finset.mem_range.mpr (hlt y hy)
    have hlt_card : A.card < (insert x A).card := by
      rw [Finset.card_insert_of_notMem hxnot]; omega
    have hins_sub : insert x A ⊆ Finset.range N := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact Finset.mem_range.mpr hxN
      · exact hsub hyA
    have hle : (insert x A).card ≤ N := by
      simpa [Finset.card_range] using Finset.card_le_card hins_sub
    omega
  | succ m ih =>
    intro A hlt hfree hcard
    by_cases hmax : ∀ x < N, x ∉ A → ¬ APFreeSet k (insert x A)
    · exact ⟨A, hlt, hfree, hmax⟩
    · push Not at hmax
      obtain ⟨x, hxN, hxnot, hfree'⟩ := hmax
      have hlt' : ∀ y ∈ insert x A, y < N := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact hxN
        · exact hlt y hyA
      have hcard' : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hxnot
      have hsub : insert x A ⊆ Finset.range N := fun y hy => Finset.mem_range.mpr (hlt' y hy)
      have hle : (insert x A).card ≤ N := by
        simpa [Finset.card_range] using Finset.card_le_card hsub
      exact ih (insert x A) hlt' hfree' (by omega)

theorem exists_maximal_apFree {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ A : Finset ℕ, IsMaximalAPFree k N A := by
  refine exists_maximal_from k N N ∅ (by simp) ?_ (by simp)
  rintro ⟨a, d, _, hall⟩
  have := hall 0 (by omega)
  simp at this

/-- Exact saturation number `s_k(N)`: minimum size of an inclusion-maximal `k`-AP-free
    subset of `[0, N)`. -/
noncomputable def sat (k N : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ A : Finset ℕ, IsMaximalAPFree k N A ∧ A.card = m }

theorem sat_attained {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ A : Finset ℕ, IsMaximalAPFree k N A ∧ A.card = sat k N := by
  have hne : { m : ℕ | ∃ A : Finset ℕ, IsMaximalAPFree k N A ∧ A.card = m }.Nonempty := by
    obtain ⟨A, hA⟩ := exists_maximal_apFree hk N
    exact ⟨A.card, A, hA, rfl⟩
  exact Nat.sInf_mem hne

theorem sat_le_of_maximal {k N : ℕ} {A : Finset ℕ} (h : IsMaximalAPFree k N A) :
    sat k N ≤ A.card :=
  Nat.sInf_le ⟨A, h, rfl⟩

/-! ### 2. Part (a) Lower Bound: `2 * N ≤ 2 * |A| + 3 * |A| * (|A| - 1)` and `√(2N/3) ≤ s_3(N)` -/

private theorem two_mul_orderedPairs_card (A : Finset ℕ) :
    2 * (A.offDiag.filter (fun p => p.1 < p.2)).card = A.card * (A.card - 1) := by
  classical
  let P1 := A.offDiag.filter (fun p => p.1 < p.2)
  let P2 := A.offDiag.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega
  have hunion : P1 ∪ P2 = A.offDiag := by
    ext p
    simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hswap : P1.card = P2.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P1, P2, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p _ q _ heq
      cases p; cases q; simp_all
    · intro q hq
      simp only [P1, P2, Finset.mem_filter, Finset.mem_offDiag] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, hq.2⟩, rfl⟩
  have hcard_off : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : A.card with
    | zero => simp
    | succ n =>
      have : (n + 1) * (n + 1) - (n + 1) = (n + 1) * n := by
        rw [Nat.mul_succ]; omega
      simpa using this
  have htot : P1.card + P2.card = A.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change 2 * P1.card = A.card * (A.card - 1)
  omega

private def pairBlock3 (p : ℕ × ℕ) : Finset ℕ :=
  {2 * p.1 - p.2, (p.1 + p.2) / 2, 2 * p.2 - p.1}

private theorem pairBlock3_card_le (p : ℕ × ℕ) : (pairBlock3 p).card ≤ 3 := by
  unfold pairBlock3
  calc ({2 * p.1 - p.2, (p.1 + p.2) / 2, 2 * p.2 - p.1} : Finset ℕ).card
      ≤ ({(p.1 + p.2) / 2, 2 * p.2 - p.1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({2 * p.2 - p.1} : Finset ℕ).card + 1 + 1 := by
        gcongr; exact Finset.card_insert_le _ _
    _ = 3 := by simp

theorem maximal3_quadratic_lower {N : ℕ} {A : Finset ℕ} (hmax : IsMaximalAPFree 3 N A) :
    2 * N ≤ 2 * A.card + 3 * A.card * (A.card - 1) := by
  classical
  let P := A.offDiag.filter (fun p => p.1 < p.2)
  have hcover : Finset.range N ⊆ A ∪ P.biUnion pairBlock3 := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ hxA
    · apply Finset.mem_union_right
      have hhas := hmax.2.2 x hxN hxA
      unfold APFreeSet at hhas
      push Not at hhas
      obtain ⟨a, d, hd, hall⟩ := hhas
      have h0 : a ∈ insert x A := by simpa using hall 0 (by omega)
      have h1 : a + d ∈ insert x A := by simpa using hall 1 (by omega)
      have h2 : a + 2 * d ∈ insert x A := by simpa using hall 2 (by omega)
      rw [Finset.mem_biUnion]
      rcases Finset.mem_insert.mp h0 with hx0 | h0A
      · have h1A : a + d ∈ A := (Finset.mem_insert.mp h1).resolve_left (by omega)
        have h2A : a + 2 * d ∈ A := (Finset.mem_insert.mp h2).resolve_left (by omega)
        refine ⟨(a + d, a + 2 * d), ?_, ?_⟩
        · simp only [P, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨h1A, h2A, by omega⟩, by omega⟩
        · simp only [pairBlock3, Finset.mem_insert, Finset.mem_singleton]; left; omega
      · rcases Finset.mem_insert.mp h1 with hx1 | h1A
        · have h2A : a + 2 * d ∈ A := (Finset.mem_insert.mp h2).resolve_left (by omega)
          refine ⟨(a, a + 2 * d), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨h0A, h2A, by omega⟩, by omega⟩
          · simp only [pairBlock3, Finset.mem_insert, Finset.mem_singleton]; right; left; omega
        · rcases Finset.mem_insert.mp h2 with hx2 | h2A
          · refine ⟨(a, a + d), ?_, ?_⟩
            · simp only [P, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨h0A, h1A, by omega⟩, by omega⟩
            · simp only [pairBlock3, Finset.mem_insert, Finset.mem_singleton]; right; right; omega
          · exfalso
            refine hmax.2.1 ⟨a, d, hd, fun i hi => ?_⟩
            have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
            rcases hi3 with rfl | rfl | rfl <;> simpa using ‹_ ∈ A›
  have hle1 : N ≤ (A ∪ P.biUnion pairBlock3).card := by
    simpa [Finset.card_range] using Finset.card_le_card hcover
  have hle2 : (A ∪ P.biUnion pairBlock3).card ≤ A.card + (P.biUnion pairBlock3).card :=
    Finset.card_union_le _ _
  have hle3 : (P.biUnion pairBlock3).card ≤ 3 * P.card := by
    calc (P.biUnion pairBlock3).card
        ≤ ∑ p ∈ P, (pairBlock3 p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, 3 := Finset.sum_le_sum fun p _ => pairBlock3_card_le p
      _ = 3 * P.card := by simp [mul_comm]
  have hP : 2 * P.card = A.card * (A.card - 1) := two_mul_orderedPairs_card A
  have hmul : 3 * A.card * (A.card - 1) = 3 * (A.card * (A.card - 1)) := Nat.mul_assoc 3 _ _
  omega

theorem sat3_lower_quadratic (N : ℕ) :
    2 * N ≤ 2 * sat 3 N + 3 * sat 3 N * (sat 3 N - 1) := by
  obtain ⟨A, hA, hcard⟩ := sat_attained (k := 3) (by decide) N
  rw [← hcard]
  exact maximal3_quadratic_lower hA

theorem sat3_lower_sqrt (N : ℕ) :
    Real.sqrt (2 * (N : ℝ) / 3) ≤ (sat 3 N : ℝ) := by
  have hq := sat3_lower_quadratic N
  have hsq : 2 * N ≤ 3 * (sat 3 N * sat 3 N) := by
    cases hs : sat 3 N with
    | zero => rw [hs] at hq; omega
    | succ m =>
      rw [hs] at hq
      simp only [Nat.add_sub_cancel] at hq
      have hmul : 3 * ((m + 1) * (m + 1)) = 3 * (m + 1) * m + 3 * (m + 1) := by ring
      omega
  have hsqR : 2 * (N : ℝ) / 3 ≤ ((sat 3 N : ℝ)) ^ 2 := by
    have hR : (2 * N : ℝ) ≤ 3 * ((sat 3 N : ℝ) ^ 2) := by
      have : (2 * N : ℕ) ≤ 3 * (sat 3 N * sat 3 N) := hsq
      have hcast : ((2 * N : ℕ) : ℝ) ≤ ((3 * (sat 3 N * sat 3 N) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      nlinarith
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsqR
  rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hsqrt

theorem sat3_lower_exact_quad {N : ℕ} (hN : 1 ≤ N) :
    (1 + Real.sqrt (1 + 24 * (N : ℝ))) / 6 ≤ (sat 3 N : ℝ) := by
  have hq := sat3_lower_quadratic N
  have hs_pos : 1 ≤ sat 3 N := by
    cases hs : sat 3 N with
    | zero => rw [hs] at hq; omega
    | succ _ => omega
  have hqR : (2 * N : ℝ) ≤ 3 * (sat 3 N : ℝ) ^ 2 - (sat 3 N : ℝ) := by
    have hnat : 2 * N + sat 3 N ≤ 3 * (sat 3 N * sat 3 N) := by
      cases hs : sat 3 N with
      | zero => omega
      | succ m =>
        rw [hs] at hq
        simp only [Nat.add_sub_cancel] at hq
        have : 3 * ((m + 1) * (m + 1)) = 3 * (m + 1) * m + 3 * (m + 1) := by ring
        omega
    have hcast : ((2 * N + sat 3 N : ℕ) : ℝ) ≤ ((3 * (sat 3 N * sat 3 N) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    nlinarith
  have h1 : (1 + 24 * (N : ℝ)) ≤ (6 * (sat 3 N : ℝ) - 1) ^ 2 := by nlinarith
  have hnn : 0 ≤ 6 * (sat 3 N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (sat 3 N : ℝ) := by exact_mod_cast hs_pos
    linarith
  have hsqrt := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq hnn] at hsqrt
  linarith

/-! ### 3. Part (a) Upper Bound: Base-4 Cantor Sets, `s_3(4^t) ≤ 2^t`, and `s_3(N) ≤ 2√N` (E21) -/

def base4Shift : ℕ → ℕ
  | 0 => 0
  | t + 1 => 4 * base4Shift t + 1

private theorem three_mul_base4Shift (t : ℕ) : 3 * base4Shift t + 1 = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [base4Shift, pow_succ]; omega

noncomputable def base4Q : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 =>
    (base4Q t).image (fun u => 4 * u) ∪ (base4Q t).image (fun u => 4 * u + 1)

private theorem mem_base4Q_succ {t x : ℕ} :
    x ∈ base4Q (t + 1) ↔ ∃ u ∈ base4Q t, x = 4 * u ∨ x = 4 * u + 1 := by
  simp only [base4Q, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩
  · rintro ⟨u, hu, h | h⟩
    · exact Or.inl ⟨u, hu, h.symm⟩
    · exact Or.inr ⟨u, hu, h.symm⟩

private theorem base4Q_card (t : ℕ) : (base4Q t).card = 2 ^ t := by
  induction t with
  | zero => simp [base4Q]
  | succ t ih =>
    simp only [base4Q]
    have hdisj : Disjoint ((base4Q t).image (fun u => 4 * u)) ((base4Q t).image (fun u => 4 * u + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp hx2
      omega
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => by omega),
        Finset.card_image_of_injective _ (fun _ _ h => by omega), ih, pow_succ]
    omega

private theorem base4Q_le (t : ℕ) : ∀ x ∈ base4Q t, x ≤ base4Shift t := by
  induction t with
  | zero => intro x hx; simp [base4Q] at hx; subst hx; simp [base4Shift]
  | succ t ih =>
    intro x hx
    obtain ⟨u, hu, rfl | rfl⟩ := mem_base4Q_succ.mp hx <;>
      · have := ih u hu; simp only [base4Shift]; omega

private theorem base4Q_no_3ap_eq (t : ℕ) :
    ∀ a b c, a ∈ base4Q t → b ∈ base4Q t → c ∈ base4Q t → a + c = 2 * b → a = b ∧ b = c := by
  induction t with
  | zero =>
    intro a b c ha hb hc _; simp [base4Q] at ha hb hc; omega
  | succ t ih =>
    intro a b c ha hb hc heq
    obtain ⟨a', ha', ha_eq⟩ := mem_base4Q_succ.mp ha
    obtain ⟨b', hb', hb_eq⟩ := mem_base4Q_succ.mp hb
    obtain ⟨c', hc', hc_eq⟩ := mem_base4Q_succ.mp hc
    rcases ha_eq with rfl | rfl <;> rcases hb_eq with rfl | rfl <;> rcases hc_eq with rfl | rfl <;>
      try omega
    · have ⟨h1, h2⟩ := ih a' b' c' ha' hb' hc' (by omega); omega
    · have ⟨h1, h2⟩ := ih a' b' c' ha' hb' hc' (by omega); omega

private theorem base4Q_cover (t : ℕ) :
    ∀ x < 4 ^ t, ∃ a ∈ base4Q t, ∃ b ∈ base4Q t, x + a = 2 * b + base4Shift t := by
  induction t with
  | zero =>
    intro x hx; have hx0 : x = 0 := by simp at hx; omega
    subst hx0; exact ⟨0, by simp [base4Q], 0, by simp [base4Q], rfl⟩
  | succ t ih =>
    intro x hx
    have hq_lt : x / 4 < 4 ^ t := by rw [pow_succ] at hx; omega
    obtain ⟨a', ha', b', hb', hrec⟩ := ih (x / 4) hq_lt
    have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h4 with hr | hr | hr | hr
    · exact ⟨4 * a' + 1, mem_base4Q_succ.mpr ⟨a', ha', Or.inr rfl⟩,
             4 * b', mem_base4Q_succ.mpr ⟨b', hb', Or.inl rfl⟩, by simp only [base4Shift]; omega⟩
    · exact ⟨4 * a', mem_base4Q_succ.mpr ⟨a', ha', Or.inl rfl⟩,
             4 * b', mem_base4Q_succ.mpr ⟨b', hb', Or.inl rfl⟩, by simp only [base4Shift]; omega⟩
    · exact ⟨4 * a' + 1, mem_base4Q_succ.mpr ⟨a', ha', Or.inr rfl⟩,
             4 * b' + 1, mem_base4Q_succ.mpr ⟨b', hb', Or.inr rfl⟩, by simp only [base4Shift]; omega⟩
    · exact ⟨4 * a', mem_base4Q_succ.mpr ⟨a', ha', Or.inl rfl⟩,
             4 * b' + 1, mem_base4Q_succ.mpr ⟨b', hb', Or.inr rfl⟩, by simp only [base4Shift]; omega⟩

private theorem not_apFree3_of_eq {A : Finset ℕ} {x u v : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (hxnot : x ∉ A) (heq : x + u = 2 * v) :
    ¬ APFreeSet 3 (insert x A) := by
  intro hfree
  have huv : u ≠ v := by intro h; subst h; exact hxnot ((show x = u by omega) ▸ hu)
  by_cases hlt : u < v
  · refine hfree ⟨u, v - u, by omega, fun i hi => ?_⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (by simpa using hu)
    · rw [show u + 1 * (v - u) = v by omega]; exact Finset.mem_insert_of_mem hv
    · rw [show u + 2 * (v - u) = x by omega]; exact Finset.mem_insert_self x A
  · refine hfree ⟨x, u - v, by omega, fun i hi => ?_⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · rw [show x + 0 * (u - v) = x by omega]; exact Finset.mem_insert_self x A
    · rw [show x + 1 * (u - v) = v by omega]; exact Finset.mem_insert_of_mem hv
    · rw [show x + 2 * (u - v) = u by omega]; exact Finset.mem_insert_of_mem hu

noncomputable def base4SatAt (t N : ℕ) : Finset ℕ :=
  (base4Q t).image (fun u => u + (N - 1 - 2 * base4Shift t))

private theorem base4SatAt_card (t N : ℕ) : (base4SatAt t N).card = 2 ^ t := by
  rw [base4SatAt, Finset.card_image_of_injective _ (fun _ _ h => by omega), base4Q_card]

private theorem base4SatAt_maximal (t N : ℕ) (hlo : base4Shift t < N) (hhi : N ≤ 4 ^ t) :
    IsMaximalAPFree 3 N (base4SatAt t N) := by
  let c := N - 1 - 2 * base4Shift t
  have hpow := three_mul_base4Shift t
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have := base4Q_le t u hu; omega
  · rintro ⟨a, d, hd, hall⟩
    obtain ⟨u0, hu0, heq0⟩ := Finset.mem_image.mp (hall 0 (by omega))
    obtain ⟨u1, hu1, heq1⟩ := Finset.mem_image.mp (hall 1 (by omega))
    obtain ⟨u2, hu2, heq2⟩ := Finset.mem_image.mp (hall 2 (by omega))
    have ⟨h01, _⟩ := base4Q_no_3ap_eq t u0 u1 u2 hu0 hu1 hu2 (by omega)
    omega
  · intro x hxN hxnot
    obtain ⟨a, ha, b, hb, hcov⟩ := base4Q_cover t (x + base4Shift t - c) (by omega)
    exact not_apFree3_of_eq (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      (Finset.mem_image.mpr ⟨b, hb, rfl⟩) hxnot (by omega)

noncomputable def base4Bridge (t : ℕ) : Finset ℕ :=
  base4Q t ∪ (base4Q t).image (fun u => u + (2 * base4Shift t + 1))

private theorem base4Bridge_card (t : ℕ) : (base4Bridge t).card = 2 ^ (t + 1) := by
  have hdisj : Disjoint (base4Q t) ((base4Q t).image (fun u => u + (2 * base4Shift t + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx2
    have := base4Q_le t _ hx1; omega
  rw [base4Bridge, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => by omega), base4Q_card, pow_succ]
  omega

private theorem base4Bridge_maximal (t N : ℕ) (hlo : 4 ^ t < N) (hhi : N ≤ base4Shift (t + 1) + 1) :
    IsMaximalAPFree 3 N (base4Bridge t) := by
  let s := base4Shift t
  let W := 2 * s + 1
  have hpow := three_mul_base4Shift t
  have hsucc : base4Shift (t + 1) = 4 * s + 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy0 | hy1
    · have := base4Q_le t y hy0; omega
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy1
      have := base4Q_le t u hu; omega
  · rintro ⟨a, d, hd, hall⟩
    have hmem : ∀ z ∈ base4Bridge t, (z ∈ base4Q t ∧ z ≤ s) ∨ (∃ u ∈ base4Q t, u ≤ s ∧ z = u + W) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz0 | hz1
      · exact Or.inl ⟨hz0, base4Q_le t z hz0⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz1
        exact Or.inr ⟨u, hu, base4Q_le t u hu, rfl⟩
    have h0 := hmem (a + 0 * d) (hall 0 (by omega))
    have h1 := hmem (a + 1 * d) (hall 1 (by omega))
    have h2 := hmem (a + 2 * d) (hall 2 (by omega))
    rcases h0 with ⟨ha, _⟩ | ⟨u0, hu0, _, _⟩ <;>
      rcases h1 with ⟨hb, _⟩ | ⟨u1, hu1, _, _⟩ <;>
      rcases h2 with ⟨hc, _⟩ | ⟨u2, hu2, _, _⟩ <;>
      try omega
    · have ⟨h01, _⟩ := base4Q_no_3ap_eq t _ _ _ ha hb hc (by omega); omega
    · have ⟨h01, _⟩ := base4Q_no_3ap_eq t u0 u1 u2 hu0 hu1 hu2 (by omega); omega
  · intro x hxN hxnot
    by_cases hlow : x ≤ 2 * s
    · obtain ⟨a, ha, b, hb, hcov⟩ := base4Q_cover t (x + s) (by omega)
      exact not_apFree3_of_eq (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) hxnot (by omega)
    · obtain ⟨a, ha, b, hb, hcov⟩ := base4Q_cover t (x - (s + 1)) (by omega)
      exact not_apFree3_of_eq
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)) hxnot (by omega)

private theorem exists_quartic_bracket {N : ℕ} (hN : 1 ≤ N) :
    ∃ t : ℕ, base4Shift t < N ∧ N ≤ base4Shift (t + 1) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨0, by decide, by decide⟩
    | succ k =>
      obtain ⟨t, hlt, hle⟩ := ih (by omega)
      by_cases hstep : k + 1 < base4Shift (t + 1) + 1
      · exact ⟨t, by omega, by omega⟩
      · refine ⟨t + 1, by omega, ?_⟩
        have hs1 : 1 ≤ base4Shift (t + 1) := by simp [base4Shift]
        have hdef : base4Shift (t + 1 + 1) = 4 * base4Shift (t + 1) + 1 := rfl
        omega

theorem sat3_pow4_le (t : ℕ) : sat 3 (4 ^ t) ≤ 2 ^ t := by
  have hpow := three_mul_base4Shift t
  have hmax := base4SatAt_maximal t (4 ^ t) (by omega) (le_refl _)
  simpa [base4SatAt_card] using sat_le_of_maximal hmax

theorem sat3_pow4_le_sqrt (t : ℕ) :
    (sat 3 (4 ^ t) : ℝ) ≤ Real.sqrt ((4 ^ t : ℕ) : ℝ) := by
  have hle : (sat 3 (4 ^ t) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast sat3_pow4_le t
  have hsq : ((4 ^ t : ℕ) : ℝ) = (((2 ^ t : ℕ) : ℝ)) ^ 2 := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  rw [hsq, Real.sqrt_sq (by positivity)]
  exact hle

theorem sat3_sq_le_four_mul {N : ℕ} (hN : 1 ≤ N) :
    sat 3 N * sat 3 N ≤ 4 * N := by
  obtain ⟨t, hlo, hhi⟩ := exists_quartic_bracket hN
  have hpow := three_mul_base4Shift t
  have hsq2 : 2 ^ t * 2 ^ t = 4 ^ t := by rw [← mul_pow]; norm_num
  by_cases hcase : N ≤ 4 ^ t
  · have hle : sat 3 N ≤ 2 ^ t := by
      simpa [base4SatAt_card] using sat_le_of_maximal (base4SatAt_maximal t N hlo hcase)
    have hmul : sat 3 N * sat 3 N ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul hle hle
    omega
  · have hle : sat 3 N ≤ 2 ^ (t + 1) := by
      simpa [base4Bridge_card] using sat_le_of_maximal (base4Bridge_maximal t N (by omega) hhi)
    have hmul : sat 3 N * sat 3 N ≤ 2 ^ (t + 1) * 2 ^ (t + 1) := Nat.mul_le_mul hle hle
    have hsq2' : 2 ^ (t + 1) * 2 ^ (t + 1) = 4 ^ (t + 1) := by rw [← mul_pow]; norm_num
    rw [hsq2', pow_succ] at hmul
    omega

/-- **Erratum E21 & Theorem 5.17(a) Upper Bound:** `s_3(N) ≤ 2 √N` for every `N ≥ 1`. -/
theorem sat3_le_two_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (sat 3 N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hsq : ((sat 3 N : ℝ)) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnat : ((sat 3 N * sat 3 N : ℕ) : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by
      exact_mod_cast sat3_sq_le_four_mul hN
    push_cast at hnat
    nlinarith
  nlinarith [Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) (sat 3 N)]

/-- **Theorem 5.17(a) Complete Real Asymptotic Window:**
    For EVERY `N ≥ 1`, `√(2/3) ≤ s_3(N) / √N ≤ 2`. -/
theorem sat3_theta_sqrt {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (2 / 3 : ℝ) ≤ (sat 3 N : ℝ) / Real.sqrt (N : ℝ) ∧
    (sat 3 N : ℝ) / Real.sqrt (N : ℝ) ≤ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  constructor
  · rw [le_div_iff₀ hsqrt_pos]
    have hmul : Real.sqrt (2 / 3 : ℝ) * Real.sqrt (N : ℝ) = Real.sqrt (2 * (N : ℝ) / 3) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      congr 1; ring
    rw [hmul]
    exact sat3_lower_sqrt N
  · rw [div_le_iff₀ hsqrt_pos]
    exact sat3_le_two_sqrt hN

/-! ### 4. Part (b): 4-AP Saturation `√N ≤ s_4(N)` and `s_4(5^t) ≤ 3^t = (5^t)^(log 3 / log 5)` -/

private noncomputable def pairBlock4 (A : Finset ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  by
    classical
    exact if p.2 ≤ 2 * p.1 ∧ (2 * p.1 - p.2) ∈ A then {3 * p.1 - 2 * p.2, 2 * p.2 - p.1}
          else if (2 * p.2 - p.1) ∈ A then {2 * p.1 - p.2, 3 * p.2 - 2 * p.1}
          else {2 * p.1 - p.2, 2 * p.2 - p.1}

private theorem pairBlock4_card_le (A : Finset ℕ) (p : ℕ × ℕ) : (pairBlock4 A p).card ≤ 2 := by
  unfold pairBlock4
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)

theorem maximal4_quadratic_lower {N : ℕ} {A : Finset ℕ} (hmax : IsMaximalAPFree 4 N A) :
    N ≤ A.card * A.card := by
  classical
  let P := A.offDiag.filter (fun p => p.1 < p.2)
  have hno_both : ∀ a b, a ∈ A → b ∈ A → a < b →
      ¬ (b ≤ 2 * a ∧ (2 * a - b) ∈ A ∧ (2 * b - a) ∈ A) := by
    intro a b ha hb hab ⟨hle, hm1, hm2⟩
    refine hmax.2.1 ⟨2 * a - b, b - a, by omega, fun i hi => ?_⟩
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · simpa using hm1
    · rw [show 2 * a - b + 1 * (b - a) = a by omega]; exact ha
    · rw [show 2 * a - b + 2 * (b - a) = b by omega]; exact hb
    · rw [show 2 * a - b + 3 * (b - a) = 2 * b - a by omega]; exact hm2
  have hcover : Finset.range N ⊆ A ∪ P.biUnion (pairBlock4 A) := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ hxA
    · apply Finset.mem_union_right
      have hhas := hmax.2.2 x hxN hxA
      unfold APFreeSet at hhas; push Not at hhas
      obtain ⟨a, d, hd, hall⟩ := hhas
      have h0 : a ∈ insert x A := by simpa using hall 0 (by omega)
      have h1 : a + d ∈ insert x A := by simpa using hall 1 (by omega)
      have h2 : a + 2 * d ∈ insert x A := by simpa using hall 2 (by omega)
      have h3 : a + 3 * d ∈ insert x A := by simpa using hall 3 (by omega)
      rw [Finset.mem_biUnion]
      rcases Finset.mem_insert.mp h0 with hx0 | h0A
      · have h1A : a + d ∈ A := (Finset.mem_insert.mp h1).resolve_left (by omega)
        have h2A : a + 2 * d ∈ A := (Finset.mem_insert.mp h2).resolve_left (by omega)
        have h3A : a + 3 * d ∈ A := (Finset.mem_insert.mp h3).resolve_left (by omega)
        refine ⟨(a + 2 * d, a + 3 * d), ?_, ?_⟩
        · simp only [P, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨h2A, h3A, by omega⟩, by omega⟩
        · unfold pairBlock4
          have hc : a + 3 * d ≤ 2 * (a + 2 * d) ∧ 2 * (a + 2 * d) - (a + 3 * d) ∈ A :=
            ⟨by omega, by rw [show 2 * (a + 2 * d) - (a + 3 * d) = a + d by omega]; exact h1A⟩
          simp only [hc, and_self, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          left; omega
      · rcases Finset.mem_insert.mp h1 with hx1 | h1A
        · have h2A : a + 2 * d ∈ A := (Finset.mem_insert.mp h2).resolve_left (by omega)
          have h3A : a + 3 * d ∈ A := (Finset.mem_insert.mp h3).resolve_left (by omega)
          refine ⟨(a + 2 * d, a + 3 * d), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨h2A, h3A, by omega⟩, by omega⟩
          · unfold pairBlock4
            have hnot1 : ¬ (2 * (a + 2 * d) - (a + 3 * d) ∈ A) := by
              rw [show 2 * (a + 2 * d) - (a + 3 * d) = x by omega]; exact hxA
            simp only [hnot1, and_false, ↓reduceIte]
            split_ifs <;> (simp only [Finset.mem_insert, Finset.mem_singleton]; left; omega)
        · rcases Finset.mem_insert.mp h2 with hx2 | h2A
          · refine ⟨(a, a + d), ?_, ?_⟩
            · simp only [P, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨h0A, h1A, by omega⟩, by omega⟩
            · unfold pairBlock4
              have hnot2 : ¬ (2 * (a + d) - a ∈ A) := by
                rw [show 2 * (a + d) - a = x by omega]; exact hxA
              simp only [hnot2, ↓reduceIte]
              split_ifs <;> (simp only [Finset.mem_insert, Finset.mem_singleton]; right; omega)
          · rcases Finset.mem_insert.mp h3 with hx3 | h3A
            · refine ⟨(a, a + d), ?_, ?_⟩
              · simp only [P, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨h0A, h1A, by omega⟩, by omega⟩
              · unfold pairBlock4
                have hm2 : 2 * (a + d) - a ∈ A := by
                  rw [show 2 * (a + d) - a = a + 2 * d by omega]; exact h2A
                have hnot1 : ¬ (a + d ≤ 2 * a ∧ 2 * a - (a + d) ∈ A) := fun ⟨hle, hm1⟩ =>
                  hno_both a (a + d) h0A h1A (by omega) ⟨hle, hm1, hm2⟩
                simp only [hnot1, ↓reduceIte, hm2, Finset.mem_insert, Finset.mem_singleton]
                right; omega
            · exfalso
              refine hmax.2.1 ⟨a, d, hd, fun i hi => ?_⟩
              have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
              rcases hi4 with rfl | rfl | rfl | rfl <;> simpa using ‹_ ∈ A›
  have hle1 : N ≤ (A ∪ P.biUnion (pairBlock4 A)).card := by
    simpa [Finset.card_range] using Finset.card_le_card hcover
  have hle2 : (A ∪ P.biUnion (pairBlock4 A)).card ≤ A.card + (P.biUnion (pairBlock4 A)).card :=
    Finset.card_union_le _ _
  have hle3 : (P.biUnion (pairBlock4 A)).card ≤ 2 * P.card := by
    calc (P.biUnion (pairBlock4 A)).card
        ≤ ∑ p ∈ P, (pairBlock4 A p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum fun p _ => pairBlock4_card_le A p
      _ = 2 * P.card := by simp [mul_comm]
  have hP : 2 * P.card = A.card * (A.card - 1) := two_mul_orderedPairs_card A
  cases hA : A.card with
  | zero => rw [hA] at hle2 hP; omega
  | succ m =>
    rw [hA] at hle2 hP
    have : (m + 1) * (m + 1) = (m + 1) + (m + 1) * m := by rw [Nat.mul_succ, Nat.add_comm]
    simp only [Nat.add_sub_cancel] at hP
    omega

theorem sat4_lower_sq (N : ℕ) : N ≤ sat 4 N * sat 4 N := by
  obtain ⟨A, hA, hcard⟩ := sat_attained (k := 4) (by decide) N
  rw [← hcard]
  exact maximal4_quadratic_lower hA

theorem sat4_lower_sqrt (N : ℕ) : Real.sqrt (N : ℝ) ≤ (sat 4 N : ℝ) := by
  have hsq : (N : ℝ) ≤ ((sat 4 N : ℝ)) ^ 2 := by
    have hnat : ((N : ℕ) : ℝ) ≤ ((sat 4 N * sat 4 N : ℕ) : ℝ) := by
      exact_mod_cast sat4_lower_sq N
    push_cast at hnat; nlinarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h

def base5Shift : ℕ → ℕ
  | 0 => 0
  | t + 1 => 5 * base5Shift t + 1

private theorem four_mul_base5Shift (t : ℕ) : 4 * base5Shift t + 1 = 5 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [base5Shift, pow_succ]; omega

noncomputable def base5C : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 =>
      (base5C t).image (fun u => 5 * u) ∪
      (base5C t).image (fun u => 5 * u + 1) ∪
      (base5C t).image (fun u => 5 * u + 2)

private theorem mem_base5C_succ {t x : ℕ} :
    x ∈ base5C (t + 1) ↔ ∃ u ∈ base5C t, x = 5 * u ∨ x = 5 * u + 1 ∨ x = 5 * u + 2 := by
  simp only [base5C, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr (Or.inl rfl)⟩
    · exact ⟨u, hu, Or.inr (Or.inr rfl)⟩
  · rintro ⟨u, hu, h | h | h⟩
    · exact Or.inl (Or.inl ⟨u, hu, h.symm⟩)
    · exact Or.inl (Or.inr ⟨u, hu, h.symm⟩)
    · exact Or.inr ⟨u, hu, h.symm⟩

private theorem base5C_card (t : ℕ) : (base5C t).card = 3 ^ t := by
  induction t with
  | zero => simp [base5C]
  | succ t ih =>
    simp only [base5C]
    have hd1 : Disjoint ((base5C t).image (fun u => 5 * u)) ((base5C t).image (fun u => 5 * u + 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h2; omega
    have hd2 : Disjoint (((base5C t).image (fun u => 5 * u)) ∪ ((base5C t).image (fun u => 5 * u + 1)))
        ((base5C t).image (fun u => 5 * u + 2)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1a; omega
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1b; omega
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_image_of_injective _ (fun _ _ h => by omega),
        Finset.card_image_of_injective _ (fun _ _ h => by omega),
        Finset.card_image_of_injective _ (fun _ _ h => by omega), ih, pow_succ]
    omega

private theorem base5C_le (t : ℕ) : ∀ x ∈ base5C t, x ≤ 2 * base5Shift t := by
  induction t with
  | zero => intro x hx; simp [base5C] at hx; subst hx; simp [base5Shift]
  | succ t ih =>
    intro x hx
    obtain ⟨u, hu, rfl | rfl | rfl⟩ := mem_base5C_succ.mp hx <;>
      · have := ih u hu; simp only [base5Shift]; omega

private theorem base5C_no_4ap_eq (t : ℕ) :
    ∀ a b c d, a ∈ base5C t → b ∈ base5C t → c ∈ base5C t → d ∈ base5C t →
      a + c = 2 * b → b + d = 2 * c → a = b ∧ b = c ∧ c = d := by
  induction t with
  | zero => intro a b c d ha hb hc hd _ _; simp [base5C] at ha hb hc hd; omega
  | succ t ih =>
    intro a b c d ha hb hc hd h1 h2
    obtain ⟨a', ha', ha_eq⟩ := mem_base5C_succ.mp ha
    obtain ⟨b', hb', hb_eq⟩ := mem_base5C_succ.mp hb
    obtain ⟨c', hc', hc_eq⟩ := mem_base5C_succ.mp hc
    obtain ⟨d', hd', hd_eq⟩ := mem_base5C_succ.mp hd
    rcases ha_eq with rfl | rfl | rfl <;> rcases hb_eq with rfl | rfl | rfl <;>
      rcases hc_eq with rfl | rfl | rfl <;> rcases hd_eq with rfl | rfl | rfl <;>
      try omega
    · have ⟨e1, e2, e3⟩ := ih a' b' c' d' ha' hb' hc' hd' (by omega) (by omega); omega
    · have ⟨e1, e2, e3⟩ := ih a' b' c' d' ha' hb' hc' hd' (by omega) (by omega); omega
    · have ⟨e1, e2, e3⟩ := ih a' b' c' d' ha' hb' hc' hd' (by omega) (by omega); omega

private theorem base5C_cover (t : ℕ) :
    ∀ x < 5 ^ t, ∃ u ∈ base5C t, ∃ v ∈ base5C t, ∃ w ∈ base5C t,
      u + w = 2 * v ∧ v + x = 2 * w + base5Shift t := by
  induction t with
  | zero =>
    intro x hx; have hx0 : x = 0 := by simp at hx; omega
    subst hx0; exact ⟨0, by simp [base5C], 0, by simp [base5C], 0, by simp [base5C], rfl, rfl⟩
  | succ t ih =>
    intro x hx
    have hq_lt : x / 5 < 5 ^ t := by rw [pow_succ] at hx; omega
    obtain ⟨u', hu', v', hv', w', hw', h1, h2⟩ := ih (x / 5) hq_lt
    have h5 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases h5 with hr | hr | hr | hr | hr
    · exact ⟨5 * u' + 2, mem_base5C_succ.mpr ⟨u', hu', Or.inr (Or.inr rfl)⟩,
             5 * v' + 1, mem_base5C_succ.mpr ⟨v', hv', Or.inr (Or.inl rfl)⟩,
             5 * w', mem_base5C_succ.mpr ⟨w', hw', Or.inl rfl⟩, by omega, by simp only [base5Shift]; omega⟩
    · exact ⟨5 * u', mem_base5C_succ.mpr ⟨u', hu', Or.inl rfl⟩,
             5 * v', mem_base5C_succ.mpr ⟨v', hv', Or.inl rfl⟩,
             5 * w', mem_base5C_succ.mpr ⟨w', hw', Or.inl rfl⟩, by omega, by simp only [base5Shift]; omega⟩
    · exact ⟨5 * u' + 1, mem_base5C_succ.mpr ⟨u', hu', Or.inr (Or.inl rfl)⟩,
             5 * v' + 1, mem_base5C_succ.mpr ⟨v', hv', Or.inr (Or.inl rfl)⟩,
             5 * w' + 1, mem_base5C_succ.mpr ⟨w', hw', Or.inr (Or.inl rfl)⟩, by omega, by simp only [base5Shift]; omega⟩
    · exact ⟨5 * u' + 2, mem_base5C_succ.mpr ⟨u', hu', Or.inr (Or.inr rfl)⟩,
             5 * v' + 2, mem_base5C_succ.mpr ⟨v', hv', Or.inr (Or.inr rfl)⟩,
             5 * w' + 2, mem_base5C_succ.mpr ⟨w', hw', Or.inr (Or.inr rfl)⟩, by omega, by simp only [base5Shift]; omega⟩
    · exact ⟨5 * u', mem_base5C_succ.mpr ⟨u', hu', Or.inl rfl⟩,
             5 * v' + 1, mem_base5C_succ.mpr ⟨v', hv', Or.inr (Or.inl rfl)⟩,
             5 * w' + 2, mem_base5C_succ.mpr ⟨w', hw', Or.inr (Or.inr rfl)⟩, by omega, by simp only [base5Shift]; omega⟩

private theorem not_apFree4_of_eq {A : Finset ℕ} {x u v w : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hxnot : x ∉ A)
    (h1 : u + w = 2 * v) (h2 : v + x = 2 * w) :
    ¬ APFreeSet 4 (insert x A) := by
  intro hfree
  have hvw : v ≠ w := by intro h; subst h; exact hxnot ((show x = v by omega) ▸ hv)
  by_cases hlt : v < w
  · refine hfree ⟨u, w - v, by omega, fun i hi => ?_⟩
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (by simpa using hu)
    · rw [show u + 1 * (w - v) = v by omega]; exact Finset.mem_insert_of_mem hv
    · rw [show u + 2 * (w - v) = w by omega]; exact Finset.mem_insert_of_mem hw
    · rw [show u + 3 * (w - v) = x by omega]; exact Finset.mem_insert_self x A
  · refine hfree ⟨x, v - w, by omega, fun i hi => ?_⟩
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · rw [show x + 0 * (v - w) = x by omega]; exact Finset.mem_insert_self x A
    · rw [show x + 1 * (v - w) = w by omega]; exact Finset.mem_insert_of_mem hw
    · rw [show x + 2 * (v - w) = v by omega]; exact Finset.mem_insert_of_mem hv
    · rw [show x + 3 * (v - w) = u by omega]; exact Finset.mem_insert_of_mem hu

noncomputable def base5Sat4 (t : ℕ) : Finset ℕ :=
  (base5C t).image (fun u => u + base5Shift t)

private theorem base5Sat4_maximal (t : ℕ) : IsMaximalAPFree 4 (5 ^ t) (base5Sat4 t) := by
  let s := base5Shift t
  have hpow := four_mul_base5Shift t
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have := base5C_le t u hu; omega
  · rintro ⟨a, d, hd, hall⟩
    obtain ⟨u0, hu0, _⟩ := Finset.mem_image.mp (hall 0 (by omega))
    obtain ⟨u1, hu1, _⟩ := Finset.mem_image.mp (hall 1 (by omega))
    obtain ⟨u2, hu2, _⟩ := Finset.mem_image.mp (hall 2 (by omega))
    obtain ⟨u3, hu3, _⟩ := Finset.mem_image.mp (hall 3 (by omega))
    have ⟨h01, _, _⟩ := base5C_no_4ap_eq t u0 u1 u2 u3 hu0 hu1 hu2 hu3 (by omega) (by omega)
    omega
  · intro x hxN hxnot
    obtain ⟨u, hu, v, hv, w, hw, h1, h2⟩ := base5C_cover t x hxN
    exact not_apFree4_of_eq
      (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      (Finset.mem_image.mpr ⟨w, hw, rfl⟩) hxnot (by omega) (by omega)

theorem sat4_pow5_le (t : ℕ) : sat 4 (5 ^ t) ≤ 3 ^ t := by
  have hcard : (base5Sat4 t).card = 3 ^ t := by
    rw [base5Sat4, Finset.card_image_of_injective _ (fun _ _ h => by omega), base5C_card]
  simpa [hcard] using sat_le_of_maximal (base5Sat4_maximal t)

/-- **Theorem 5.17(b) Real Power Packaging:** `s_4(5^t) ≤ (5^t)^(log 3 / log 5)` for every `t`. -/
theorem sat4_pow5_rpow (t : ℕ) :
    (sat 4 (5 ^ t) : ℝ) ≤ ((5 ^ t : ℕ) : ℝ) ^ (Real.log 3 / Real.log 5) := by
  have hle : (sat 4 (5 ^ t) : ℝ) ≤ ((3 ^ t : ℕ) : ℝ) := by exact_mod_cast sat4_pow5_le t
  have hlog5 : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrpow : ((5 ^ t : ℕ) : ℝ) ^ (Real.log 3 / Real.log 5) = ((3 ^ t : ℕ) : ℝ) := by
    push_cast
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (5 : ℝ) ^ t),
        Real.log_pow,
        show (t : ℝ) * Real.log 5 * (Real.log 3 / Real.log 5) = (t : ℝ) * Real.log 3 by
          field_simp [hlog5],
        ← Real.log_pow, Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ t)]
  rw [hrpow]
  exact hle

/-- **Complete P1 Theorem 5.17 (Master Bundled Statement).** -/
theorem thm_5_17 :
    (∀ N ≥ 1, Real.sqrt (2 / 3 : ℝ) ≤ (sat 3 N : ℝ) / Real.sqrt (N : ℝ) ∧
              (sat 3 N : ℝ) / Real.sqrt (N : ℝ) ≤ 2) ∧
    (∀ t : ℕ, sat 3 (4 ^ t) ≤ 2 ^ t) ∧
    (∀ N : ℕ, Real.sqrt (N : ℝ) ≤ (sat 4 N : ℝ)) ∧
    (∀ t : ℕ, (sat 4 (5 ^ t) : ℝ) ≤ ((5 ^ t : ℕ) : ℝ) ^ (Real.log 3 / Real.log 5)) :=
  ⟨fun _ hN => sat3_theta_sqrt hN, sat3_pow4_le, sat4_lower_sqrt, sat4_pow5_rpow⟩

end GrokThm517

#print axioms GrokThm517.sat3_lower_quadratic
#print axioms GrokThm517.sat3_lower_sqrt
#print axioms GrokThm517.sat3_lower_exact_quad
#print axioms GrokThm517.sat3_le_two_sqrt
#print axioms GrokThm517.sat3_pow4_le_sqrt
#print axioms GrokThm517.sat3_theta_sqrt
#print axioms GrokThm517.sat4_lower_sqrt
#print axioms GrokThm517.sat4_pow5_rpow
#print axioms GrokThm517.thm_5_17
