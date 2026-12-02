/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

GrokSaturation.lean : Complete Mathlib formalization of P1 Theorem 5.17 (saturation numbers
`s_3(N)` and `s_4(N)` for inclusion-maximal AP-free subsets of `{0, …, N-1}`) and Erratum E21:
* `sat3_quad_lower`, `satNum3_quad_lower`: `2 * N ≤ 2 * |A| + 3 * |A| * (|A| - 1)` for every
  inclusion-maximal 3-AP-free `A ⊆ Finset.range N`.
* `sat3_real_lower`, `sat3_liminf_lower`: `sqrt(2N/3) - 1/3 ≤ s_3(N)` for all `N ≥ 1` (indeed
  `sqrt(2N/3) ≤ s_3(N)`), and `∀ ε > 0, ∀ᶠ N, sqrt(2/3) - ε ≤ s_3(N) / sqrt N`.
* `sat3_pow4_upper`: explicit shifted base-4 `{0, 1}` Cantor set gives `s_3(4^t) ≤ 2^t`.
* `sat3_all_N_sq_upper`, `sat3_all_N_upper`, `erratum_E21`: Csajbók–Nagy all-`N` packaging
  proving `s_3(N)^2 ≤ 4N`, `s_3(N) ≤ 2 * sqrt N`, and `s_3(N) ≤ 4 * sqrt N` (closing Erratum E21).
* `thm5_17_a_asymptotic`: exact `Θ(sqrt N)` sandwich for `k = 3`.
* `sat4_quad_lower`, `sat4_real_lower`, `sat4_pow5_upper`, `thm5_17_b_k4`: both halves of
  Theorem 5.17(b): `N ≤ |A|^2` (hence `sqrt N ≤ s_4(N)`) for all `N ≥ 1`, and `s_4(5^t) ≤ 3^t`
  via the shifted base-5 `{0, 1, 2}` Cantor set.

Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter

namespace GrokSaturation

/-- `A` contains no `k`-term arithmetic progression with positive common difference. -/
def APFreeFinset (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ A)

/-- `A` is an inclusion-maximal `k`-AP-free subset of `{0, …, N-1}`. -/
def IsMaximalAPFree (k N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range N ∧ APFreeFinset k A ∧
    ∀ x ∈ Finset.range N, x ∉ A → ¬ APFreeFinset k (insert x A)

/-- Saturation number `s_k(N)`: minimum cardinality of an inclusion-maximal `k`-AP-free subset
of `{0, …, N-1}`. -/
noncomputable def satNum (k N : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ A : Finset ℕ, IsMaximalAPFree k N A ∧ A.card = m }

/-- For every `k ≥ 2` and `N`, an inclusion-maximal `k`-AP-free subset of `Finset.range N` exists. -/
theorem exists_maximalAPFree {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ A : Finset ℕ, IsMaximalAPFree k N A := by
  classical
  let valid : Finset (Finset ℕ) := (Finset.range N).powerset.filter (fun A => APFreeFinset k A)
  have hempty : ∅ ∈ valid := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, fun a d _ hall => ?_⟩
    exact Finset.notMem_empty (a + 0 * d) (hall 0 (by omega))
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hempty⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
  refine ⟨A, hA_mem.1, hA_mem.2, fun x hxN hxnot hfree => ?_⟩
  have hins_mem : insert x A ∈ valid := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset_iff.mpr ⟨hxN, hA_mem.1⟩, hfree⟩
  have hle := hA_max (insert x A) hins_mem
  rw [Finset.card_insert_of_notMem hxnot] at hle
  omega

theorem satNum_set_nonempty {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    { m : ℕ | ∃ A : Finset ℕ, IsMaximalAPFree k N A ∧ A.card = m }.Nonempty := by
  obtain ⟨A, hA⟩ := exists_maximalAPFree hk N
  exact ⟨A.card, A, hA, rfl⟩

theorem satNum_le_of_maximal {k N : ℕ} {A : Finset ℕ} (h : IsMaximalAPFree k N A) :
    satNum k N ≤ A.card :=
  Nat.sInf_le ⟨A, h, rfl⟩

theorem exists_satNum_witness {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ A : Finset ℕ, IsMaximalAPFree k N A ∧ A.card = satNum k N :=
  Nat.sInf_mem (satNum_set_nonempty hk N)

/-! ## Part 1: Quadratic and real lower bounds for `k = 3` -/

/-- **P1 Theorem 5.17(a), quadratic lower bound:** every inclusion-maximal 3-AP-free subset
`A ⊆ {0, …, N-1}` satisfies `2 * N ≤ 2 * |A| + 3 * |A| * (|A| - 1)`. -/
theorem sat3_quad_lower {N : ℕ} {A : Finset ℕ} (hmax : IsMaximalAPFree 3 N A) :
    2 * N ≤ 2 * A.card + 3 * A.card * (A.card - 1) := by
  classical
  let P : Finset (ℕ × ℕ) := A.offDiag.filter (fun p => p.1 < p.2)
  let P' : Finset (ℕ × ℕ) := A.offDiag.filter (fun p => p.2 < p.1)
  have hP'_eq : P' = P.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [P, P', Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag, Prod.swap,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv, hne⟩, hlt⟩
      exact ⟨(v, u), ⟨⟨hv, hu, hne.symm⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy, hne⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx, hne.symm⟩, hlt⟩
  have hP'_card : P'.card = P.card := by
    rw [hP'_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hdisj : Disjoint P P' := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [P, P', Finset.mem_filter] at hp hp'
    omega
  have hunion : P ∪ P' = A.offDiag := by
    ext ⟨u, v⟩
    simp only [P, P', Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨hu, hv, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨hu, hv, hne⟩, h⟩
      · exact Or.inr ⟨⟨hu, hv, hne⟩, h⟩
  have h2P : 2 * P.card = A.card * (A.card - 1) := by
    have hc : P.card + P'.card = A.offDiag.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hP'_card, Finset.offDiag_card] at hc
    cases hA : A.card with
    | zero => rw [hA] at hc; omega
    | succ m =>
      rw [hA] at hc
      have hmul : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simp only [Nat.add_sub_cancel]
      omega
  let B1 : Finset ℕ := P.image (fun p => 2 * p.1 - p.2)
  let B2 : Finset ℕ := P.image (fun p => (p.1 + p.2) / 2)
  let B3 : Finset ℕ := P.image (fun p => 2 * p.2 - p.1)
  have hcover : Finset.range N ⊆ A ∪ B1 ∪ B2 ∪ B3 := by
    intro x hxN
    by_cases hxA : x ∈ A
    · simp [hxA]
    · have hnotfree := hmax.2.2 x hxN hxA
      unfold APFreeFinset at hnotfree
      push Not at hnotfree
      obtain ⟨a, d, hd, hall⟩ := hnotfree
      have h0 : a = x ∨ a ∈ A := by
        simpa using Finset.mem_insert.mp (hall 0 (by omega))
      have h1 : a + d = x ∨ a + d ∈ A := by
        simpa using Finset.mem_insert.mp (hall 1 (by omega))
      have h2 : a + 2 * d = x ∨ a + 2 * d ∈ A := by
        simpa using Finset.mem_insert.mp (hall 2 (by omega))
      rcases h0 with rfl | h0A
      · have h1A : a + d ∈ A := h1.resolve_left (by omega)
        have h2A : a + 2 * d ∈ A := h2.resolve_left (by omega)
        have hp : (a + d, a + 2 * d) ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_offDiag]
          exact ⟨⟨h1A, h2A, by omega⟩, by omega⟩
        have hxB1 : a ∈ B1 := Finset.mem_image.mpr ⟨(a + d, a + 2 * d), hp, by omega⟩
        simp [hxB1]
      · rcases h1 with hx1 | h1A
        · have h2A : a + 2 * d ∈ A := h2.resolve_left (by omega)
          have hp : (a, a + 2 * d) ∈ P := by
            simp only [P, Finset.mem_filter, Finset.mem_offDiag]
            exact ⟨⟨h0A, h2A, by omega⟩, by omega⟩
          have hxB2 : x ∈ B2 := Finset.mem_image.mpr ⟨(a, a + 2 * d), hp, by omega⟩
          simp [hxB2]
        · rcases h2 with hx2 | h2A
          · have hp : (a, a + d) ∈ P := by
              simp only [P, Finset.mem_filter, Finset.mem_offDiag]
              exact ⟨⟨h0A, h1A, by omega⟩, by omega⟩
            have hxB3 : x ∈ B3 := Finset.mem_image.mpr ⟨(a, a + d), hp, by omega⟩
            simp [hxB3]
          · exfalso
            refine hmax.2.1 a d hd fun i hi => ?_
            match i with
            | 0 => simpa using h0A
            | 1 => simpa using h1A
            | 2 => simpa using h2A
            | _ + 3 => omega
  have hcard : N ≤ A.card + 3 * P.card := by
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ ≤ (A ∪ B1 ∪ B2 ∪ B3).card := Finset.card_le_card hcover
      _ ≤ (A ∪ B1 ∪ B2).card + B3.card := Finset.card_union_le _ _
      _ ≤ (A ∪ B1).card + B2.card + B3.card := by linarith [Finset.card_union_le (A ∪ B1) B2]
      _ ≤ A.card + B1.card + B2.card + B3.card := by linarith [Finset.card_union_le A B1]
      _ ≤ A.card + P.card + P.card + P.card := by
          have h1 : B1.card ≤ P.card := Finset.card_image_le
          have h2 : B2.card ≤ P.card := Finset.card_image_le
          have h3 : B3.card ≤ P.card := Finset.card_image_le
          omega
      _ = A.card + 3 * P.card := by omega
  have hassoc : 3 * A.card * (A.card - 1) = 3 * (A.card * (A.card - 1)) := Nat.mul_assoc _ _ _
  omega

theorem satNum3_quad_lower (N : ℕ) :
    2 * N ≤ 2 * satNum 3 N + 3 * satNum 3 N * (satNum 3 N - 1) := by
  obtain ⟨A, hmax, hcard⟩ := exists_satNum_witness (by omega : 2 ≤ 3) N
  rw [← hcard]
  exact sat3_quad_lower hmax

/-- Sharp real lower bound: for every `N ≥ 1`, `sqrt(2N/3) ≤ s_3(N)`. -/
theorem sat3_real_lower_sharp {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (2 * (N : ℝ) / 3) ≤ (satNum 3 N : ℝ) := by
  have hq := satNum3_quad_lower N
  have hs_pos : 1 ≤ satNum 3 N := by
    by_contra h0
    have hz : satNum 3 N = 0 := by omega
    rw [hz] at hq
    omega
  have hquad_nat : 2 * N ≤ 3 * (satNum 3 N) ^ 2 := by
    have hmul : 3 * satNum 3 N * (satNum 3 N - 1) + 3 * satNum 3 N = 3 * (satNum 3 N) ^ 2 := by
      cases hs : satNum 3 N with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  have hquad_real : 2 * (N : ℝ) / 3 ≤ ((satNum 3 N : ℝ)) ^ 2 := by
    have hcast : (2 * N : ℝ) ≤ 3 * ((satNum 3 N : ℝ)) ^ 2 := by exact_mod_cast hquad_nat
    linarith
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hquad_real⟩

/-- **P1 Theorem 5.17(a), real lower bound:** for every `N ≥ 1`,
`sqrt(2N/3) - 1/3 ≤ s_3(N)`. -/
theorem sat3_real_lower {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (2 * (N : ℝ) / 3) - 1 / 3 ≤ (satNum 3 N : ℝ) := by
  linarith [sat3_real_lower_sharp hN]

/-- Asymptotic form of the `k = 3` lower bound: `liminf s_3(N) / sqrt(N) ≥ sqrt(2/3)`. -/
theorem sat3_liminf_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      Real.sqrt (2 / 3) - ε ≤ (satNum 3 N : ℝ) / Real.sqrt (N : ℝ) := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsplit : Real.sqrt (2 * (N : ℝ) / 3) = Real.sqrt (2 / 3) * Real.sqrt (N : ℝ) := by
    rw [show 2 * (N : ℝ) / 3 = (2 / 3) * (N : ℝ) by ring, Real.sqrt_mul (by norm_num)]
  have hsharp := sat3_real_lower_sharp hN
  rw [hsplit] at hsharp
  have hdiv : Real.sqrt (2 / 3) ≤ (satNum 3 N : ℝ) / Real.sqrt (N : ℝ) :=
    (le_div_iff₀ hsqN).mpr hsharp
  linarith

/-! ## Part 2: Base-4 Cantor construction & all-`N` upper bound (`k = 3`) -/

/-- Base-4 all-ones shift `s_4(t) = (4^t - 1) / 3`. -/
def base4Shift : ℕ → ℕ
  | 0 => 0
  | t + 1 => 4 * base4Shift t + 1

private theorem three_mul_base4Shift (t : ℕ) : 3 * base4Shift t + 1 = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [base4Shift, pow_succ]; omega

/-- The base-4 `{0, 1}` Cantor set `Q_t ⊆ Finset ℕ`. -/
def base4ZeroOne : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 => (base4ZeroOne t).image (fun u => 4 * u) ∪ (base4ZeroOne t).image (fun u => 4 * u + 1)

private theorem mem_base4ZeroOne_succ {t x : ℕ} :
    x ∈ base4ZeroOne (t + 1) ↔
      ∃ u ∈ base4ZeroOne t, x = 4 * u ∨ x = 4 * u + 1 := by
  simp only [base4ZeroOne, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩
  · rintro ⟨u, hu, rfl | rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩

private theorem base4ZeroOne_card (t : ℕ) : (base4ZeroOne t).card = 2 ^ t := by
  induction t with
  | zero => simp [base4ZeroOne]
  | succ t ih =>
    simp only [base4ZeroOne]
    have hdisj : Disjoint ((base4ZeroOne t).image (fun u => 4 * u))
        ((base4ZeroOne t).image (fun u => 4 * u + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp hy
      omega
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_image_of_injective _ (fun _ _ h => by omega), ih, pow_succ]
    omega

private theorem base4ZeroOne_le (t : ℕ) : ∀ x ∈ base4ZeroOne t, x ≤ base4Shift t := by
  induction t with
  | zero =>
    intro x hx
    simp only [base4ZeroOne, Finset.mem_singleton] at hx
    subst hx; simp [base4Shift]
  | succ t ih =>
    intro x hx
    obtain ⟨u, hu, rfl | rfl⟩ := mem_base4ZeroOne_succ.mp hx <;>
      · have := ih u hu; simp only [base4Shift]; omega

private theorem base4ZeroOne_no_3ap_eq (t : ℕ) :
    ∀ a b c, a ∈ base4ZeroOne t → b ∈ base4ZeroOne t → c ∈ base4ZeroOne t →
      a + c = 2 * b → a = b ∧ b = c := by
  induction t with
  | zero =>
    intro a b c ha hb hc _
    simp only [base4ZeroOne, Finset.mem_singleton] at ha hb hc
    omega
  | succ t ih =>
    intro a b c ha hb hc heq
    obtain ⟨a', ha', ha_eq⟩ := mem_base4ZeroOne_succ.mp ha
    obtain ⟨b', hb', hb_eq⟩ := mem_base4ZeroOne_succ.mp hb
    obtain ⟨c', hc', hc_eq⟩ := mem_base4ZeroOne_succ.mp hc
    rcases ha_eq with rfl | rfl <;>
      rcases hb_eq with rfl | rfl <;>
      rcases hc_eq with rfl | rfl <;>
      try omega
    · have ⟨h1, h2⟩ := ih a' b' c' ha' hb' hc' (by omega); omega
    · have ⟨h1, h2⟩ := ih a' b' c' ha' hb' hc' (by omega); omega

private theorem base4ZeroOne_cover (t : ℕ) :
    ∀ x, x < 4 ^ t → ∃ a ∈ base4ZeroOne t, ∃ b ∈ base4ZeroOne t,
      x + a = 2 * b + base4Shift t := by
  induction t with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    exact ⟨0, by simp [base4ZeroOne], 0, by simp [base4ZeroOne], rfl⟩
  | succ t ih =>
    intro x hx
    have hq_lt : x / 4 < 4 ^ t := by rw [pow_succ] at hx; omega
    obtain ⟨a', ha', b', hb', hrec⟩ := ih (x / 4) hq_lt
    have hdiv : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
    have hmod_lt : x % 4 < 4 := Nat.mod_lt x (by decide)
    have h0 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h0 with hr | hr | hr | hr
    · exact ⟨4 * a' + 1, mem_base4ZeroOne_succ.mpr ⟨a', ha', Or.inr rfl⟩,
        4 * b', mem_base4ZeroOne_succ.mpr ⟨b', hb', Or.inl rfl⟩, by simp only [base4Shift]; omega⟩
    · exact ⟨4 * a', mem_base4ZeroOne_succ.mpr ⟨a', ha', Or.inl rfl⟩,
        4 * b', mem_base4ZeroOne_succ.mpr ⟨b', hb', Or.inl rfl⟩, by simp only [base4Shift]; omega⟩
    · exact ⟨4 * a' + 1, mem_base4ZeroOne_succ.mpr ⟨a', ha', Or.inr rfl⟩,
        4 * b' + 1, mem_base4ZeroOne_succ.mpr ⟨b', hb', Or.inr rfl⟩, by simp only [base4Shift]; omega⟩
    · exact ⟨4 * a', mem_base4ZeroOne_succ.mpr ⟨a', ha', Or.inl rfl⟩,
        4 * b' + 1, mem_base4ZeroOne_succ.mpr ⟨b', hb', Or.inr rfl⟩, by simp only [base4Shift]; omega⟩

private theorem not_apFree3_insert_of_eq {A : Finset ℕ} {x u v : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (hxnot : x ∉ A) (heq : x + u = 2 * v) :
    ¬ APFreeFinset 3 (insert x A) := by
  intro hfree
  have huv : u ≠ v := by
    intro h; subst h
    have hxu : x = u := by omega
    exact hxnot (hxu ▸ hu)
  by_cases hlt : u < v
  · refine hfree u (v - u) (by omega) fun i hi => ?_
    match i with
    | 0 => exact Finset.mem_insert_of_mem (by simpa using hu)
    | 1 =>
      have : u + 1 * (v - u) = v := by omega
      rw [this]; exact Finset.mem_insert_of_mem hv
    | 2 =>
      have : u + 2 * (v - u) = x := by omega
      rw [this]; exact Finset.mem_insert_self x A
    | _ + 3 => omega
  · refine hfree x (u - v) (by omega) fun i hi => ?_
    match i with
    | 0 =>
      have : x + 0 * (u - v) = x := by omega
      rw [this]; exact Finset.mem_insert_self x A
    | 1 =>
      have : x + 1 * (u - v) = v := by omega
      rw [this]; exact Finset.mem_insert_of_mem hv
    | 2 =>
      have : x + 2 * (u - v) = u := by omega
      rw [this]; exact Finset.mem_insert_of_mem hu
    | _ + 3 => omega

/-- Family I: shifted base-4 Cantor set `Q_t + c` of exact cardinality `2^t`, maximal in
`[0, N)` for every `base4Shift t < N ≤ 4^t`. -/
def base4SatAt (t N : ℕ) : Finset ℕ :=
  (base4ZeroOne t).image (fun u => u + (N - 1 - 2 * base4Shift t))

theorem base4SatAt_card (t N : ℕ) : (base4SatAt t N).card = 2 ^ t := by
  unfold base4SatAt
  rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), base4ZeroOne_card]

theorem base4SatAt_isMaximal (t N : ℕ) (hlo : base4Shift t < N) (hhi : N ≤ 4 ^ t) :
    IsMaximalAPFree 3 N (base4SatAt t N) := by
  let c := N - 1 - 2 * base4Shift t
  have hpow := three_mul_base4Shift t
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have hu_le := base4ZeroOne_le t u hu
    exact Finset.mem_range.mpr (by omega)
  · intro a d hd hall
    obtain ⟨u0, hu0, heq0⟩ := Finset.mem_image.mp (hall 0 (by omega))
    obtain ⟨u1, hu1, heq1⟩ := Finset.mem_image.mp (hall 1 (by omega))
    obtain ⟨u2, hu2, heq2⟩ := Finset.mem_image.mp (hall 2 (by omega))
    have ⟨h01, _⟩ := base4ZeroOne_no_3ap_eq t u0 u1 u2 hu0 hu1 hu2 (by omega)
    omega
  · intro x hxN hxnot
    have hxlt : x < N := Finset.mem_range.mp hxN
    have hy_lt : x + base4Shift t - c < 4 ^ t := by omega
    obtain ⟨a, ha, b, hb, hcov⟩ := base4ZeroOne_cover t (x + base4Shift t - c) hy_lt
    have hma : a + c ∈ base4SatAt t N := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hmb : b + c ∈ base4SatAt t N := Finset.mem_image.mpr ⟨b, hb, rfl⟩
    exact not_apFree3_insert_of_eq hma hmb hxnot (by omega)

/-- **P1 Theorem 5.17(a), power-of-four upper bound:** for every `t`, `s_3(4^t) ≤ 2^t`. -/
theorem sat3_pow4_upper (t : ℕ) : satNum 3 (4 ^ t) ≤ 2 ^ t := by
  have hpow := three_mul_base4Shift t
  have hmax := base4SatAt_isMaximal t (4 ^ t) (by omega) (le_refl _)
  calc satNum 3 (4 ^ t) ≤ (base4SatAt t (4 ^ t)).card := satNum_le_of_maximal hmax
    _ = 2 ^ t := base4SatAt_card t (4 ^ t)

/-- Family II: doubled base-4 Cantor bridge `Q_t ∪ (Q_t + (2 * s_4(t) + 1))` of exact size
`2^(t+1)`, maximal in `[0, N)` for every `4^t < N ≤ base4Shift (t+1) + 1`. -/
def base4Bridge (t : ℕ) : Finset ℕ :=
  base4ZeroOne t ∪ (base4ZeroOne t).image (fun u => u + (2 * base4Shift t + 1))

theorem base4Bridge_card (t : ℕ) : (base4Bridge t).card = 2 ^ (t + 1) := by
  unfold base4Bridge
  have hdisj : Disjoint (base4ZeroOne t)
      ((base4ZeroOne t).image (fun u => u + (2 * base4Shift t + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp hy
    have hx_le := base4ZeroOne_le t x hx
    omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by omega),
    base4ZeroOne_card, pow_succ]
  omega

theorem base4Bridge_isMaximal (t N : ℕ)
    (hlo : 4 ^ t < N) (hhi : N ≤ base4Shift (t + 1) + 1) :
    IsMaximalAPFree 3 N (base4Bridge t) := by
  let s := base4Shift t
  let W := 2 * s + 1
  have hpow := three_mul_base4Shift t
  have hsucc : base4Shift (t + 1) = 4 * s + 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [base4Bridge, Finset.mem_union, Finset.mem_image] at hy
    rcases hy with hy0 | ⟨u, hu, rfl⟩
    · have := base4ZeroOne_le t y hy0; exact Finset.mem_range.mpr (by omega)
    · have := base4ZeroOne_le t u hu; exact Finset.mem_range.mpr (by omega)
  · intro a d hd hall
    have hmem : ∀ z ∈ base4Bridge t,
        (z ∈ base4ZeroOne t ∧ z ≤ s) ∨ (∃ u ∈ base4ZeroOne t, u ≤ s ∧ z = u + W) := by
      intro z hz
      simp only [base4Bridge, Finset.mem_union, Finset.mem_image] at hz
      rcases hz with hz0 | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨hz0, base4ZeroOne_le t z hz0⟩
      · exact Or.inr ⟨u, hu, base4ZeroOne_le t u hu, rfl⟩
    have h0 := hmem (a + 0 * d) (hall 0 (by omega))
    have h1 := hmem (a + 1 * d) (hall 1 (by omega))
    have h2 := hmem (a + 2 * d) (hall 2 (by omega))
    rcases h0 with ⟨ha, ha_le⟩ | ⟨u0, hu0, hu0_le, heq0⟩ <;>
      rcases h1 with ⟨hb, hb_le⟩ | ⟨u1, hu1, hu1_le, heq1⟩ <;>
      rcases h2 with ⟨hc, hc_le⟩ | ⟨u2, hu2, hu2_le, heq2⟩ <;>
      try omega
    · have ⟨h01, _⟩ := base4ZeroOne_no_3ap_eq t _ _ _ ha hb hc (by omega); omega
    · have ⟨h01, _⟩ := base4ZeroOne_no_3ap_eq t u0 u1 u2 hu0 hu1 hu2 (by omega); omega
  · intro x hxN hxnot
    have hxlt : x < N := Finset.mem_range.mp hxN
    by_cases hlow : x ≤ 2 * s
    · have hy_lt : x + s < 4 ^ t := by omega
      obtain ⟨a, ha, b, hb, hcov⟩ := base4ZeroOne_cover t (x + s) hy_lt
      have hma : a ∈ base4Bridge t := Finset.mem_union_left _ ha
      have hmb : b ∈ base4Bridge t := Finset.mem_union_left _ hb
      exact not_apFree3_insert_of_eq hma hmb hxnot (by omega)
    · have hy_lt : x - (s + 1) < 4 ^ t := by omega
      obtain ⟨a, ha, b, hb, hcov⟩ := base4ZeroOne_cover t (x - (s + 1)) hy_lt
      have hma : a + W ∈ base4Bridge t :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      have hmb : b + W ∈ base4Bridge t :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
      exact not_apFree3_insert_of_eq hma hmb hxnot (by omega)

private theorem exists_quartic_bracket (N : ℕ) (hN : 1 ≤ N) :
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
        have hs_ge : 1 ≤ base4Shift (t + 1) := by simp [base4Shift]
        have hdef : base4Shift (t + 1 + 1) = 4 * base4Shift (t + 1) + 1 := rfl
        omega

private theorem two_pow_sq (t : ℕ) : (2 ^ t) ^ 2 = 4 ^ t := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **P1 Theorem 5.17(a), all-`N` integer upper bound:** `(s_3(N))^2 ≤ 4 * N` for every `N ≥ 1`. -/
theorem sat3_all_N_sq_upper {N : ℕ} (hN : 1 ≤ N) : (satNum 3 N) ^ 2 ≤ 4 * N := by
  obtain ⟨t, hlo, hhi⟩ := exists_quartic_bracket N hN
  by_cases hcase : N ≤ 4 ^ t
  · have hle : satNum 3 N ≤ 2 ^ t :=
      (satNum_le_of_maximal (base4SatAt_isMaximal t N hlo hcase)).trans_eq (base4SatAt_card t N)
    have hsq : (satNum 3 N) ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left hle 2
    rw [two_pow_sq] at hsq
    have hpow := three_mul_base4Shift t
    omega
  · have hgt : 4 ^ t < N := by omega
    have hle : satNum 3 N ≤ 2 ^ (t + 1) :=
      (satNum_le_of_maximal (base4Bridge_isMaximal t N hgt hhi)).trans_eq (base4Bridge_card t)
    have hsq : (satNum 3 N) ^ 2 ≤ (2 ^ (t + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
    have hpow4 : (2 ^ (t + 1)) ^ 2 = 4 ^ t * 4 := by
      rw [two_pow_sq, pow_succ]
    omega

/-- **P1 Theorem 5.17(a), all-`N` real upper bound:** `s_3(N) ≤ 2 * sqrt N` for every `N ≥ 1`. -/
theorem sat3_all_N_upper {N : ℕ} (hN : 1 ≤ N) : (satNum 3 N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hsq_nat : (satNum 3 N) ^ 2 ≤ 4 * N := sat3_all_N_sq_upper hN
  have hsq_real : ((satNum 3 N : ℝ)) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hcast : ((satNum 3 N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by exact_mod_cast hsq_nat
    linarith
  have hnonneg : 0 ≤ 2 * Real.sqrt (N : ℝ) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) (satNum 3 N)]

/-- **Erratum E21:** `s_3(N) ≤ 4 * sqrt N` for every `N ≥ 1` (weakening of `s_3(N) ≤ 2 * sqrt N`,
confirming C18's text is true while understating the sharp factor 2 from `|A|^2 ≤ 4N`). -/
theorem erratum_E21 {N : ℕ} (hN : 1 ≤ N) : (satNum 3 N : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by
  have h := sat3_all_N_upper hN
  have hnn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  linarith

/-- **P1 Theorem 5.17(a) (full `Θ(sqrt N)` asymptotic sandwich):**
for every `N ≥ 1`, `sqrt(2N/3) - 1/3 ≤ s_3(N) ≤ 2 * sqrt N`, and `s_3(4^t) ≤ 2^t` for all `t`. -/
theorem thm5_17_a_asymptotic :
    (∀ N : ℕ, 1 ≤ N →
      Real.sqrt (2 * (N : ℝ) / 3) - 1 / 3 ≤ (satNum 3 N : ℝ) ∧
        (satNum 3 N : ℝ) ≤ 2 * Real.sqrt (N : ℝ)) ∧
    (∀ t : ℕ, satNum 3 (4 ^ t) ≤ 2 ^ t) :=
  ⟨fun _ hN => ⟨sat3_real_lower hN, sat3_all_N_upper hN⟩, sat3_pow4_upper⟩

/-! ## Part 3: Theorem 5.17(b) for `k = 4` (`N ≤ |A|^2` and `s_4(5^t) ≤ 3^t`) -/

/-- **P1 Theorem 5.17(b), universal lower bound:** every inclusion-maximal 4-AP-free subset
`A ⊆ {0, …, N-1}` satisfies `N ≤ |A|^2` (every `x < N` has the form `2 * u - v` with `u, v ∈ A`). -/
theorem sat4_quad_lower {N : ℕ} {A : Finset ℕ} (hmax : IsMaximalAPFree 4 N A) :
    N ≤ A.card ^ 2 := by
  classical
  have hcover : Finset.range N ⊆ (A ×ˢ A).image (fun p => 2 * p.1 - p.2) := by
    intro x hxN
    by_cases hxA : x ∈ A
    · exact Finset.mem_image.mpr ⟨(x, x), Finset.mem_product.mpr ⟨hxA, hxA⟩, by omega⟩
    · have hnotfree := hmax.2.2 x hxN hxA
      unfold APFreeFinset at hnotfree
      push Not at hnotfree
      obtain ⟨a, d, hd, hall⟩ := hnotfree
      have h0 : a = x ∨ a ∈ A := by
        simpa using Finset.mem_insert.mp (hall 0 (by omega))
      have h1 : a + d = x ∨ a + d ∈ A := by
        simpa using Finset.mem_insert.mp (hall 1 (by omega))
      have h2 : a + 2 * d = x ∨ a + 2 * d ∈ A := by
        simpa using Finset.mem_insert.mp (hall 2 (by omega))
      have h3 : a + 3 * d = x ∨ a + 3 * d ∈ A := by
        simpa using Finset.mem_insert.mp (hall 3 (by omega))
      rcases h0 with rfl | h0A
      · have h1A : a + d ∈ A := h1.resolve_left (by omega)
        have h2A : a + 2 * d ∈ A := h2.resolve_left (by omega)
        exact Finset.mem_image.mpr ⟨(a + d, a + 2 * d), Finset.mem_product.mpr ⟨h1A, h2A⟩, by omega⟩
      · rcases h1 with hx1 | h1A
        · have h2A : a + 2 * d ∈ A := h2.resolve_left (by omega)
          have h3A : a + 3 * d ∈ A := h3.resolve_left (by omega)
          exact Finset.mem_image.mpr ⟨(a + 2 * d, a + 3 * d),
            Finset.mem_product.mpr ⟨h2A, h3A⟩, by omega⟩
        · rcases h2 with hx2 | h2A
          · exact Finset.mem_image.mpr ⟨(a + d, a), Finset.mem_product.mpr ⟨h1A, h0A⟩, by omega⟩
          · rcases h3 with hx3 | h3A
            · exact Finset.mem_image.mpr ⟨(a + 2 * d, a + d),
                Finset.mem_product.mpr ⟨h2A, h1A⟩, by omega⟩
            · exfalso
              refine hmax.2.1 a d hd fun i hi => ?_
              match i with
              | 0 => simpa using h0A
              | 1 => simpa using h1A
              | 2 => simpa using h2A
              | 3 => simpa using h3A
              | _ + 4 => omega
  calc N = (Finset.range N).card := (Finset.card_range N).symm
    _ ≤ ((A ×ˢ A).image (fun p => 2 * p.1 - p.2)).card := Finset.card_le_card hcover
    _ ≤ (A ×ˢ A).card := Finset.card_image_le
    _ = A.card * A.card := Finset.card_product A A
    _ = A.card ^ 2 := by ring

theorem sat4_real_lower {N : ℕ} (_hN : 1 ≤ N) :
    Real.sqrt (N : ℝ) ≤ (satNum 4 N : ℝ) := by
  obtain ⟨A, hmax, hcard⟩ := exists_satNum_witness (by omega : 2 ≤ 4) N
  have hle : N ≤ (satNum 4 N) ^ 2 := hcard ▸ sat4_quad_lower hmax
  have hcast : (N : ℝ) ≤ ((satNum 4 N : ℝ)) ^ 2 := by exact_mod_cast hle
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hcast⟩

/-- Base-5 all-ones shift `s_5(t) = (5^t - 1) / 4`. -/
def base5Shift : ℕ → ℕ
  | 0 => 0
  | t + 1 => 5 * base5Shift t + 1

private theorem four_mul_base5Shift (t : ℕ) : 4 * base5Shift t + 1 = 5 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [base5Shift, pow_succ]; omega

/-- Base-5 `{0, 1, 2}` Cantor set `C_t^(4) ⊆ Finset ℕ`. -/
def base5ZeroOneTwo : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 =>
      (base5ZeroOneTwo t).image (fun u => 5 * u) ∪
      (base5ZeroOneTwo t).image (fun u => 5 * u + 1) ∪
      (base5ZeroOneTwo t).image (fun u => 5 * u + 2)

private theorem mem_base5ZeroOneTwo_succ {t x : ℕ} :
    x ∈ base5ZeroOneTwo (t + 1) ↔
      ∃ u ∈ base5ZeroOneTwo t, x = 5 * u ∨ x = 5 * u + 1 ∨ x = 5 * u + 2 := by
  simp only [base5ZeroOneTwo, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr (Or.inl rfl)⟩
    · exact ⟨u, hu, Or.inr (Or.inr rfl)⟩
  · rintro ⟨u, hu, rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨u, hu, rfl⟩)
    · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
    · exact Or.inr ⟨u, hu, rfl⟩

private theorem base5ZeroOneTwo_card (t : ℕ) : (base5ZeroOneTwo t).card = 3 ^ t := by
  induction t with
  | zero => simp [base5ZeroOneTwo]
  | succ t ih =>
    simp only [base5ZeroOneTwo]
    have hd01 : Disjoint ((base5ZeroOneTwo t).image (fun u => 5 * u))
        ((base5ZeroOneTwo t).image (fun u => 5 * u + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp hy
      omega
    have hd012 : Disjoint ((base5ZeroOneTwo t).image (fun u => 5 * u) ∪
        (base5ZeroOneTwo t).image (fun u => 5 * u + 1))
        ((base5ZeroOneTwo t).image (fun u => 5 * u + 2)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp hx with hx0 | hx1
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx0; omega
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx1; omega
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_image_of_injective _ (fun _ _ h => by omega), ih, pow_succ]
    omega

private theorem base5ZeroOneTwo_le (t : ℕ) : ∀ x ∈ base5ZeroOneTwo t, x ≤ 2 * base5Shift t := by
  induction t with
  | zero =>
    intro x hx
    simp only [base5ZeroOneTwo, Finset.mem_singleton] at hx
    subst hx; simp [base5Shift]
  | succ t ih =>
    intro x hx
    obtain ⟨u, hu, rfl | rfl | rfl⟩ := mem_base5ZeroOneTwo_succ.mp hx <;>
      · have := ih u hu; simp only [base5Shift]; omega

private theorem base5ZeroOneTwo_no_4ap_eq (t : ℕ) :
    ∀ a b c d, a ∈ base5ZeroOneTwo t → b ∈ base5ZeroOneTwo t →
      c ∈ base5ZeroOneTwo t → d ∈ base5ZeroOneTwo t →
      a + c = 2 * b → b + d = 2 * c → a = b ∧ b = c ∧ c = d := by
  induction t with
  | zero =>
    intro a b c d ha hb hc hd _ _
    simp only [base5ZeroOneTwo, Finset.mem_singleton] at ha hb hc hd
    omega
  | succ t ih =>
    intro a b c d ha hb hc hd h1 h2
    obtain ⟨a', ha', ha_eq⟩ := mem_base5ZeroOneTwo_succ.mp ha
    obtain ⟨b', hb', hb_eq⟩ := mem_base5ZeroOneTwo_succ.mp hb
    obtain ⟨c', hc', hc_eq⟩ := mem_base5ZeroOneTwo_succ.mp hc
    obtain ⟨d', hd', hd_eq⟩ := mem_base5ZeroOneTwo_succ.mp hd
    rcases ha_eq with rfl | rfl | rfl <;>
      rcases hb_eq with rfl | rfl | rfl <;>
      rcases hc_eq with rfl | rfl | rfl <;>
      rcases hd_eq with rfl | rfl | rfl <;>
      try omega
    · have ⟨e1, e2, e3⟩ := ih a' b' c' d' ha' hb' hc' hd' (by omega) (by omega); omega
    · have ⟨e1, e2, e3⟩ := ih a' b' c' d' ha' hb' hc' hd' (by omega) (by omega); omega
    · have ⟨e1, e2, e3⟩ := ih a' b' c' d' ha' hb' hc' hd' (by omega) (by omega); omega

private theorem base5ZeroOneTwo_cover (t : ℕ) :
    ∀ x, x < 5 ^ t → ∃ u ∈ base5ZeroOneTwo t, ∃ v ∈ base5ZeroOneTwo t, ∃ w ∈ base5ZeroOneTwo t,
      u + w = 2 * v ∧ v + x = 2 * w + base5Shift t := by
  induction t with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    exact ⟨0, by simp [base5ZeroOneTwo], 0, by simp [base5ZeroOneTwo],
      0, by simp [base5ZeroOneTwo], rfl, rfl⟩
  | succ t ih =>
    intro x hx
    have hq_lt : x / 5 < 5 ^ t := by rw [pow_succ] at hx; omega
    obtain ⟨u', hu', v', hv', w', hw', hlin1, hlin2⟩ := ih (x / 5) hq_lt
    have hdiv : x = 5 * (x / 5) + x % 5 := (Nat.div_add_mod x 5).symm
    have hmod_lt : x % 5 < 5 := Nat.mod_lt x (by decide)
    have h5 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases h5 with hr | hr | hr | hr | hr
    · exact ⟨5 * u' + 2, mem_base5ZeroOneTwo_succ.mpr ⟨u', hu', Or.inr (Or.inr rfl)⟩,
        5 * v' + 1, mem_base5ZeroOneTwo_succ.mpr ⟨v', hv', Or.inr (Or.inl rfl)⟩,
        5 * w', mem_base5ZeroOneTwo_succ.mpr ⟨w', hw', Or.inl rfl⟩,
        by omega, by simp only [base5Shift]; omega⟩
    · exact ⟨5 * u', mem_base5ZeroOneTwo_succ.mpr ⟨u', hu', Or.inl rfl⟩,
        5 * v', mem_base5ZeroOneTwo_succ.mpr ⟨v', hv', Or.inl rfl⟩,
        5 * w', mem_base5ZeroOneTwo_succ.mpr ⟨w', hw', Or.inl rfl⟩,
        by omega, by simp only [base5Shift]; omega⟩
    · exact ⟨5 * u' + 1, mem_base5ZeroOneTwo_succ.mpr ⟨u', hu', Or.inr (Or.inl rfl)⟩,
        5 * v' + 1, mem_base5ZeroOneTwo_succ.mpr ⟨v', hv', Or.inr (Or.inl rfl)⟩,
        5 * w' + 1, mem_base5ZeroOneTwo_succ.mpr ⟨w', hw', Or.inr (Or.inl rfl)⟩,
        by omega, by simp only [base5Shift]; omega⟩
    · exact ⟨5 * u' + 2, mem_base5ZeroOneTwo_succ.mpr ⟨u', hu', Or.inr (Or.inr rfl)⟩,
        5 * v' + 2, mem_base5ZeroOneTwo_succ.mpr ⟨v', hv', Or.inr (Or.inr rfl)⟩,
        5 * w' + 2, mem_base5ZeroOneTwo_succ.mpr ⟨w', hw', Or.inr (Or.inr rfl)⟩,
        by omega, by simp only [base5Shift]; omega⟩
    · exact ⟨5 * u', mem_base5ZeroOneTwo_succ.mpr ⟨u', hu', Or.inl rfl⟩,
        5 * v' + 1, mem_base5ZeroOneTwo_succ.mpr ⟨v', hv', Or.inr (Or.inl rfl)⟩,
        5 * w' + 2, mem_base5ZeroOneTwo_succ.mpr ⟨w', hw', Or.inr (Or.inr rfl)⟩,
        by omega, by simp only [base5Shift]; omega⟩

private theorem not_apFree4_insert_of_eq {A : Finset ℕ} {x u v w : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hxnot : x ∉ A)
    (h1 : u + w = 2 * v) (h2 : v + x = 2 * w) :
    ¬ APFreeFinset 4 (insert x A) := by
  intro hfree
  have hvw : v ≠ w := by
    intro h; subst h
    have hxw : x = v := by omega
    exact hxnot (hxw ▸ hv)
  by_cases hlt : v < w
  · refine hfree u (w - v) (by omega) fun i hi => ?_
    match i with
    | 0 => exact Finset.mem_insert_of_mem (by simpa using hu)
    | 1 =>
      have : u + 1 * (w - v) = v := by omega
      rw [this]; exact Finset.mem_insert_of_mem hv
    | 2 =>
      have : u + 2 * (w - v) = w := by omega
      rw [this]; exact Finset.mem_insert_of_mem hw
    | 3 =>
      have : u + 3 * (w - v) = x := by omega
      rw [this]; exact Finset.mem_insert_self x A
    | _ + 4 => omega
  · refine hfree x (v - w) (by omega) fun i hi => ?_
    match i with
    | 0 =>
      have : x + 0 * (v - w) = x := by omega
      rw [this]; exact Finset.mem_insert_self x A
    | 1 =>
      have : x + 1 * (v - w) = w := by omega
      rw [this]; exact Finset.mem_insert_of_mem hw
    | 2 =>
      have : x + 2 * (v - w) = v := by omega
      rw [this]; exact Finset.mem_insert_of_mem hv
    | 3 =>
      have : x + 3 * (v - w) = u := by omega
      rw [this]; exact Finset.mem_insert_of_mem hu
    | _ + 4 => omega

/-- Shifted base-5 `{0, 1, 2}` Cantor set `C_t^(4) + s_5(t)` of size `3^t` inside `[0, 5^t)`. -/
def base5Sat4 (t : ℕ) : Finset ℕ :=
  (base5ZeroOneTwo t).image (fun u => u + base5Shift t)

theorem base5Sat4_card (t : ℕ) : (base5Sat4 t).card = 3 ^ t := by
  unfold base5Sat4
  rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), base5ZeroOneTwo_card]

theorem base5Sat4_isMaximal (t : ℕ) : IsMaximalAPFree 4 (5 ^ t) (base5Sat4 t) := by
  let s := base5Shift t
  have hpow := four_mul_base5Shift t
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have hle := base5ZeroOneTwo_le t u hu
    exact Finset.mem_range.mpr (by omega)
  · intro a d hd hall
    obtain ⟨u0, hu0, heq0⟩ := Finset.mem_image.mp (hall 0 (by omega))
    obtain ⟨u1, hu1, heq1⟩ := Finset.mem_image.mp (hall 1 (by omega))
    obtain ⟨u2, hu2, heq2⟩ := Finset.mem_image.mp (hall 2 (by omega))
    obtain ⟨u3, hu3, heq3⟩ := Finset.mem_image.mp (hall 3 (by omega))
    have ⟨h01, _, _⟩ :=
      base5ZeroOneTwo_no_4ap_eq t u0 u1 u2 u3 hu0 hu1 hu2 hu3 (by omega) (by omega)
    omega
  · intro x hxN hxnot
    have hxlt : x < 5 ^ t := Finset.mem_range.mp hxN
    obtain ⟨u, hu, v, hv, w, hw, hlin1, hlin2⟩ := base5ZeroOneTwo_cover t x hxlt
    have hmu : u + s ∈ base5Sat4 t := Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hmv : v + s ∈ base5Sat4 t := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hmw : w + s ∈ base5Sat4 t := Finset.mem_image.mpr ⟨w, hw, rfl⟩
    exact not_apFree4_insert_of_eq hmu hmv hmw hxnot (by omega) (by omega)

/-- **P1 Theorem 5.17(b), power-of-five upper bound:** for every `t`, `s_4(5^t) ≤ 3^t`. -/
theorem sat4_pow5_upper (t : ℕ) : satNum 4 (5 ^ t) ≤ 3 ^ t :=
  (satNum_le_of_maximal (base5Sat4_isMaximal t)).trans_eq (base5Sat4_card t)

/-- **P1 Theorem 5.17(b) (full `k = 4` saturation sandwich):**
every maximal 4-AP-free `A ⊆ [0, N)` satisfies `N ≤ |A|^2` (hence `sqrt N ≤ s_4(N)` for `N ≥ 1`),
and `s_4(5^t) ≤ 3^t` for every `t`. -/
theorem thm5_17_b_k4 :
    (∀ N : ℕ, ∀ A : Finset ℕ, IsMaximalAPFree 4 N A → N ≤ A.card ^ 2) ∧
    (∀ N : ℕ, 1 ≤ N → Real.sqrt (N : ℝ) ≤ (satNum 4 N : ℝ)) ∧
    (∀ t : ℕ, satNum 4 (5 ^ t) ≤ 3 ^ t) :=
  ⟨fun _ _ hmax => sat4_quad_lower hmax, fun _ hN => sat4_real_lower hN, sat4_pow5_upper⟩

end GrokSaturation

#print axioms GrokSaturation.exists_maximalAPFree
#print axioms GrokSaturation.sat3_quad_lower
#print axioms GrokSaturation.satNum3_quad_lower
#print axioms GrokSaturation.sat3_real_lower_sharp
#print axioms GrokSaturation.sat3_real_lower
#print axioms GrokSaturation.sat3_liminf_lower
#print axioms GrokSaturation.sat3_pow4_upper
#print axioms GrokSaturation.sat3_all_N_sq_upper
#print axioms GrokSaturation.sat3_all_N_upper
#print axioms GrokSaturation.erratum_E21
#print axioms GrokSaturation.thm5_17_a_asymptotic
#print axioms GrokSaturation.sat4_quad_lower
#print axioms GrokSaturation.sat4_real_lower
#print axioms GrokSaturation.sat4_pow5_upper
#print axioms GrokSaturation.thm5_17_b_k4
