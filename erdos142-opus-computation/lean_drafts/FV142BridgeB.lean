/-
AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, formal-variants researcher FV), 2026-11-30 PT.

FV142BridgeB.lean : bridge (b) of note 25 (E142-SP-02).

  OpenAI `QuantitativeDensityBound.logarithmic` at B = 2
    ⇒  formal-conjectures `erdos_142.variants.lower` (r_k(N) = o(N / log N) for k > 1),
  through the identification `maxCard k N = extremalNumber k N` for k ≥ 2.

Copied definitions (both sources Apache-2.0; bodies verbatim, namespaces changed):
* `IsAPOfLengthWith`, `IsAPOfLength`, `IsAPOfLengthFree`, `maxCard`:
  google-deepmind/formal-conjectures @ d0fda0934a9d758a213534fe0c14936c4386f777,
  FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean (there in namespace `Set`,
  `Set.IsAPOfLengthFree`).
* `HasAP`, `APFree`, `extremalNumber`, `QuantitativeDensityBound`, `QuantitativeDensityTheorem`:
  openai/math @ 3344da59991ed94f9ba711217b29c1d760badfa6,
  lean/OAI/Combinatorics/Progressions/Model.lean (there in namespace `OAI.Erdos3`).
* `LogarithmicBound k B` is the conclusion of OpenAI's
  `OAI.Erdos3.QuantitativeDensityBound.logarithmic` (same commit,
  lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean, line 53),
  written as a stand-alone proposition.

Unproved steps would be marked `sorry`; this file has none. OpenAI's own lemma
`QuantitativeDensityBound.logarithmic` lives in a different toolchain (Lean v4.34.1 / Mathlib
d13f23b), so its statement is re-derived here (step 3b) rather than imported; this file targets
Lean v4.33.1 / Mathlib 0df444a. `OAI.QuantitativeDensityTheorem` enters only as a hypothesis.
No `axiom`, `native_decide` or `implemented_by` is used.
-/
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology Asymptotics

namespace FV142B

/-! ## formal-conjectures definitions (verbatim bodies) -/

section FC

variable {α : Type*} [AddCommMonoid α]

def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, IsAPOfLengthWith s l a d

def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1

end FC

noncomputable def maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : IsAPOfLengthFree (S : Set ℕ) k)}

/-! ## OpenAI definitions (verbatim bodies) -/

namespace OAI

def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k

noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup
    Finset.card

def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

def QuantitativeDensityTheorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k

end OAI

/-- The conclusion of OpenAI's `QuantitativeDensityBound.logarithmic` at exponent `B`:
`r_k(N) ≤ C N / (log N)^B` for all `N ≥ 3`, with `C > 0`. -/
def LogarithmicBound (k : ℕ) (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → (OAI.extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B

/-! ## Step 1. The two AP notions agree for k ≥ 2 -/

/-- An OpenAI-style progression `a, a+d, …, a+(k-1)d` with `d > 0` is a formal-conjectures
progression of length `k` (a set of exactly `k` elements). -/
theorem fc_isAPOfLength_of_pos {a d k : ℕ} (hd : 0 < d) :
    IsAPOfLength ({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} : Set ℕ) (k : ℕ∞) := by
  classical
  refine ⟨a, d, ?_, rfl⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n h
    have h' : m * d = n * d := by simp only at h; omega
    exact Nat.eq_of_mul_eq_mul_right hd h'
  have hset : ({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} : Set ℕ) =
      (((Finset.range k).image (fun n : ℕ => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [smul_eq_mul]
  rw [hset, ← Set.encard, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- formal-conjectures freeness implies OpenAI freeness when `k ≥ 2`. -/
theorem apFree_of_isAPOfLengthFree {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ}
    (hS : IsAPOfLengthFree S k) : OAI.APFree S k := by
  rintro ⟨a, d, hd, hall⟩
  have hsub : ({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} : Set ℕ) ⊆ S := by
    rintro x ⟨n, hn, rfl⟩
    rw [smul_eq_mul]
    exact hall n (by exact_mod_cast hn)
  have h1 : ((k : ℕ) : ℕ∞) ≤ 1 := hS _ hsub (fc_isAPOfLength_of_pos hd)
  have h2 : k ≤ 1 := by exact_mod_cast h1
  omega

/-- OpenAI freeness implies formal-conjectures freeness when `k ≥ 2`
(a formal-conjectures progression of length `k ≥ 2` has `k` distinct terms, so `d ≠ 0`). -/
theorem isAPOfLengthFree_of_apFree {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ}
    (hS : OAI.APFree S k) : IsAPOfLengthFree S k := by
  rintro t hts ⟨a, d, hcard, heq⟩
  exfalso
  have hd : d ≠ 0 := by
    rintro rfl
    have hsub : t ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, -, rfl⟩
      simp
    have h1 : t.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
    have h2 : ((k : ℕ) : ℕ∞) ≤ 1 := by
      rw [← hcard]
      exact h1
    have h3 : k ≤ 1 := by exact_mod_cast h2
    omega
  apply hS
  refine ⟨a, d, Nat.pos_of_ne_zero hd, fun i hi => hts ?_⟩
  rw [heq]
  exact ⟨i, by exact_mod_cast hi, by rw [smul_eq_mul]⟩

theorem maxCard_bddAbove (k N : ℕ) :
    BddAbove {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : IsAPOfLengthFree (S : Set ℕ) (k : ℕ∞)), S.card = x} :=
  ⟨N, by
    rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS⟩

/-- `maxCard k N = extremalNumber k N` for `k ≥ 2` (they differ at `k ∈ {0, 1}`:
`maxCard` gives `N`, `extremalNumber` gives `0`). -/
theorem maxCard_eq_extremalNumber {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    maxCard k N = OAI.extremalNumber k N := by
  classical
  apply le_antisymm
  · apply csSup_le'
    rintro x ⟨S, hS, hf, rfl⟩
    unfold OAI.extremalNumber
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hS, apFree_of_isAPOfLengthFree hk hf⟩
  · unfold OAI.extremalNumber
    apply Finset.sup_le
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact le_csSup (maxCard_bddAbove k N) ⟨S, hS.1, isAPOfLengthFree_of_apFree hk hS.2, rfl⟩

/-! ## Step 2. The case k = 2 -/

theorem extremalNumber_two_le_one (N : ℕ) : OAI.extremalNumber 2 N ≤ 1 := by
  classical
  unfold OAI.extremalNumber
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter] at hS
  by_contra hle
  have hlt : 1 < S.card := Nat.lt_of_not_le hle
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  apply hS.2
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨a, b - a, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using ha
    · rw [show a + 1 * (b - a) = b by omega]
      exact hb
  · refine ⟨b, a - b, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using hb
    · rw [show b + 1 * (a - b) = a by omega]
      exact ha

/-- For `k = 2` the logarithmic bound holds outright with `B = 2`, `C = 4`,
because `r_2 ≤ 1` and `(log N)^2 ≤ 4 N`. -/
theorem logarithmicBound_two_two : LogarithmicBound 2 2 := by
  refine ⟨4, by norm_num, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogpos : 0 < Real.log N := Real.log_pos hN1
  have hsq : Real.log N ≤ 2 * Real.sqrt N := by
    have h1 : Real.log (Real.sqrt N) ≤ Real.sqrt N - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hNpos)
    rw [Real.log_sqrt hNpos.le] at h1
    linarith
  have hext : (OAI.extremalNumber 2 N : ℝ) ≤ 1 := by exact_mod_cast extremalNumber_two_le_one N
  have hsqrt : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  rw [Real.rpow_two, le_div_iff₀ (by positivity)]
  calc (OAI.extremalNumber 2 N : ℝ) * Real.log N ^ 2 ≤ 1 * Real.log N ^ 2 :=
        mul_le_mul_of_nonneg_right hext (by positivity)
    _ ≤ (2 * Real.sqrt N) ^ 2 := by
        rw [one_mul]
        exact pow_le_pow_left₀ hlogpos.le hsq 2
    _ = 4 * N := by rw [mul_pow, hsqrt]; norm_num

/-! ## Step 3. Analysis: a logarithmic bound with B = 2 gives o(N / log N) -/

theorem isLittleO_of_logarithmicBound_two {k : ℕ} (h : LogarithmicBound k 2) :
    (fun N => (OAI.extremalNumber k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  obtain ⟨C, hC, hb⟩ := h
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (C / ε), hlog.eventually_gt_atTop 0,
    eventually_ge_atTop 3] with N hN hpos hN3
  have hNpos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith
  have hCe : C ≤ ε * Real.log N := by
    have := (div_le_iff₀ hε).mp hN
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (OAI.extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ (2 : ℝ) := hb N hN3
    _ = (C / Real.log N) * (N / Real.log N) := by
        rw [Real.rpow_two, sq, div_mul_div_comm]
    _ ≤ ε * (N / Real.log N) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ hpos]
        exact hCe

/-! ## Step 4. The bridge -/

/-- **Bridge (b).** If OpenAI's logarithmic bound holds at `B = 2` for every `k ≥ 3`, then
formal-conjectures' `erdos_142.variants.lower` holds: for every `k > 1`,
`r_k(N) = o(N / log N)` with `r_k = maxCard k`. -/
theorem variants_lower_of_logarithmic (hlog : ∀ k : ℕ, 3 ≤ k → LogarithmicBound k 2)
    (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  have hL : LogarithmicBound k 2 := by
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · have hk2 : k = 2 := by omega
      subst hk2
      exact logarithmicBound_two_two
    · exact hlog k hk3
  refine (isLittleO_of_logarithmicBound_two hL).congr_left ?_
  intro N
  rw [maxCard_eq_extremalNumber (by omega)]

theorem extremalNumber_le (k N : ℕ) : OAI.extremalNumber k N ≤ N := by
  classical
  unfold OAI.extremalNumber
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  simpa using Finset.card_le_card hS.1

/-- Re-derivation (written here, independently of OpenAI's proof text) of the statement of
OpenAI's `QuantitativeDensityBound.logarithmic`: the (log log N)^(1+η) saving beats every
power of log N. -/
theorem logarithmicBound_of_quantitativeDensityBound {k : ℕ}
    (h : OAI.QuantitativeDensityBound k) {B : ℝ} (hB : 0 < B) : LogarithmicBound k B := by
  obtain ⟨C, c, η, hC, hc, hη, hb⟩ := h
  have hLL : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp hLL
  have hev : ∀ᶠ N : ℕ in atTop, 3 ≤ N →
      (OAI.extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B := by
    filter_upwards [hpow.eventually_ge_atTop (B / c), hLL.eventually_gt_atTop 0] with N h1 h2 hN3
    have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hL : 0 < Real.log N := Real.log_pos hN
    have hBc : B ≤ c * Real.log (Real.log N) ^ η := by
      have := (div_le_iff₀ hc).mp h1
      linarith
    have key : B * Real.log (Real.log N) ≤ c * Real.log (Real.log N) ^ (1 + η) := by
      rw [Real.rpow_add h2, Real.rpow_one]
      have := mul_le_mul_of_nonneg_right hBc h2.le
      linarith
    have hexp : Real.exp (-c * Real.log (Real.log N) ^ (1 + η)) ≤ (Real.log N ^ B)⁻¹ := by
      rw [← Real.rpow_neg hL.le, Real.rpow_def_of_pos hL]
      apply Real.exp_le_exp.mpr
      linarith [key]
    calc (OAI.extremalNumber k N : ℝ)
        ≤ C * N * Real.exp (-c * Real.log (Real.log N) ^ (1 + η)) := hb N hN3
      _ ≤ C * N * (Real.log N ^ B)⁻¹ := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C * N / Real.log N ^ B := by rw [div_eq_mul_inv]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨max C (Real.log (max 3 N₀ : ℕ) ^ B), lt_max_of_lt_left hC, fun N hN3 => ?_⟩
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos hN
  have hden : 0 < Real.log N ^ B := Real.rpow_pos_of_pos hL B
  by_cases hbig : N₀ ≤ N
  · calc (OAI.extremalNumber k N : ℝ) ≤ C * N / Real.log N ^ B := hN₀ N hbig hN3
      _ ≤ max C (Real.log (max 3 N₀ : ℕ) ^ B) * N / Real.log N ^ B := by
          apply div_le_div_of_nonneg_right _ hden.le
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hNM' : N ≤ max 3 N₀ := le_trans (le_of_lt (Nat.lt_of_not_le hbig)) (le_max_right 3 N₀)
    have hNM : (N : ℝ) ≤ ((max 3 N₀ : ℕ) : ℝ) := by exact_mod_cast hNM'
    have hlogle : Real.log N ≤ Real.log ((max 3 N₀ : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hNM
    have hpowle : Real.log N ^ B ≤ Real.log ((max 3 N₀ : ℕ) : ℝ) ^ B :=
      Real.rpow_le_rpow hL.le hlogle hB.le
    have hext : (OAI.extremalNumber k N : ℝ) ≤ N := by exact_mod_cast extremalNumber_le k N
    rw [le_div_iff₀ hden]
    calc (OAI.extremalNumber k N : ℝ) * Real.log N ^ B ≤ N * Real.log N ^ B :=
          mul_le_mul_of_nonneg_right hext hden.le
      _ ≤ N * max C (Real.log ((max 3 N₀ : ℕ) : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_left (hpowle.trans (le_max_right _ _)) (by positivity)
      _ = max C (Real.log ((max 3 N₀ : ℕ) : ℝ) ^ B) * N := by ring

/-- The full chain, conditional only on OpenAI's `QuantitativeDensityTheorem` (taken as a
hypothesis, not as an axiom). -/
theorem variants_lower_of_quantitativeDensityTheorem (h : OAI.QuantitativeDensityTheorem)
    (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) :=
  variants_lower_of_logarithmic
    (fun j hj => logarithmicBound_of_quantitativeDensityBound (h j hj) (by norm_num)) k hk

/-! ## Step 5. Convention witnesses (r_1) and necessity of `1 < k` -/

theorem maxCard_le (k N : ℕ) : maxCard k N ≤ N :=
  csSup_le' (by
    rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS)

/-- formal-conjectures convention: `r_1(N) = N` (every set is "free" of 1-term progressions). -/
theorem maxCard_one (N : ℕ) : maxCard 1 N = N := by
  apply le_antisymm (maxCard_le 1 N)
  have hfree : IsAPOfLengthFree ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) ((1 : ℕ) : ℕ∞) :=
    fun _ _ _ => by simp
  have h := le_csSup (maxCard_bddAbove 1 N) ⟨Finset.Icc 1 N, Finset.Subset.refl _, hfree, rfl⟩
  have hc : (Finset.Icc 1 N).card = N := by simp
  rw [hc] at h
  exact h

/-- OpenAI convention: `extremalNumber 1 N = 0` (only the empty set has no 1-term progression). -/
theorem extremalNumber_one (N : ℕ) : OAI.extremalNumber 1 N = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold OAI.extremalNumber
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter] at hS
  by_contra hle
  have hpos : 0 < S.card := Nat.pos_of_ne_zero (fun h0 => hle (le_of_eq h0))
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact hS.2 ⟨a, 1, Nat.one_pos, fun i hi => by
    have : i = 0 := by omega
    subst this
    simpa using ha⟩

/-- The two conventions really disagree at `k = 1` once `N ≥ 1` (issue #8176 asserts the
OpenAI value `r_1 = 0`; formal-conjectures proves `maxCard_one N = N`). -/
theorem conventions_disagree_at_one (N : ℕ) (hN : 1 ≤ N) :
    maxCard 1 N ≠ OAI.extremalNumber 1 N := by
  rw [maxCard_one, extremalNumber_one]
  omega

end FV142B

#print axioms FV142B.fc_isAPOfLength_of_pos
#print axioms FV142B.maxCard_eq_extremalNumber
#print axioms FV142B.extremalNumber_two_le_one
#print axioms FV142B.logarithmicBound_two_two
#print axioms FV142B.isLittleO_of_logarithmicBound_two
#print axioms FV142B.variants_lower_of_logarithmic
#print axioms FV142B.logarithmicBound_of_quantitativeDensityBound
#print axioms FV142B.variants_lower_of_quantitativeDensityTheorem
#print axioms FV142B.maxCard_one
#print axioms FV142B.extremalNumber_one
#print axioms FV142B.conventions_disagree_at_one
