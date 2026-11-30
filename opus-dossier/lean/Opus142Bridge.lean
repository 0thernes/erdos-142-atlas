/-
Opus dossier — Erdős #142 CONDITIONAL BRIDGE (kernel-checked).

Statement proved: formal-conjectures' `erdos_142.variants.lower`, i.e.
  `(fun N => (maxCard k N : ℝ)) =o[atTop] (fun N => N / log N)` for every `k > 1`,
CONDITIONAL on the hypothesis `OAI.QuantitativeDensityTheorem` (the statement of OpenAI's
formal theorem, taken here as an explicit hypothesis, NOT as an axiom and NOT re-proved).

Provenance of copied definitions (both Apache-2.0):
* `IsAPOfLengthWith`, `IsAPOfLength`, `IsAPOfLengthFree`, `maxCard` are copied verbatim from
  google-deepmind/formal-conjectures, file
  `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`, commit
  b33be91e8e889f85f7de0506442871927212ab35, placed in namespace `Opus142B`.
* `HasAP`, `APFree`, `extremalNumber`, `QuantitativeDensityBound`,
  `QuantitativeDensityTheorem` are copied verbatim from openai/math `Model.lean`
  (dependency of `Results/Basic.lean`), commit 3344da59991ed94f9ba711217b29c1d760badfa6,
  placed in namespace `Opus142B.OAI`.

Verification boundary (honest labels):
* kernel-checked here: the implication `OAI.QuantitativeDensityTheorem → variants.lower`
  (for all `k > 1`); the unconditional `k = 2` case; the comparison
  `maxCard k N ≤ extremalNumber k N` for `k ≥ 2`; the adversarial fact that `k = 1` fails.
* NOT checked here: `OAI.QuantitativeDensityTheorem` itself. Whether OpenAI's repository
  proves it sorry-free is a claim about that repository (label: reported), not about this file.
  The bridge only shows that IF that statement holds THEN formal-conjectures'
  `erdos_142.variants.lower` holds, after identifying the two independent AP-freeness notions.
* `variants.lower` is NOT the main (open) Erdős #142 asymptotic; it is a much weaker variant.

AI-assistance disclosure: drafted by an AI agent (Antigravity subagent); checked by the Lean
kernel (Lean v4.33.1 + Mathlib from the formal-conjectures project). No `sorry`, `admit`,
`native_decide`, or custom `axiom`. See `#print axioms` at the end and `bridge_output.txt`.
-/
import Mathlib

open Asymptotics Filter Topology

namespace Opus142B

/-! ## formal-conjectures definitions (verbatim, Apache-2.0) -/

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

/-! ## OpenAI definitions (verbatim, Apache-2.0) -/

namespace OAI

def HasAP (A : Set ℕ) (k : ℕ) : Prop := ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A
def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k
noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup Finset.card
def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))
def QuantitativeDensityTheorem : Prop := ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k

end OAI

/-! ## Step 1: an OpenAI-style AP is a formal-conjectures AP of length `k` -/

theorem isAPOfLength_range (a d k : ℕ) (hd : 0 < d) :
    IsAPOfLength ({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} : Set ℕ) (k : ℕ∞) := by
  classical
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n hmn
    have h' : m * d = n * d := by simp only at hmn; omega
    exact Nat.eq_of_mul_eq_mul_right hd h'
  have hset : ({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} : Set ℕ) =
      (((Finset.range k).image (fun n : ℕ => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [smul_eq_mul]
  refine ⟨a, d, ?_, rfl⟩
  rw [hset, ← Set.encard, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ hinj, Finset.card_range]

/-! ## Step 2: formal-conjectures-free ⇒ OpenAI-free (for `k ≥ 2`), hence `maxCard ≤ extremalNumber` -/

theorem apFree_of_free {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (hS : IsAPOfLengthFree S k) :
    OAI.APFree S k := by
  rintro ⟨a, d, hd, hall⟩
  have hsub : ({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} : Set ℕ) ⊆ S := by
    rintro x ⟨n, hn, rfl⟩
    rw [smul_eq_mul]
    exact hall n (by exact_mod_cast hn)
  have h1 := hS _ hsub (isAPOfLength_range a d k hd)
  have h2 : k ≤ 1 := by exact_mod_cast h1
  omega

theorem maxCard_le_extremalNumber {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    maxCard k N ≤ OAI.extremalNumber k N := by
  classical
  apply csSup_le'
  rintro x ⟨S, hS, hf, rfl⟩
  unfold OAI.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hS, apFree_of_free hk hf⟩

/-! ## Step 3: the `k = 2` case is trivial: `maxCard 2 N ≤ 1` -/

theorem maxCard_two_le_one (N : ℕ) : maxCard 2 N ≤ 1 := by
  apply csSup_le'
  rintro x ⟨S, -, hf, rfl⟩
  have hap := apFree_of_free (le_refl 2) hf
  by_contra hlt
  have hlt' : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt'
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact hap ⟨a, b - a, by omega, fun i hi => by
      interval_cases i
      · simpa using ha
      · rw [show a + 1 * (b - a) = b by omega]; exact hb⟩
  · exact hap ⟨b, a - b, by omega, fun i hi => by
      interval_cases i
      · simpa using hb
      · rw [show b + 1 * (a - b) = a by omega]; exact ha⟩

/-! ## Step 4: analysis — OpenAI's bound is `o(N / log N)` -/

theorem tendsto_sub_mul_rpow_atBot {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun x : ℝ => x - c * x ^ (1 + η)) atTop atBot := by
  have h1 : Tendsto (fun x : ℝ => c * x ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).const_mul_atTop hc
  have h2 : ∀ᶠ x : ℝ in atTop, x - c * x ^ (1 + η) ≤ -x := by
    filter_upwards [h1.eventually_ge_atTop 2, eventually_gt_atTop 0] with x hx hx0
    rw [Real.rpow_add hx0, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hx hx0.le]
  exact tendsto_atBot_mono' atTop h2 tendsto_neg_atTop_atBot

theorem tendsto_loglog : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_log_mul_exp (C c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun N : ℕ => C * Real.log N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)))
      atTop (𝓝 0) := by
  have h := (tendsto_sub_mul_rpow_atBot hc hη).comp tendsto_loglog
  have h2 := (Real.tendsto_exp_atBot.comp h).const_mul C
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos hN'
  show C * Real.exp (Real.log (Real.log N) - c * Real.log (Real.log N) ^ (1 + η)) = _
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlog, neg_mul]
  ring

theorem openai_bound_isLittleO (C c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    (fun N : ℕ => C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))) =o[atTop]
      (fun N : ℕ => (N : ℝ) / Real.log N) := by
  rw [isLittleO_iff_tendsto']
  · refine (tendsto_log_mul_exp C c η hc hη).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    rw [div_div_eq_mul_div, eq_div_iff (ne_of_gt hN0)]
    ring
  · filter_upwards [eventually_ge_atTop 2] with N hN h0
    exfalso
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hlog : 0 < Real.log N := Real.log_pos hN'
    have : (0 : ℝ) < N / Real.log N := div_pos (by linarith) hlog
    linarith

theorem one_isLittleO : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  rw [isLittleO_iff_tendsto']
  · have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards with N
    simp
  · filter_upwards [eventually_ge_atTop 2] with N hN h0
    exfalso
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hlog : 0 < Real.log N := Real.log_pos hN'
    have : (0 : ℝ) < N / Real.log N := div_pos (by linarith) hlog
    linarith

theorem maxCard_two_isLittleO :
    (fun N => (maxCard 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  refine IsBigO.trans_isLittleO ?_ one_isLittleO
  refine IsBigO.of_bound 1 ?_
  filter_upwards with N
  rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast maxCard_two_le_one N

/-! ## Step 5: the bridge -/

/-- **Conditional bridge.** OpenAI's formal `QuantitativeDensityTheorem` (as a hypothesis)
implies formal-conjectures' `erdos_142.variants.lower` for every `k > 1`. -/
theorem bridge_variants_lower (h : OAI.QuantitativeDensityTheorem) (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[Filter.atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
  · exact maxCard_two_isLittleO
  · obtain ⟨C, c, η, -, hc, hη, hb⟩ := h k hk3
    refine IsBigO.trans_isLittleO ?_ (openai_bound_isLittleO C c η hc hη)
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (maxCard k N : ℝ) ≤ OAI.extremalNumber k N := by
          exact_mod_cast maxCard_le_extremalNumber (by omega) N
      _ ≤ _ := hb N hN
      _ ≤ _ := le_abs_self _

/-! ## Adversarial check: the hypothesis `1 < k` is necessary -/

theorem maxCard_le (k N : ℕ) : maxCard k N ≤ N :=
  csSup_le' (by
    rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS)

theorem maxCard_bdd (k N : ℕ) :
    BddAbove {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : IsAPOfLengthFree (S : Set ℕ) k), S.card = x} :=
  ⟨N, by
    rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS⟩

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : IsAPOfLengthFree (S : Set ℕ) k) : S.card ≤ maxCard k N :=
  le_csSup (maxCard_bdd k N) ⟨S, hS, hf, rfl⟩

/-- For `k = 1` every set is "AP-free" upstream, so `maxCard 1 N = N`. -/
theorem maxCard_one (N : ℕ) : maxCard 1 N = N := by
  apply le_antisymm (maxCard_le 1 N)
  have hfree : IsAPOfLengthFree ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) ((1 : ℕ) : ℕ∞) :=
    fun _ _ _ => by simp
  have := card_le_maxCard (Finset.Subset.refl (Finset.Icc 1 N)) hfree
  simpa using this

/-- The bridge statement is FALSE at `k = 1`: `maxCard 1 N = N` is not `o(N / log N)`. -/
theorem not_maxCard_one_isLittleO :
    ¬ (fun N => (maxCard 1 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  intro h
  have h1 := h.tendsto_div_nhds_zero
  have h2 : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun N : ℕ => (maxCard 1 N : ℝ) / ((N : ℝ) / Real.log N)) atTop atTop := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    rw [maxCard_one, div_div_eq_mul_div, eq_div_iff (ne_of_gt (by linarith))]
    ring
  exact not_tendsto_nhds_of_tendsto_atTop h3 0 h1

end Opus142B

#print axioms Opus142B.isAPOfLength_range
#print axioms Opus142B.apFree_of_free
#print axioms Opus142B.maxCard_le_extremalNumber
#print axioms Opus142B.maxCard_two_le_one
#print axioms Opus142B.openai_bound_isLittleO
#print axioms Opus142B.maxCard_two_isLittleO
#print axioms Opus142B.bridge_variants_lower
#print axioms Opus142B.maxCard_one
#print axioms Opus142B.not_maxCard_one_isLittleO
