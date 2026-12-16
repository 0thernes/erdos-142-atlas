import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import RowMemoryBehrend.Defs

/-!
# Green–Wolf / Behrend Dilation Transfer & Odd-Modulus Transfer (`RowMemoryBehrend.LatticeBridge`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Transfers any `IsLatticeBlock c T f` (`c ≥ 1`, `volume T ≥ v > 0`) in `[0, 1)^ι` to:
1. Verbatim Mathlib `rothNumberNat N ≥ N * 2 ^ (-C * √(log₂ N))` for every
   `C > 2 * √((2 / |ι|) * log₂(1 / v))` and all sufficiently large `N`;
2. Verbatim `A ⊆ Finset.Icc 1 N` with Mathlib `ThreeAPFree (A : Set ℕ)`;
3. Natural-logarithm form `rothNumberNat N ≥ N * Real.exp (-Ce * √(Real.log N))`;
4. Odd-modulus exponential rate `(r * m)^n` in `(ZMod m)^n` whenever `Nat.Coprime c m`
   (in particular for all odd `m ≥ 3` when `c = 2^d`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open MeasureTheory Set Finset Filter

/-- The 1D digit lemma: if `t / q^(r+1)` is within `1/q` of an integer for all `r < n`, then
`q^n ∣ t`. -/
private theorem pow_dvd_of_close (q : ℕ) (hq : 0 < q) (t : ℤ) :
    ∀ n : ℕ, (∀ r < n, ∃ M : ℤ, |(t : ℝ) / (q : ℝ) ^ (r + 1) - M| < 1 / q) → (q : ℤ) ^ n ∣ t
  | 0, _ => by simp
  | n + 1, h => by
    obtain ⟨s, rfl⟩ := pow_dvd_of_close q hq t n fun r hr => h r (Nat.lt_succ_of_lt hr)
    obtain ⟨M, hM⟩ := h n (Nat.lt_succ_self n)
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : (((q : ℤ) ^ n * s : ℤ) : ℝ) / (q : ℝ) ^ (n + 1) = s / q := by
      push_cast; field_simp; ring
    rw [h1] at hM
    have h2 : |(s : ℝ) - M * q| < 1 := by
      have e : (s : ℝ) - M * q = (s / q - M) * q := by field_simp
      rw [e, abs_mul, abs_of_pos hq']
      calc |(s : ℝ) / q - M| * q < 1 / q * q := mul_lt_mul_of_pos_right hM hq'
        _ = 1 := by field_simp
    have h3 : s - M * q = 0 := by
      have : |s - M * q| < 1 := by exact_mod_cast h2
      exact Int.abs_lt_one_iff.mp this
    have h4 : s = M * q := by linarith
    rw [h4, pow_succ]
    exact ⟨M, by ring⟩

private theorem measurePreserving_fract_add_aux {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    MeasurePreserving (fun u : ℝ => Int.fract (u + c))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hmeas : Measurable fun u : ℝ => Int.fract (u + c) :=
    measurable_fract.comp (measurable_id.add_const c)
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hset : (fun u : ℝ => Int.fract (u + c)) ⁻¹' s ∩ Ico 0 1 =
      (fun u => u + c) ⁻¹' (s ∩ Ico c 1) ∪ (fun u => u + (c - 1)) ⁻¹' (s ∩ Ico 0 c) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨hu, h0, h1⟩
      by_cases h : u + c < 1
      · left
        have e : Int.fract (u + c) = u + c := Int.fract_eq_self.mpr ⟨by linarith, h⟩
        rw [e] at hu
        exact ⟨hu, by linarith, h⟩
      · right
        have e : Int.fract (u + c) = u + (c - 1) := by
          rw [Int.fract_eq_iff]
          exact ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
        rw [e] at hu
        exact ⟨hu, by linarith, by linarith⟩
    · rintro (⟨hu, h0, h1⟩ | ⟨hu, h0, h1⟩)
      · have e : Int.fract (u + c) = u + c := Int.fract_eq_self.mpr ⟨by linarith, h1⟩
        rw [e]; exact ⟨hu, by linarith, by linarith⟩
      · have e : Int.fract (u + c) = u + (c - 1) := by
          rw [Int.fract_eq_iff]
          exact ⟨h0, by linarith, ⟨1, by push_cast; ring⟩⟩
        rw [e]; exact ⟨hu, by linarith, by linarith⟩
  have hdisj : Disjoint ((fun u : ℝ => u + c) ⁻¹' (s ∩ Ico c 1))
      ((fun u : ℝ => u + (c - 1)) ⁻¹' (s ∩ Ico 0 c)) := by
    rw [Set.disjoint_left]; rintro u ⟨-, -, h1⟩ ⟨-, h0, -⟩; linarith
  have hm2 : MeasurableSet ((fun u : ℝ => u + (c - 1)) ⁻¹' (s ∩ Ico 0 c)) :=
    (measurable_id.add_const _) (hs.inter measurableSet_Ico)
  have hdisj' : Disjoint (s ∩ Ico c 1) (s ∩ Ico 0 c) := by
    rw [Set.disjoint_left]; rintro u ⟨-, h0, -⟩ ⟨-, -, h1⟩; linarith
  rw [hset, measure_union hdisj hm2, measure_preimage_add_right, measure_preimage_add_right,
    ← measure_union hdisj' (hs.inter measurableSet_Ico), ← Set.inter_union_distrib_left,
    Set.union_comm, Set.Ico_union_Ico_eq_Ico hc0 hc1.le]

/-- 1D rotation `u ↦ fract (u + c)` preserves Lebesgue measure on `[0, 1)`. -/
theorem measurePreserving_fract_add (c : ℝ) :
    MeasurePreserving (fun u : ℝ => Int.fract (u + c))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
  have h := measurePreserving_fract_add_aux (Int.fract_nonneg c) (Int.fract_lt_one c)
  have e : (fun u : ℝ => Int.fract (u + c)) = fun u : ℝ => Int.fract (u + Int.fract c) := by
    funext u
    have : u + c = u + Int.fract c + (⌊c⌋ : ℤ) := by have := Int.fract_add_floor c; linarith
    rw [this, Int.fract_add_intCast]
  rw [e]; exact h

theorem measurePreserving_rot {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    MeasurePreserving (rot c) (cubeMeasure ι) (cubeMeasure ι) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := isProb_unitIco
  exact measurePreserving_pi _ _ fun i => measurePreserving_fract_add (c i)

private theorem measurePreserving_Rot {κ ι : Type*} [Fintype κ] [Fintype ι] (c : κ → ι → ℝ) :
    MeasurePreserving (Rot c) (powMeasure κ ι) (powMeasure κ ι) := by
  have : IsProbabilityMeasure (cubeMeasure ι) := isProb_cubeMeasure ι
  exact measurePreserving_pi _ _ fun j => measurePreserving_rot (c j)

private noncomputable def dil (κ ι : Type*) [Fintype κ] [Fintype ι] (q : ℕ) : κ → ι → ℝ :=
  fun j i => 1 / (q : ℝ) ^ ((Fintype.equivFin (κ × ι) (j, i) : ℕ) + 1)

private noncomputable def pt {κ ι : Type*} [Fintype κ] [Fintype ι] (q k : ℕ)
    (a : κ → ι → ℝ) : κ → ι → ℝ :=
  Rot (fun j i => (k : ℝ) * dil κ ι q j i) a

private theorem pt_apply {κ ι : Type*} [Fintype κ] [Fintype ι] (q k : ℕ)
    (a : κ → ι → ℝ) (j : κ) (i : ι) :
    pt q k a j i = a j i + (k : ℝ) * dil κ ι q j i - ⌊a j i + (k : ℝ) * dil κ ι q j i⌋ := rfl

private theorem measurable_pt {κ ι : Type*} [Fintype κ] [Fintype ι] (q k : ℕ) :
    Measurable (pt (κ := κ) (ι := ι) q k) :=
  (measurePreserving_Rot _).measurable

open Classical in
private noncomputable def hits {κ ι : Type*} [Fintype κ] [Fintype ι] (q N : ℕ)
    (S : Set (κ → ι → ℝ)) (a : κ → ι → ℝ) : Finset ℕ :=
  (range N).filter fun k => pt q k a ∈ S

private theorem threeAPFree_hits_lattice {κ ι : Type*} [Fintype κ] [Fintype ι]
    (c q N : ℕ) (hq : 0 < q) (hcop : Nat.Coprime q c)
    (hN : N ≤ q ^ Fintype.card (κ × ι)) (S : Set (κ → ι → ℝ))
    (hclose : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (∀ j i, ∃ e : ℤ, x j i + z j i - 2 * y j i = e) →
      ∀ j i, ∃ M : ℤ, |(c : ℝ) * (x j i - z j i) - M| < 1 / q)
    (a : κ → ι → ℝ) : ThreeAPFreeFin (hits q N S a) := by
  classical
  intro k₁ h₁ k₂ h₂ k₃ h₃ hsum
  rw [hits, Finset.mem_filter, Finset.mem_range] at h₁ h₂ h₃
  have hk : (k₁ : ℝ) + k₃ = 2 * k₂ := by exact_mod_cast hsum
  have hint : ∀ j i, ∃ e : ℤ, pt q k₁ a j i + pt q k₃ a j i - 2 * pt q k₂ a j i = e := by
    intro j i
    refine ⟨-⌊a j i + (k₁ : ℝ) * dil κ ι q j i⌋ - ⌊a j i + (k₃ : ℝ) * dil κ ι q j i⌋
      + 2 * ⌊a j i + (k₂ : ℝ) * dil κ ι q j i⌋, ?_⟩
    rw [pt_apply, pt_apply, pt_apply]; push_cast
    linear_combination (dil κ ι q j i) * hk
  have hcl := hclose _ h₁.2 _ h₂.2 _ h₃.2 hint
  have hdvd' : (q : ℤ) ^ Fintype.card (κ × ι) ∣ ((k₁ : ℤ) - k₃) * (c : ℤ) := by
    apply pow_dvd_of_close q hq
    intro r hr
    obtain ⟨⟨j, i⟩, hji⟩ := (Fintype.equivFin (κ × ι)).surjective ⟨r, hr⟩
    have hr' : ((Fintype.equivFin (κ × ι) (j, i) : ℕ)) = r := by rw [hji]
    obtain ⟨M, hM⟩ := hcl j i
    refine ⟨(c : ℤ) * (⌊a j i + (k₁ : ℝ) * dil κ ι q j i⌋ - ⌊a j i + (k₃ : ℝ) * dil κ ι q j i⌋)
      + M, ?_⟩
    rw [pt_apply, pt_apply] at hM
    have e : ((((k₁ : ℤ) - k₃) * (c : ℤ) : ℤ) : ℝ) / (q : ℝ) ^ (r + 1)
        - (((c : ℤ) * (⌊a j i + (k₁ : ℝ) * dil κ ι q j i⌋ - ⌊a j i + (k₃ : ℝ) * dil κ ι q j i⌋)
          + M : ℤ) : ℝ)
        = (c : ℝ) * (a j i + (k₁ : ℝ) * dil κ ι q j i - ⌊a j i + (k₁ : ℝ) * dil κ ι q j i⌋
          - (a j i + (k₃ : ℝ) * dil κ ι q j i - ⌊a j i + (k₃ : ℝ) * dil κ ι q j i⌋)) - M := by
      have hd : dil κ ι q j i = 1 / (q : ℝ) ^ (r + 1) := by rw [dil, hr']
      rw [hd]; push_cast; ring
    rw [e]; exact hM
  have hco : IsCoprime ((q : ℤ) ^ Fintype.card (κ × ι)) (c : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop).pow_left
  have hdvd : (q : ℤ) ^ Fintype.card (κ × ι) ∣ ((k₁ : ℤ) - k₃) := hco.dvd_of_dvd_mul_right hdvd'
  have hlt : |(k₁ : ℤ) - k₃| < (q : ℤ) ^ Fintype.card (κ × ι) := by
    have hN' : (N : ℤ) ≤ (q : ℤ) ^ Fintype.card (κ × ι) := by exact_mod_cast hN
    have a1 : (k₁ : ℤ) < N := by exact_mod_cast h₁.1
    have a3 : (k₃ : ℤ) < N := by exact_mod_cast h₃.1
    rw [abs_lt]; constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

private theorem card_mul_measure_le_roth_lattice {κ ι : Type*} [Fintype κ] [Fintype ι]
    (c q N : ℕ) (hq : 0 < q) (hcop : Nat.Coprime q c)
    (hN : N ≤ q ^ Fintype.card (κ × ι)) (S : Set (κ → ι → ℝ)) (hS : MeasurableSet S)
    (hclose : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (∀ j i, ∃ e : ℤ, x j i + z j i - 2 * y j i = e) →
      ∀ j i, ∃ M : ℤ, |(c : ℝ) * (x j i - z j i) - M| < 1 / q) :
    (N : ENNReal) * powMeasure κ ι S ≤ (rothNumberNat N : ENNReal) := by
  classical
  have : IsProbabilityMeasure (powMeasure κ ι) := isProb_powMeasure κ ι
  have hcard : ∀ a, ((hits q N S a).card : ENNReal) ≤ (rothNumberNat N : ENNReal) := by
    intro a
    have h := card_le_rothNumberNat (Finset.filter_subset _ _)
      (threeAPFree_hits_lattice c q N hq hcop hN S hclose a)
    exact_mod_cast h
  have hsum : ∀ a, ((hits q N S a).card : ENNReal)
      = ∑ k ∈ range N, (pt q k ⁻¹' S).indicator (1 : (κ → ι → ℝ) → ENNReal) a := by
    intro a
    rw [hits, natCast_card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Set.indicator_apply]
  have hint : ∫⁻ a, ((hits q N S a).card : ENNReal) ∂(powMeasure κ ι)
      = (N : ENNReal) * powMeasure κ ι S := by
    simp_rw [hsum]
    rw [lintegral_finsetSum _ fun k _ => measurable_one.indicator (measurable_pt q k hS)]
    have : ∀ k ∈ range N,
        ∫⁻ a, (pt q k ⁻¹' S).indicator (1 : (κ → ι → ℝ) → ENNReal) a ∂(powMeasure κ ι)
          = powMeasure κ ι S := by
      intro k _
      rw [lintegral_indicator_one (measurable_pt q k hS)]
      exact (measurePreserving_Rot _).measure_preimage hS.nullMeasurableSet
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, nsmul_eq_mul]
  calc (N : ENNReal) * powMeasure κ ι S
      = ∫⁻ a, ((hits q N S a).card : ENNReal) ∂(powMeasure κ ι) := hint.symm
    _ ≤ ∫⁻ _, (rothNumberNat N : ENNReal) ∂(powMeasure κ ι) := lintegral_mono hcard
    _ = (rothNumberNat N : ENNReal) := by rw [lintegral_const, measure_univ, mul_one]

private theorem core_enn_lattice {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : ℕ} {T : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} (hT : IsLatticeBlock c T f)
    {B : ℝ} (hB : ∀ x ∈ T, 0 ≤ f x ∧ f x ≤ B) (q N : ℕ) (hq : 0 < q) (hcop : Nat.Coprime q c)
    (hN : N ≤ q ^ Fintype.card (κ × ι)) :
    (N : ENNReal) * cubeMeasure ι T ^ Fintype.card κ
      ≤ ((⌊2 * (Fintype.card κ : ℝ) * B * (q : ℝ) ^ 2⌋₊ + 1 : ℕ) : ENNReal) * rothNumberNat N := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : (0 : ℝ) < 2 * (q : ℝ) ^ 2 := by positivity
  have hGmeas : Measurable fun x : κ → ι → ℝ => (∑ j, f (x j)) * (2 * (q : ℝ) ^ 2) :=
    (Finset.measurable_sum _ fun j _ => hT.fmeas.comp (measurable_pi_apply j)).mul_const _
  have hTm : MeasurableSet (Set.pi univ fun _ : κ => T) := MeasurableSet.univ_pi fun _ => hT.meas
  let slice : ℕ → Set (κ → ι → ℝ) := fun k => (Set.pi univ fun _ : κ => T) ∩
    (fun x : κ → ι → ℝ => (∑ j, f (x j)) * (2 * (q : ℝ) ^ 2)) ⁻¹' Ico (k : ℝ) (k + 1)
  have hslice_meas : ∀ k, MeasurableSet (slice k) := fun k =>
    hTm.inter (hGmeas measurableSet_Ico)
  have hcover : (Set.pi univ fun _ : κ => T) ⊆
      ⋃ k ∈ Finset.range (⌊2 * (Fintype.card κ : ℝ) * B * (q : ℝ) ^ 2⌋₊ + 1), slice k := by
    intro x hx
    have hx' : ∀ j, x j ∈ T := fun j => hx j (mem_univ j)
    have hF0 : 0 ≤ ∑ j, f (x j) := Finset.sum_nonneg fun j _ => (hB _ (hx' j)).1
    have hFB : ∑ j, f (x j) ≤ Fintype.card κ * B := by
      calc ∑ j, f (x j) ≤ ∑ _j : κ, B := Finset.sum_le_sum fun j _ => (hB _ (hx' j)).2
        _ = Fintype.card κ * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hG0 : 0 ≤ (∑ j, f (x j)) * (2 * (q : ℝ) ^ 2) := mul_nonneg hF0 hc.le
    have hGB : (∑ j, f (x j)) * (2 * (q : ℝ) ^ 2) ≤ 2 * (Fintype.card κ : ℝ) * B * (q : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hFB hc.le; linarith
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨⌊(∑ j, f (x j)) * (2 * (q : ℝ) ^ 2)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor hGB), hx,
      Nat.floor_le hG0, Nat.lt_floor_add_one _⟩
  have hsl : ∀ k, (N : ENNReal) * powMeasure κ ι (slice k) ≤ (rothNumberNat N : ENNReal) := by
    intro k
    apply card_mul_measure_le_roth_lattice c q N hq hcop hN (slice k) (hslice_meas k)
    intro x hx y hy z hz hint j i
    have hsum : 2 * ∑ j, f (y j)
        + ∑ j, ∑ i, ((c : ℝ) * (x j i - z j i) - round ((c : ℝ) * (x j i - z j i))) ^ 2
        ≤ ∑ j, f (x j) + ∑ j, f (z j) := by
      have h : ∀ j ∈ Finset.univ, 2 * f (y j)
          + ∑ i, ((c : ℝ) * (x j i - z j i) - round ((c : ℝ) * (x j i - z j i))) ^ 2
          ≤ f (x j) + f (z j) :=
        fun j _ => hT.ineq _ (hx.1 j (mem_univ j)) _ (hy.1 j (mem_univ j)) _ (hz.1 j (mem_univ j))
          (hint j)
      have h' := Finset.sum_le_sum h
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h'
      exact h'
    have hx2 : (∑ j, f (x j)) * (2 * (q : ℝ) ^ 2) < k + 1 := hx.2.2
    have hz2 : (∑ j, f (z j)) * (2 * (q : ℝ) ^ 2) < k + 1 := hz.2.2
    have hy1 : (k : ℝ) ≤ (∑ j, f (y j)) * (2 * (q : ℝ) ^ 2) := hy.2.1
    have hD : (∑ j, ∑ i, ((c : ℝ) * (x j i - z j i) - round ((c : ℝ) * (x j i - z j i))) ^ 2)
        * (2 * (q : ℝ) ^ 2) < 2 := by
      have := mul_le_mul_of_nonneg_right hsum hc.le; linarith
    have hterm : ((c : ℝ) * (x j i - z j i) - round ((c : ℝ) * (x j i - z j i))) ^ 2
        ≤ ∑ j, ∑ i, ((c : ℝ) * (x j i - z j i) - round ((c : ℝ) * (x j i - z j i))) ^ 2 :=
      le_trans
        (Finset.single_le_sum
          (f := fun i => ((c : ℝ) * (x j i - z j i) - round ((c : ℝ) * (x j i - z j i))) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i))
        (Finset.single_le_sum
          (f := fun j => ∑ i, ((c : ℝ) * (x j i - z j i) - round ((c : ℝ) * (x j i - z j i))) ^ 2)
          (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ j))
    have hsq : ((c : ℝ) * (x j i - z j i) - round ((c : ℝ) * (x j i - z j i))) ^ 2
        < (1 / (q : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, lt_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hterm hc.le; linarith
    exact ⟨round ((c : ℝ) * (x j i - z j i)), abs_lt_of_sq_lt_sq hsq (by positivity)⟩
  calc (N : ENNReal) * cubeMeasure ι T ^ Fintype.card κ
      = (N : ENNReal) * powMeasure κ ι (Set.pi univ fun _ : κ => T) := by rw [powMeasure_pi]
    _ ≤ (N : ENNReal) * ∑ k ∈ Finset.range (⌊2 * (Fintype.card κ : ℝ) * B * (q : ℝ) ^ 2⌋₊ + 1),
          powMeasure κ ι (slice k) := by
        gcongr; exact (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ = ∑ k ∈ Finset.range (⌊2 * (Fintype.card κ : ℝ) * B * (q : ℝ) ^ 2⌋₊ + 1),
          (N : ENNReal) * powMeasure κ ι (slice k) := Finset.mul_sum _ _ _
    _ ≤ ∑ _k ∈ Finset.range (⌊2 * (Fintype.card κ : ℝ) * B * (q : ℝ) ^ 2⌋₊ + 1),
          (rothNumberNat N : ENNReal) := Finset.sum_le_sum fun k _ => hsl k
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem core_real_lattice {ι : Type*} [Fintype ι] {c : ℕ} (hc : 0 < c)
    {T : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} (hT : IsLatticeBlock c T f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ T, 0 ≤ f x ∧ f x ≤ B) (m q N : ℕ) (hq : 1 ≤ q)
    (hN : N ≤ q ^ (m * Fintype.card ι)) :
    (N : ℝ) * (volume T).toReal ^ m
      ≤ (2 * m * (((c : ℝ) + 1) ^ 2 * B) * (q : ℝ) ^ 2 + 1) * rothNumberNat N := by
  have hcop : Nat.Coprime (c * q + 1) c := by
    rw [mul_comm, Nat.coprime_mul_right_add_left]; exact Nat.coprime_one_left c
  have hN' : N ≤ (c * q + 1) ^ Fintype.card (Fin m × ι) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hN.trans (Nat.pow_le_pow_left (Nat.le_succ_of_le (Nat.le_mul_of_pos_left q hc)) _)
  have h := core_enn_lattice (κ := Fin m) hT hB (c * q + 1) N (Nat.succ_pos _) hcop hN'
  rw [Fintype.card_fin, cubeMeasure_apply_of_subset hT.subset] at h
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h2
  refine h2.trans ?_
  gcongr; push_cast
  have h1 : (⌊2 * (m : ℝ) * B * ((c : ℝ) * q + 1) ^ 2⌋₊ : ℝ) ≤ 2 * m * B * ((c : ℝ) * q + 1) ^ 2 :=
    Nat.floor_le (by positivity)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h3 : ((c : ℝ) * q + 1) ^ 2 ≤ ((c : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h4 : 2 * (m : ℝ) * B * ((c : ℝ) * q + 1) ^ 2
      ≤ 2 * m * B * (((c : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

private lemma asymptotics_params {d : ℕ} (hd : 0 < d) {lam C : ℝ} (hlam : 0 ≤ lam)
    (hC : 2 * Real.sqrt (2 / d * lam) < C) :
    ∃ u' α κ : ℝ, 0 < u' ∧ 0 < α ∧ 0 < κ ∧ α * d * u' = 2 ∧ lam * α ≤ u' ∧
      C = κ + 2 * u' := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.sqrt (2 / d * lam) := ⟨_, rfl⟩
  rw [← hu] at hC
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 / d * lam := by rw [hu]; exact Real.sq_sqrt (by positivity)
  obtain ⟨u', hu'⟩ : ∃ u' : ℝ, u' = (u + C / 2) / 2 := ⟨_, rfl⟩
  have hu'pos : 0 < u' := by linarith
  have huu' : u ≤ u' := by linarith
  refine ⟨u', 2 / (d * u'), C - 2 * u', hu'pos, by positivity, by linarith, by field_simp,
    ?_, by ring⟩
  have h : lam * (2 / (d * u')) = u ^ 2 / u' := by rw [hu2]; field_simp
  rw [h, div_le_iff₀ hu'pos]; nlinarith

private lemma asymptotics_exp_dominates {c P Q : ℝ} (hc : 0 < c) (_hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → P * s + Q ≤ Real.exp (c * s) := by
  refine ⟨max 1 (2 * (P + Q) / c ^ 2), le_max_left _ _, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs2 : 2 * (P + Q) / c ^ 2 ≤ s := (le_max_right _ _).trans hs
  rw [div_le_iff₀ (by positivity)] at hs2
  have hexp := Real.quadratic_le_exp_of_nonneg (x := c * s) (by positivity)
  have h1 : 0 ≤ (s * c ^ 2 - 2 * (P + Q)) * s := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ Q * (s - 1) := mul_nonneg hQ (by linarith)
  have h3 : 0 ≤ c * s := by positivity
  nlinarith

private lemma asymptotics_pointwise {d : ℕ} (hd : 0 < d) {μ B C u' α κ : ℝ} (hμ0 : 0 < μ)
    (hB : 0 ≤ B) (r : ℕ → ℕ)
    (hcore : ∀ m q N : ℕ, 1 ≤ q → N ≤ q ^ (m * d) →
      (N : ℝ) * μ ^ m ≤ (2 * m * B * q ^ 2 + 1) * r N)
    (hlam0 : 0 ≤ Real.logb 2 (1 / μ))
    (hu' : 0 < u') (hα : 0 < α) (hαd : α * d * u' = 2)
    (hlα : Real.logb 2 (1 / μ) * α ≤ u') (hC : C = κ + 2 * u')
    (N : ℕ) (s : ℝ) (hs1 : 1 ≤ s) (hs : s = Real.sqrt (Real.logb 2 N))
    (hK : (2 : ℝ) ^ Real.logb 2 (1 / μ) * (8 * (α * s + 1) * B + 1) ≤ (2 : ℝ) ^ (κ * s)) :
    (N : ℝ) * (2 : ℝ) ^ (-C * s) ≤ r N := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.logb 2 (1 / μ) := ⟨_, rfl⟩
  rw [← hlam] at hlam0 hlα hK
  have hμ : μ = (2 : ℝ) ^ (-lam) := by
    rw [hlam, one_div, Real.logb_inv, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hμ0]
  have hLpos : 0 < Real.logb 2 N := by
    by_contra h; rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)] at hs; linarith
  have hL : Real.logb 2 N = s ^ 2 := by rw [hs, Real.sq_sqrt hLpos.le]
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hLpos; simp at hLpos
    · exact_mod_cast h
  have hN2 : (N : ℝ) = (2 : ℝ) ^ (s ^ 2) := by
    rw [← hL, Real.rpow_logb (by norm_num) (by norm_num) hNpos]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈α * s⌉₊ := ⟨_, rfl⟩
  have hαs : 0 < α * s := by positivity
  have hm1 : α * s ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) < α * s + 1 := by rw [hm]; exact Nat.ceil_lt_add_one hαs.le
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = s ^ 2 / (m * d) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 : ℝ) ^ x := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_rpow (by norm_num) hx0.le
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈X⌉₊ := ⟨_, rfl⟩
  have hq1 : X ≤ q := by rw [hq]; exact Nat.le_ceil _
  have hq2 : (q : ℝ) < X + 1 := by rw [hq]; exact Nat.ceil_lt_add_one (by linarith)
  have hqpos : 1 ≤ q := by
    have hq1' : (1 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast hq1'
  have hNq : N ≤ q ^ (m * d) := by
    have h1 : (N : ℝ) = X ^ (m * d) := by
      rw [hN2, hX, ← Real.rpow_natCast ((2 : ℝ) ^ x) (m * d), ← Real.rpow_mul (by norm_num)]
      congr 1; rw [hx]; push_cast; field_simp
    have h2 : (N : ℝ) ≤ (q : ℝ) ^ (m * d) := by
      rw [h1]; exact pow_le_pow_left₀ (by linarith) hq1 _
    exact_mod_cast h2
  have hmain := hcore m q N hqpos hNq
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ (u' * s) := ⟨_, rfl⟩
  obtain ⟨Lam, hLam⟩ : ∃ Lam : ℝ, Lam = (2 : ℝ) ^ lam := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (2 : ℝ) ^ (κ * s) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_rpow (by norm_num) (by positivity)
  have hEpos : 0 < E := by linarith
  have hLampos : 0 < Lam := by rw [hLam]; positivity
  have hKpos : 0 < K := by rw [hKdef]; positivity
  rw [← hLam, ← hKdef] at hK
  have hμm : (E * Lam)⁻¹ ≤ μ ^ m := by
    have h1 : μ ^ m = (2 : ℝ) ^ (-lam * m) := by
      rw [hμ, ← Real.rpow_natCast ((2 : ℝ) ^ (-lam)) m, ← Real.rpow_mul (by norm_num)]
    have h2 : (E * Lam)⁻¹ = (2 : ℝ) ^ (-(u' * s + lam)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), hE, hLam]
    rw [h1, h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hm2.le hlam0, mul_le_mul_of_nonneg_right hlα hs0.le]
  have hq2E : (q : ℝ) ^ 2 ≤ 4 * E := by
    have h1 : X ^ 2 ≤ E := by
      have h : X ^ 2 = (2 : ℝ) ^ (2 * x) := by
        rw [hX, ← Real.rpow_natCast ((2 : ℝ) ^ x) 2, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [h, hE]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hx, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h3 : α * s * (d * u') = 2 * s := by linear_combination s * hαd
      have h4 : 2 * s ≤ m * (d * u') := by
        rw [← h3]; exact mul_le_mul_of_nonneg_right hm1 (by positivity)
      linarith [mul_le_mul_of_nonneg_left h4 hs0.le]
    have hq0 : (0 : ℝ) ≤ q := by linarith
    have h5 : (q : ℝ) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ hq0 (by linarith) 2
    have h6 : (2 * X) ^ 2 = 4 * X ^ 2 := by ring
    linarith
  have hR : (0 : ℝ) ≤ r N := Nat.cast_nonneg _
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (r N : ℝ) := ⟨_, rfl⟩
  rw [← hRdef] at hmain hR ⊢
  have hαs1 : 0 ≤ α * s + 1 := by linarith
  have hW : 2 * (m : ℝ) * B * (q : ℝ) ^ 2 + 1 ≤ (8 * (α * s + 1) * B + 1) * E := by
    have h0 : 2 * (m : ℝ) * B ≤ 2 * (α * s + 1) * B := by
      linarith [mul_le_mul_of_nonneg_right hm2.le hB]
    have h1 : 2 * (m : ℝ) * B * (q : ℝ) ^ 2 ≤ 2 * (α * s + 1) * B * (4 * E) :=
      mul_le_mul h0 hq2E (by positivity) (by positivity)
    linarith
  have h3 : (N : ℝ) * (E * Lam)⁻¹ ≤ (8 * (α * s + 1) * B + 1) * E * R :=
    calc (N : ℝ) * (E * Lam)⁻¹ ≤ N * μ ^ m := mul_le_mul_of_nonneg_left hμm hNpos.le
      _ ≤ (2 * m * B * q ^ 2 + 1) * R := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_right hW hR
  have h4 : (N : ℝ) ≤ K * E * E * R := by
    rw [mul_inv_le_iff₀ (by positivity)] at h3
    calc (N : ℝ) ≤ (8 * (α * s + 1) * B + 1) * E * R * (E * Lam) := h3
      _ = (Lam * (8 * (α * s + 1) * B + 1)) * (E * E * R) := by ring
      _ ≤ K * (E * E * R) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = K * E * E * R := by ring
  have h5 : (2 : ℝ) ^ (-C * s) = (K * E * E)⁻¹ := by
    rw [hKdef, hE, mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1; rw [hC]; ring
  rw [h5, mul_inv_le_iff₀ (by positivity)]; linarith

private theorem eventually_of_core {d : ℕ} (hd : 0 < d) {μ B C : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hB : 0 ≤ B) (r : ℕ → ℕ)
    (hcore : ∀ m q N : ℕ, 1 ≤ q → N ≤ q ^ (m * d) →
      (N : ℝ) * μ ^ m ≤ (2 * m * B * q ^ 2 + 1) * r N)
    (hC : 2 * Real.sqrt (2 / d * Real.logb 2 (1 / μ)) < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 N)) ≤ r N := by
  have hlam0 : 0 ≤ Real.logb 2 (1 / μ) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_div]; exact (one_le_inv₀ hμ0).mpr hμ1
  obtain ⟨u', α, κ, hu', hα, hκ, hαd, hlα, hCeq⟩ := asymptotics_params hd hlam0 hC
  have hc : 0 < κ * Real.log 2 := mul_pos hκ (Real.log_pos (by norm_num))
  obtain ⟨Lam, hLam⟩ : ∃ Lam : ℝ, Lam = (2 : ℝ) ^ Real.logb 2 (1 / μ) := ⟨_, rfl⟩
  have hLampos : 0 < Lam := by rw [hLam]; positivity
  obtain ⟨s₀, hs₀1, hs₀⟩ := asymptotics_exp_dominates hc
    (P := 8 * Lam * α * B) (Q := Lam * (8 * B + 1)) (by positivity) (by positivity)
  have htend : Tendsto (fun N : ℕ => Real.sqrt (Real.logb 2 N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  rw [Filter.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend s₀)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNs := hN₀ N hN
  refine asymptotics_pointwise hd hμ0 hB r hcore hlam0 hu' hα hαd hlα hCeq N _
    (hs₀1.trans hNs) rfl ?_
  have h := hs₀ _ hNs
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (κ * _), ← hLam]
  calc Lam * (8 * (α * Real.sqrt (Real.logb 2 N) + 1) * B + 1)
      = 8 * Lam * α * B * Real.sqrt (Real.logb 2 N) + Lam * (8 * B + 1) := by ring
    _ ≤ Real.exp (κ * Real.log 2 * Real.sqrt (Real.logb 2 N)) := h
    _ = _ := by congr 1; ring

/-- **Main Bridge Theorem (Verbatim Mathlib `rothNumberNat`):**
Any `IsLatticeBlock c T f` (`c ≥ 1`) in `[0, 1)^ι` with `volume T ≥ ENNReal.ofReal v` (`v > 0`)
yields, for every `C > 2 √((2 / |ι|) log₂(1 / v))`, an explicit threshold `N₀` above which
`N * 2 ^ (-C * √(log₂ N)) ≤ rothNumberNat N`. -/
theorem rothNumberNat_lower_bound_of_latticeBlock {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ℕ} (hc : 0 < c) {T : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} (hT : IsLatticeBlock c T f)
    {v : ℝ} (hv : 0 < v) (hvol : ENNReal.ofReal v ≤ volume T) {C : ℝ}
    (hC : 2 * Real.sqrt (2 / Fintype.card ι * Real.logb 2 (1 / v)) < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨B, hB⟩ := hT.bdd
  have hfin : volume T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hT.volume_le_one
  have hv' : v ≤ (volume T).toReal := by
    have := ENNReal.toReal_mono hfin hvol
    rwa [ENNReal.toReal_ofReal hv.le] at this
  have hμ0 : 0 < (volume T).toReal := lt_of_lt_of_le hv hv'
  have hμ1 : (volume T).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hT.volume_le_one
    simpa using this
  have hC' : 2 * Real.sqrt (2 / Fintype.card ι * Real.logb 2 (1 / (volume T).toReal)) < C := by
    refine lt_of_le_of_lt ?_ hC
    have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hlog : Real.logb 2 (1 / (volume T).toReal) ≤ Real.logb 2 (1 / v) :=
      Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hμ0) (one_div_le_one_div_of_le hv hv')
    gcongr
  have hb : ∀ x ∈ T, 0 ≤ f x + |B| ∧ f x + |B| ≤ 2 * |B| := fun x hx => by
    have h1 := abs_le.mp (hB x hx); have h2 := le_abs_self B; constructor <;> linarith
  exact eventually_of_core (B := ((c : ℝ) + 1) ^ 2 * (2 * |B|)) Fintype.card_pos
    hμ0 hμ1 (by positivity) rothNumberNat
    (fun m q N hq hN => core_real_lattice hc (hT.add_const |B|) (by positivity) hb m q N hq hN) hC'

/-- Witness version on `Finset.Icc 1 N` with verbatim Mathlib `ThreeAPFree (A : Set ℕ)`. -/
theorem roth_Icc_lower_bound_of_latticeBlock {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ℕ} (hc : 0 < c) {T : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} (hT : IsLatticeBlock c T f)
    {v : ℝ} (hv : 0 < v) (hvol : ENNReal.ofReal v ≤ volume T) {C : ℝ}
    (hC : 2 * Real.sqrt (2 / Fintype.card ι * Real.logb 2 (1 / v)) < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ThreeAPFree (A : Set ℕ) ∧
        (N : ℝ) * (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (A.card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := rothNumberNat_lower_bound_of_latticeBlock hc hT hv hvol hC
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨A0, hA0sub, hA0card, hA0free⟩ := rothNumberNat_spec N
  have hA0fin : ThreeAPFreeFin A0 := (threeAPFreeFin_iff_mathlib A0).mpr hA0free
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := shift_range_to_Icc hA0sub hA0fin
  refine ⟨A, hAsub, hAfree, ?_⟩
  rw [hAcard, hA0card]
  exact hN₀ N hN

/-- Conversion from base-2 Behrend constant `C₂` to natural-log Behrend constant `Cₑ`:
if `C₂ * √(log 2) ≤ Cₑ` and `N ≥ 2`, then `exp (-Cₑ √(log N)) ≤ 2 ^ (-C₂ √(log₂ N))`. -/
theorem exp_natLog_le_rpow_two {C₂ Cₑ : ℝ} (hC : C₂ * Real.sqrt (Real.log 2) ≤ Cₑ)
    {N : ℕ} (hN : 2 ≤ N) :
    Real.exp (-Cₑ * Real.sqrt (Real.log (N : ℝ))) ≤
      (2 : ℝ) ^ (-C₂ * Real.sqrt (Real.logb 2 (N : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hlogb : Real.logb 2 (N : ℝ) = Real.log (N : ℝ) / Real.log 2 := rfl
  rw [hlogb, Real.sqrt_div hlogN_nn]
  have hsq : Real.log 2 = Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) :=
    (Real.mul_self_sqrt hlog2_pos.le).symm
  have hsqrt_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  have hrhs : Real.log 2 * (-C₂ * (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (Real.log 2))) =
      -(C₂ * Real.sqrt (Real.log 2)) * Real.sqrt (Real.log (N : ℝ)) := by
    nth_rw 1 [hsq]; field_simp [hsqrt_pos.ne']
  rw [hrhs]
  have hsnn : 0 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_nonneg _
  nlinarith

-- ============================================================================
-- Odd-Modulus Exponential Rate `(r * m)^n` in `(ZMod m)^n`
-- ============================================================================

private noncomputable def zmodEmbed (m D : ℕ) (x : Fin D → ZMod m) : Fin D → ℝ :=
  fun i => ((x i).val : ℝ) / (m : ℝ)

private theorem exists_zmod_slice_gt {D c : ℕ} {B : Set (Fin D → ℝ)} {f : (Fin D → ℝ) → ℝ}
    (hLB : IsLatticeBlock c B f) {r : ℝ}
    (hvol : ENNReal.ofReal (r ^ D) < volume B)
    (m : ℕ) [NeZero m] :
    ∃ (θ : Fin D → ℝ) (S : Finset (Fin D → ZMod m)),
      (∀ x : Fin D → ZMod m, x ∈ S ↔ rot (zmodEmbed m D x) θ ∈ B) ∧
      ((r * (m : ℝ)) ^ D : ℝ) < (S.card : ℝ) := by
  classical
  have : IsProbabilityMeasure (cubeMeasure (Fin D)) := isProb_cubeMeasure (Fin D)
  let cnt : (Fin D → ℝ) → ENNReal := fun θ =>
    ∑ x : Fin D → ZMod m,
      Set.indicator {θ' : Fin D → ℝ | rot (zmodEmbed m D x) θ' ∈ B} (fun _ => (1 : ENNReal)) θ
  have hcnt_meas : ∀ x : Fin D → ZMod m,
      Measurable (Set.indicator {θ' : Fin D → ℝ | rot (zmodEmbed m D x) θ' ∈ B}
        (fun _ => (1 : ENNReal))) := fun x =>
    measurable_const.indicator ((measurePreserving_rot (zmodEmbed m D x)).measurable hLB.meas)
  have hint_eq : ∫⁻ θ, cnt θ ∂(cubeMeasure (Fin D)) = ((m ^ D : ℕ) : ENNReal) * volume B := by
    dsimp only [cnt]
    rw [lintegral_finsetSum _ fun x _ => hcnt_meas x]
    have hterm : ∀ x : Fin D → ZMod m,
        ∫⁻ θ, Set.indicator {θ' : Fin D → ℝ | rot (zmodEmbed m D x) θ' ∈ B}
          (fun _ => (1 : ENNReal)) θ ∂(cubeMeasure (Fin D)) = volume B := by
      intro x
      have hms : MeasurableSet {θ' : Fin D → ℝ | rot (zmodEmbed m D x) θ' ∈ B} :=
        (measurePreserving_rot (zmodEmbed m D x)).measurable hLB.meas
      rw [lintegral_indicator hms, setLIntegral_const, one_mul]
      change cubeMeasure (Fin D) (rot (zmodEmbed m D x) ⁻¹' B) = volume B
      rw [(measurePreserving_rot (zmodEmbed m D x)).measure_preimage hLB.meas.nullMeasurableSet,
        cubeMeasure_apply_of_subset hLB.subset]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  have hstrict : ENNReal.ofReal ((r * (m : ℝ)) ^ D) < ∫⁻ θ, cnt θ ∂(cubeMeasure (Fin D)) := by
    rw [hint_eq]
    have hmD_pos : (0 : ENNReal) < ((m ^ D : ℕ) : ENNReal) := by
      have : 0 < m ^ D := pow_pos (NeZero.pos m) D; exact_mod_cast this
    have hmD_ne : ((m ^ D : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hlhs : ENNReal.ofReal ((r * (m : ℝ)) ^ D) =
        ((m ^ D : ℕ) : ENNReal) * ENNReal.ofReal (r ^ D) := by
      rw [mul_pow, mul_comm (r ^ D), ENNReal.ofReal_mul (by positivity)]
      congr 1; have : ((m : ℝ) ^ D) = ((m ^ D : ℕ) : ℝ) := by push_cast; rfl
      rw [this, ENNReal.ofReal_natCast]
    rw [hlhs]
    exact ENNReal.mul_lt_mul_right hmD_pos.ne' hmD_ne hvol
  by_contra hall
  have hle : ∀ θ : Fin D → ℝ, cnt θ ≤ ENNReal.ofReal ((r * (m : ℝ)) ^ D) := by
    intro θ
    let Sθ : Finset (Fin D → ZMod m) :=
      Finset.univ.filter (fun x : Fin D → ZMod m => rot (zmodEmbed m D x) θ ∈ B)
    have hnot : ¬ ((r * (m : ℝ)) ^ D : ℝ) < (Sθ.card : ℝ) := fun hlt =>
      hall ⟨θ, Sθ, fun x => by simp [Sθ], hlt⟩
    have hle_real : (Sθ.card : ℝ) ≤ (r * (m : ℝ)) ^ D := not_lt.mp hnot
    have hcnt_eq : cnt θ = (Sθ.card : ENNReal) := by
      dsimp only [cnt, Sθ]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : rot (zmodEmbed m D x) θ ∈ B
      · rw [if_pos hx, Set.indicator_of_mem (show θ ∈ {θ' | rot (zmodEmbed m D x) θ' ∈ B} from hx)]; simp
      · rw [if_neg hx, Set.indicator_of_notMem (show θ ∉ {θ' | rot (zmodEmbed m D x) θ' ∈ B} from hx)]; simp
    rw [hcnt_eq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hint_le : ∫⁻ θ, cnt θ ∂(cubeMeasure (Fin D)) ≤ ENNReal.ofReal ((r * (m : ℝ)) ^ D) := by
    calc ∫⁻ θ, cnt θ ∂(cubeMeasure (Fin D))
        ≤ ∫⁻ _θ, ENNReal.ofReal ((r * (m : ℝ)) ^ D) ∂(cubeMeasure (Fin D)) := lintegral_mono hle
      _ = ENNReal.ofReal ((r * (m : ℝ)) ^ D) * cubeMeasure (Fin D) Set.univ := lintegral_const _
      _ = ENNReal.ofReal ((r * (m : ℝ)) ^ D) := by rw [measure_univ, mul_one]
  exact not_lt.mpr hint_le hstrict

private theorem strict_pot_on_zmod_slice {D d : ℕ} {B : Set (Fin D → ℝ)}
    {f : (Fin D → ℝ) → ℝ} (hLB : IsLatticeBlock (2 ^ d) B f)
    {m : ℕ} [NeZero m] (hodd : Odd m) (θ : Fin D → ℝ)
    {x y z : Fin D → ZMod m}
    (hx : rot (zmodEmbed m D x) θ ∈ B)
    (hy : rot (zmodEmbed m D y) θ ∈ B)
    (hz : rot (zmodEmbed m D z) θ ∈ B)
    (hap : x + z = y + y) :
    2 * f (rot (zmodEmbed m D y) θ) ≤
      f (rot (zmodEmbed m D x) θ) + f (rot (zmodEmbed m D z) θ) ∧
    (x ≠ z →
      2 * f (rot (zmodEmbed m D y) θ) <
        f (rot (zmodEmbed m D x) θ) + f (rot (zmodEmbed m D z) θ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hint : ∀ i : Fin D, ∃ e : ℤ,
      rot (zmodEmbed m D x) θ i + rot (zmodEmbed m D z) θ i -
        2 * rot (zmodEmbed m D y) θ i = e := by
    intro i
    have hi : x i + z i = y i + y i := congrFun hap i
    have hzero : ((((x i).val : ℤ) + ((z i).val : ℤ) - 2 * ((y i).val : ℤ) : ℤ) : ZMod m) = 0 := by
      push_cast; simp only [ZMod.natCast_zmod_val]; rw [hi]; ring
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hzero
    refine ⟨q - ⌊θ i + zmodEmbed m D x i⌋ - ⌊θ i + zmodEmbed m D z i⌋ +
      2 * ⌊θ i + zmodEmbed m D y i⌋, ?_⟩
    have hqr : (((x i).val : ℝ) + ((z i).val : ℝ) - 2 * ((y i).val : ℝ)) = (m : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    have hq' : (((x i).val : ℝ) + ((z i).val : ℝ) - 2 * ((y i).val : ℝ)) / (m : ℝ) = (q : ℝ) := by
      rw [hqr, mul_div_cancel_left₀ _ hm_pos.ne']
    have hfx : rot (zmodEmbed m D x) θ i =
        (θ i + zmodEmbed m D x i) - (⌊θ i + zmodEmbed m D x i⌋ : ℤ) := rfl
    have hfy : rot (zmodEmbed m D y) θ i =
        (θ i + zmodEmbed m D y i) - (⌊θ i + zmodEmbed m D y i⌋ : ℤ) := rfl
    have hfz : rot (zmodEmbed m D z) θ i =
        (θ i + zmodEmbed m D z i) - (⌊θ i + zmodEmbed m D z i⌋ : ℤ) := rfl
    rw [hfx, hfy, hfz]; unfold zmodEmbed at *; push_cast
    have hfrac : ((x i).val : ℝ) / (m : ℝ) + ((z i).val : ℝ) / (m : ℝ) -
        2 * (((y i).val : ℝ) / (m : ℝ)) = (q : ℝ) := by
      have h1 := add_div ((x i).val : ℝ) ((z i).val : ℝ) (m : ℝ)
      have h2 := mul_div_assoc (2 : ℝ) ((y i).val : ℝ) (m : ℝ)
      have h3 := sub_div (((x i).val : ℝ) + ((z i).val : ℝ)) (2 * ((y i).val : ℝ)) (m : ℝ)
      linarith
    linarith
  have hineq := hLB.ineq _ hx _ hy _ hz hint
  have hsum_nn : 0 ≤ ∑ i : Fin D,
      (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ i - rot (zmodEmbed m D z) θ i) -
        round (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ i - rot (zmodEmbed m D z) θ i))) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨by linarith, fun hne => ?_⟩
  have hex : ∃ i : Fin D, x i ≠ z i := by
    by_contra hall; push_neg at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hterm_pos : 0 <
      (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ i - rot (zmodEmbed m D z) θ i) -
        round (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ i - rot (zmodEmbed m D z) θ i))) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hzero
    set r0 := round (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ i - rot (zmodEmbed m D z) θ i))
    have hfx : rot (zmodEmbed m D x) θ i =
        (θ i + ((x i).val : ℝ) / (m : ℝ)) - (⌊θ i + zmodEmbed m D x i⌋ : ℤ) := rfl
    have hfz : rot (zmodEmbed m D z) θ i =
        (θ i + ((z i).val : ℝ) / (m : ℝ)) - (⌊θ i + zmodEmbed m D z i⌋ : ℤ) := rfl
    set kint : ℤ := r0 + ((2 ^ d : ℕ) : ℤ) * (⌊θ i + zmodEmbed m D x i⌋ - ⌊θ i + zmodEmbed m D z i⌋)
    have hreal : (((2 ^ d : ℕ) : ℤ) * (((x i).val : ℤ) - ((z i).val : ℤ)) : ℝ) = (m : ℝ) * (kint : ℝ) := by
      have heq : ((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ i - rot (zmodEmbed m D z) θ i) = (r0 : ℝ) :=
        sub_eq_zero.mp hzero
      rw [hfx, hfz] at heq
      have hsub : ((2 ^ d : ℕ) : ℝ) * ((((x i).val : ℝ) - ((z i).val : ℝ)) / (m : ℝ)) = (kint : ℝ) := by
        dsimp only [kint]; push_cast at heq ⊢; rw [sub_div]; linarith
      have hmul := congrArg (fun t => t * (m : ℝ)) hsub
      rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne', mul_comm (kint : ℝ) (m : ℝ)] at hmul
      exact_mod_cast hmul
    have hint_eq : ((2 ^ d : ℕ) : ℤ) * (((x i).val : ℤ) - ((z i).val : ℤ)) = (m : ℤ) * kint := by
      exact_mod_cast hreal
    have hdvd : (m : ℤ) ∣ ((2 ^ d : ℕ) : ℤ) * (((x i).val : ℤ) - ((z i).val : ℤ)) :=
      ⟨kint, hint_eq⟩
    have hcop2 : Nat.Coprime m (2 ^ d) := by
      rcases hodd with ⟨k, rfl⟩
      exact (Nat.coprime_two_right.mpr (by exact ⟨k, rfl⟩)).pow_right d
    have hcopZ : IsCoprime (m : ℤ) ((2 ^ d : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop2
    have hdvd_diff : (m : ℤ) ∣ (((x i).val : ℤ) - ((z i).val : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd
    have hcast : ((((x i).val : ℤ) - ((z i).val : ℤ) : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd_diff
    push_cast at hcast; simp only [ZMod.natCast_zmod_val] at hcast
    exact hi (sub_eq_zero.mp hcast)
  have hsingle :
      (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ i - rot (zmodEmbed m D z) θ i) -
        round (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ i - rot (zmodEmbed m D z) θ i))) ^ 2 ≤
      ∑ j : Fin D,
        (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ j - rot (zmodEmbed m D z) θ j) -
          round (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ j - rot (zmodEmbed m D z) θ j))) ^ 2 :=
    Finset.single_le_sum
      (f := fun j => (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ j - rot (zmodEmbed m D z) θ j) -
        round (((2 ^ d : ℕ) : ℝ) * (rot (zmodEmbed m D x) θ j - rot (zmodEmbed m D z) θ j))) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

private theorem exists_zmod_pow_threeAPFree {D : ℕ} {m : ℕ} [NeZero m]
    (S : Finset (Fin D → ZMod m)) (g : (Fin D → ZMod m) → ℝ)
    (hstrict : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y →
      2 * g y ≤ g x + g z ∧ (x ≠ z → 2 * g y < g x + g z))
    (k : ℕ) :
    ∃ A : Finset (Fin (k * D) → ZMod m),
      ThreeAPFreeZMod m (k * D) A ∧
      ((S.card : ℝ) ^ k / (((k + 1) ^ S.card : ℕ) : ℝ)) ≤ (A.card : ℝ) := by
  classical
  let e : (Fin k → Fin D → ZMod m) ≃ (Fin (k * D) → ZMod m) :=
    (Equiv.curry (Fin k) (Fin D) (ZMod m)).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod m)))
  let P : Finset (Fin k → Fin D → ZMod m) :=
    Fintype.piFinset fun _ : Fin k => S
  have hP_card : P.card = S.card ^ k := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let hist : (Fin k → Fin D → ZMod m) → (S → Fin (k + 1)) := fun x s =>
    ⟨(Finset.univ.filter (fun j : Fin k => x j = s.1)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩
  let fiber : (S → Fin (k + 1)) → Finset (Fin k → Fin D → ZMod m) := fun h =>
    P.filter fun x => hist x = h
  have hpart : P.card = ∑ h : S → Fin (k + 1), (fiber h).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp [fiber]
    · intro h₁ _ h₂ _ hne
      change Disjoint (fiber h₁) (fiber h₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [fiber, Finset.mem_filter] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
  have hcard_hist : Fintype.card (S → Fin (k + 1)) = (k + 1) ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hex_fiber : ∃ h : S → Fin (k + 1),
      (P.card : ℝ) ≤ (((k + 1) ^ S.card : ℕ) : ℝ) * ((fiber h).card : ℝ) := by
    by_contra hall; push_neg at hall
    have hsum_lt : (∑ h : S → Fin (k + 1), ((fiber h).card : ℝ)) * (((k + 1) ^ S.card : ℕ) : ℝ)
        < ∑ _h : S → Fin (k + 1), (P.card : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun h _ => ?_
      rw [mul_comm]; exact hall h
    rw [Finset.sum_const, Finset.card_univ, hcard_hist, nsmul_eq_mul, mul_comm, ← Nat.cast_sum,
      ← hpart] at hsum_lt
    have hc_pos : (0 : ℝ) < (((k + 1) ^ S.card : ℕ) : ℝ) := by positivity
    exact (lt_irrefl _ hsum_lt)
  obtain ⟨h0, hh0⟩ := hex_fiber
  let A : Finset (Fin (k * D) → ZMod m) := (fiber h0).image e
  have hA_card : A.card = (fiber h0).card :=
    Finset.card_image_of_injective _ e.injective
  have hA_free : ThreeAPFreeZMod m (k * D) A := by
    intro a ha b hb c hc hap
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    simp only [fiber, P, Finset.mem_filter, Fintype.mem_piFinset] at hx hy hz
    have hap_j : ∀ j : Fin k, x j + z j = y j + y j := by
      intro j; ext i
      have hpt := congrFun hap (finProdFinEquiv (j, i))
      simpa [e] using hpt
    have hsum_eq : ∀ u ∈ fiber h0, ∑ j : Fin k, g (u j) = ∑ s : S, ((h0 s).val : ℝ) * g s.1 := by
      intro u hu
      simp only [fiber, P, Finset.mem_filter, Fintype.mem_piFinset] at hu
      have hmap : ∑ j : Fin k, g (u j) = ∑ s ∈ S, ((Finset.univ.filter (fun j : Fin k => u j = s)).card : ℝ) * g s := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := u) (t := S) (fun j _ => hu.1 j)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hmap, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hhs : hist u s = h0 s := congrFun hu.2 s
      have hval : (hist u s).val = (h0 s).val := congrArg Fin.val hhs
      dsimp only [hist] at hval; rw [hval]
    have hx_sum := hsum_eq x (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx.1, hx.2⟩)
    have hy_sum := hsum_eq y (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hy.1, hy.2⟩)
    have hz_sum := hsum_eq z (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hz.1, hz.2⟩)
    have hxz : x = z := by
      by_contra hne
      have hexj : ∃ j : Fin k, x j ≠ z j := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      obtain ⟨j0, hj0⟩ := hexj
      have hlt : ∑ j : Fin k, 2 * g (y j) < ∑ j : Fin k, (g (x j) + g (z j)) :=
        Finset.sum_lt_sum
          (fun j _ => (hstrict _ (hx.1 j) _ (hy.1 j) _ (hz.1 j) (hap_j j)).1)
          ⟨j0, Finset.mem_univ j0, (hstrict _ (hx.1 j0) _ (hy.1 j0) _ (hz.1 j0) (hap_j j0)).2 hj0⟩
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hx_sum, hy_sum, hz_sum] at hlt
      linarith
    rw [hxz]
  refine ⟨A, hA_free, ?_⟩
  rw [hA_card, div_le_iff₀ (by positivity)]
  rw [hP_card, Nat.cast_pow] at hh0
  linarith

/-- Odd-modulus exponential lower bound `(r * m)^n` in `(ZMod m)^n` from any
`IsLatticeBlock (2 ^ d) B f` with `volume B > r ^ D`. -/
theorem zmod_odd_lower_bound_of_latticeBlock {D d : ℕ} (hD : 0 < D)
    {B : Set (Fin D → ℝ)} {f : (Fin D → ℝ) → ℝ} (hLB : IsLatticeBlock (2 ^ d) B f)
    {r : ℝ} (hr : 0 < r) (hvol : ENNReal.ofReal (r ^ D) < volume B)
    (m : ℕ) (hodd : Odd m) (hm3 : 3 ≤ m) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ A : Finset (Fin n → ZMod m), ThreeAPFreeZMod m n A ∧
        (r * (m : ℝ)) ^ n ≤ (A.card : ℝ) := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨θ, S, hSmem, hScard⟩ := exists_zmod_slice_gt hLB hvol m
  have hrm_pos : 0 < r * (m : ℝ) := mul_pos hr hm_pos
  have hrmD_pos : 0 < (r * (m : ℝ)) ^ D := pow_pos hrm_pos D
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_trans hrmD_pos hScard
  set ρ : ℝ := (S.card : ℝ) / (r * (m : ℝ)) ^ D
  have hρ1 : 1 < ρ := (one_lt_div hrmD_pos).mpr hScard
  have hstrict : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y →
      2 * f (rot (zmodEmbed m D y) θ) ≤
        f (rot (zmodEmbed m D x) θ) + f (rot (zmodEmbed m D z) θ) ∧
      (x ≠ z → 2 * f (rot (zmodEmbed m D y) θ) <
        f (rot (zmodEmbed m D x) θ) + f (rot (zmodEmbed m D z) θ)) :=
    fun x hx y hy z hz hap =>
      strict_pot_on_zmod_slice hLB hodd θ ((hSmem x).mp hx) ((hSmem y).mp hy) ((hSmem z).mp hz) hap
  -- Since ρ > 1, ρ^k dominates (r*m)^D * (k + 1)^|S| for all large k!
  have hdom : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (r * (m : ℝ)) ^ D * (((k + 1) ^ S.card : ℕ) : ℝ) ≤ ρ ^ k := by
    have hlogρ : 0 < Real.log ρ := Real.log_pos hρ1
    -- For large k, (S.card + 1) * log (k + 1) + log ((r*m)^D) ≤ k * log ρ
    have htend : Tendsto (fun k : ℕ =>
        (k : ℝ) * Real.log ρ - ((S.card : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) +
          Real.log ((r * (m : ℝ)) ^ D))) atTop atTop := by
      have hratio : Tendsto (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (nhds 0) := by
        have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
        simp only [pow_one, one_mul, add_zero] at h1
        have h2 : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) atTop (nhds 0) :=
          h1.comp ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
        have h3 : Tendsto (fun k : ℕ => (((k : ℝ) + 1) / (k : ℝ))) atTop (nhds 1) := by
          have : (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) =ᶠ[atTop] fun k : ℕ => 1 + 1 / (k : ℝ) := by
            filter_upwards [Filter.eventually_ge_atTop 1] with k hk
            have hk' : (k : ℝ) ≠ 0 := by positivity
            field_simp [hk']
          rw [Filter.tendsto_congr' this]
          simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hmul := h2.mul h3
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hk1]
      have hsub : Tendsto (fun k : ℕ =>
          Real.log ρ - (S.card : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) / (k : ℝ)) -
            Real.log ((r * (m : ℝ)) ^ D) / (k : ℝ)) atTop (nhds (Real.log ρ)) := by
        have hA : Tendsto (fun _ : ℕ => Real.log ρ) atTop (nhds (Real.log ρ)) := tendsto_const_nhds
        have hB := hratio.const_mul (S.card : ℝ)
        have hC := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log ((r * (m : ℝ)) ^ D))
        have hC' : Tendsto (fun k : ℕ => Real.log ((r * (m : ℝ)) ^ D) / (k : ℝ)) atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using hC
        simpa using (hA.sub hB).sub hC'
      have hprod := tendsto_natCast_atTop_atTop.atTop_mul_pos hlogρ hsub
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk' : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk']; ring
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend 0)
    refine ⟨k₀, fun k hk => ?_⟩
    have hge := hk₀ k hk
    have hlog_le : Real.log ((r * (m : ℝ)) ^ D * (((k + 1) ^ S.card : ℕ) : ℝ)) ≤ Real.log (ρ ^ k) := by
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [Real.log_mul hrmD_pos.ne' (by positivity), Nat.cast_pow, Real.log_pow, Real.log_pow]
      rw [Real.log_pow] at hge ⊢
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  obtain ⟨k₀, hk₀⟩ := hdom
  refine ⟨k₀ * D, fun n hn => ?_⟩
  set k : ℕ := n / D
  have hk_ge : k₀ ≤ k := (Nat.le_div_iff_mul_le hD).mpr hn
  have hkd_le : k * D ≤ n := Nat.div_mul_le_self n D
  have hn_lt : n < (k + 1) * D := by
    have := Nat.lt_div_mul_add hD (a := n)
    dsimp only [k]; rw [add_mul, one_mul]; exact this
  obtain ⟨A0, hA0free, hA0card⟩ :=
    exists_zmod_pow_threeAPFree S (fun x => f (rot (zmodEmbed m D x) θ)) hstrict k
  let pad : (Fin (k * D) → ZMod m) → (Fin n → ZMod m) := fun x i =>
    if hi : i.val < k * D then x ⟨i.val, hi⟩ else 0
  have hpad_inj : Function.Injective pad := by
    intro x y hxy; ext j
    have hj : j.val < n := lt_of_lt_of_le j.isLt hkd_le
    have hpt := congrFun hxy ⟨j.val, hj⟩
    simp only [pad, j.isLt, dite_true] at hpt
    exact hpt
  let A : Finset (Fin n → ZMod m) := A0.image pad
  have hA_card : A.card = A0.card := Finset.card_image_of_injective A0 hpad_inj
  have hA_free : ThreeAPFreeZMod m n A := by
    intro a ha b hb c hc hap
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    have hap0 : x + z = y + y := by
      ext j
      have hj : j.val < n := lt_of_lt_of_le j.isLt hkd_le
      have hpt := congrFun hap ⟨j.val, hj⟩
      simpa [pad, j.isLt] using hpt
    rw [hA0free x hx y hy z hz hap0]
  refine ⟨A, hA_free, ?_⟩
  rw [hA_card]
  by_cases hrm1 : 1 ≤ r * (m : ℝ)
  · have hstep1 : (r * (m : ℝ)) ^ n ≤ (r * (m : ℝ)) ^ ((k + 1) * D) :=
      pow_le_pow_right₀ hrm1 hn_lt.le
    have hmain := hk₀ k hk_ge
    have hρk : ρ ^ k = (S.card : ℝ) ^ k / ((r * (m : ℝ)) ^ D) ^ k := by
      dsimp only [ρ]; rw [div_pow]
    rw [hρk, le_div_iff₀ (pow_pos hrmD_pos k)] at hmain
    have hdiv : (r * (m : ℝ)) ^ ((k + 1) * D) ≤ (S.card : ℝ) ^ k / (((k + 1) ^ S.card : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow : (r * (m : ℝ)) ^ ((k + 1) * D) = (r * (m : ℝ)) ^ D * ((r * (m : ℝ)) ^ D) ^ k := by
        rw [← pow_mul, add_mul, one_mul, pow_add, mul_comm k D, mul_comm]
      rw [hpow]; linarith
    exact le_trans hstep1 (le_trans hdiv hA0card)
  · have hlt1 : r * (m : ℝ) < 1 := not_le.mp hrm1
    have hpow_le1 : (r * (m : ℝ)) ^ n ≤ 1 := pow_le_one₀ hrm_pos.le hlt1.le
    have hmain := hk₀ k hk_ge
    have hρk : ρ ^ k = (S.card : ℝ) ^ k / ((r * (m : ℝ)) ^ D) ^ k := by
      dsimp only [ρ]; rw [div_pow]
    rw [hρk, le_div_iff₀ (pow_pos hrmD_pos k)] at hmain
    have hA0_pos : (0 : ℝ) < (A0.card : ℝ) := by
      have hdiv_pos : 0 < (S.card : ℝ) ^ k / (((k + 1) ^ S.card : ℕ) : ℝ) := by positivity
      exact lt_of_lt_of_le hdiv_pos hA0card
    have hA0_ge1 : (1 : ℝ) ≤ (A0.card : ℝ) := by
      have : 0 < A0.card := by exact_mod_cast hA0_pos
      exact_mod_cast this
    exact le_trans hpow_le1 hA0_ge1

end RowMemoryBehrend
