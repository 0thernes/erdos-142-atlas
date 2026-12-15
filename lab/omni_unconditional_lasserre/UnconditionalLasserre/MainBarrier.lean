import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import UnconditionalLasserre.Constants
import UnconditionalLasserre.DominatingLaw
import UnconditionalLasserre.CharacterAndOverlap
import UnconditionalLasserre.LinearIndepToggle
import UnconditionalLasserre.FourierExtraction

namespace UnconditionalLasserre

open scoped BigOperators

/-!
# Unconditional All-Order Lasserre Barrier for Szemerédi's Theorem and Cap Sets

Proves Theorem 1 of `FourierLasserre.tex` COMPLETELY UNCONDITIONALLY
(zero `Expansion` hypothesis, zero `sorry`, zero custom axioms):
1. `unconditional_lasserre_finite_field` (all `r ≥ 1`, all odd primes `q`, all `n`, all `V ⊆ F_q^n`)
2. `unconditional_lasserre_interval` (all `r ≥ 1`, all `k ≥ 3`, all `N ≥ 1`, on `Finset.range N`)
3. `unconditional_lasserre_capset_degree` (explicit `84 r log(2r) ≥ n log(3/ρ)` cap-set SoS degree)
4. `unconditional_lasserre_localizing` (order `r + 2 → r` Boolean localizing inequalities)
-/

section MaskedMomentAndErrorAssembly

variable {q n : ℕ}

lemma has3AP_mono {G : Type*} [AddCommGroup G] {S T : Finset G} (hST : S ⊆ T)
    (hS : has3AP S) : has3AP T := by
  rcases hS with ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hap⟩
  exact ⟨a, hST ha, b, hST hb, c, hST hc, hab, hac, hbc, hap⟩

lemma not_has3AP_empty {G : Type*} [AddCommGroup G] : ¬ has3AP (∅ : Finset G) := by
  rintro ⟨a, ha, _⟩
  exact Finset.notMem_empty a ha

lemma not_has3AP_singleton {G : Type*} [AddCommGroup G] (v : G) : ¬ has3AP ({v} : Finset G) := by
  rintro ⟨a, ha, b, hb, _, _, hab, _⟩
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
  exact hab rfl

noncomputable def rawMoment [Fact q.Prime] (r : ℕ) (S : Finset (Fin n → ZMod q)) : ℚ :=
  Classical.choose (expectAll_prod_uProfile_rat (q := q) (n := n) r S)

lemma rawMoment_eq [Fact q.Prime] (r : ℕ) (S : Finset (Fin n → ZMod q)) :
    (rawMoment (q := q) (n := n) r S : ℝ) =
      expectAll r (fun t ζ ω => ∏ v ∈ S, uProfile r t ζ ω v) :=
  (Classical.choose_spec (expectAll_prod_uProfile_rat (q := q) (n := n) r S)).symm

noncomputable def maskedMoment [Fact q.Prime] (r : ℕ) (S : Finset (Fin n → ZMod q)) : ℚ := by
  classical
  exact if has3AP S then 0 else rawMoment (q := q) (n := n) r S

lemma maskedMoment_empty [Fact q.Prime] (r : ℕ) :
    maskedMoment (q := q) (n := n) r ∅ = 1 := by
  classical
  unfold maskedMoment
  simp only [not_has3AP_empty, ↓reduceIte]
  have hR : (rawMoment (q := q) (n := n) r ∅ : ℝ) = 1 := by
    rw [rawMoment_eq]
    simp [expectAll_const]
  exact_mod_cast hR

lemma maskedMoment_nonneg [Fact q.Prime] {r : ℕ} (hr : 1 ≤ r) (S : Finset (Fin n → ZMod q)) :
    0 ≤ maskedMoment (q := q) (n := n) r S := by
  classical
  unfold maskedMoment
  split_ifs
  · exact le_rfl
  · have hR : (0 : ℝ) ≤ (rawMoment (q := q) (n := n) r S : ℝ) := by
      rw [rawMoment_eq]
      refine expectAll_nonneg r _ (fun t ζ ω => Finset.prod_nonneg (fun v _ => ?_))
      unfold uProfile
      have hp : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
      have hf := (fProfile_bounds hr t ζ ω v).1
      nlinarith
    exact_mod_cast hR

lemma maskedMoment_zero_of_has3AP [Fact q.Prime] (r : ℕ) {S : Finset (Fin n → ZMod q)}
    (hS : has3AP S) : maskedMoment (q := q) (n := n) r S = 0 := by
  classical
  unfold maskedMoment
  simp [hS]

lemma maskedMoment_singleton [Fact q.Prime] {r : ℕ} (hr : 1 ≤ r) (v : Fin n → ZMod q) :
    maskedMoment (q := q) (n := n) r {v} = c_rat r := by
  classical
  unfold maskedMoment
  simp only [not_has3AP_singleton, ↓reduceIte]
  have hR : (rawMoment (q := q) (n := n) r {v} : ℝ) = (c_rat r : ℝ) := by
    rw [rawMoment_eq]
    simpa using expectAll_uProfile (q := q) (n := n) hr v
  exact_mod_cast hR

/-!
## Projection of Crossing Triples onto `ColSpec r` and Weighted Cauchy-Schwarz
-/

def slotToXOpt {r s m l : ℕ} (hm : m ≤ r) : Slot s m l → Option (Fin r)
  | Sum.inr (Sum.inl j) => some ⟨j.1, lt_of_lt_of_le j.isLt hm⟩
  | _ => none

def slotToYOpt {r s m l : ℕ} (hl : l ≤ r) : Slot s m l → Option (Fin r)
  | Sum.inr (Sum.inr k) => some ⟨k.1, lt_of_lt_of_le k.isLt hl⟩
  | _ => none

def projXCol {r s m l : ℕ} (hm : m ≤ r) (t : CrossingTriple s m l) : ColSpec r :=
  (slotToXOpt hm t.1.1, slotToXOpt hm t.1.2.2, slotToXOpt hm t.1.2.1)

def projYCol {r s m l : ℕ} (hl : l ≤ r) (t : CrossingTriple s m l) : ColSpec r :=
  (slotToYOpt hl t.1.1, slotToYOpt hl t.1.2.2, slotToYOpt hl t.1.2.1)

def hCoeff {s m l : ℕ} (t : CrossingTriple s m l) (i : Fin s) : ℤ :=
  (if t.1.1 = Sum.inl i then (1 : ℤ) else 0) +
  (if t.1.2.2 = Sum.inl i then (1 : ℤ) else 0) -
  (if t.1.2.1 = Sum.inl i then (2 : ℤ) else 0)

lemma colCoeff_projXCol {r s m l : ℕ} (hm : m ≤ r) (t : CrossingTriple s m l) (j : Fin m) :
    (colCoeff (projXCol hm t) ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ZMod q) =
      crossingVec q t (Sum.inr (Sum.inl j)) := by
  unfold colCoeff projXCol crossingVec
  have hopt : ∀ p : Slot s m l,
      slotToXOpt hm p = some ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ ↔ Sum.inr (Sum.inl j) = p := by
    intro p
    cases p with
    | inl _ => simp [slotToXOpt]
    | inr p' => cases p' with
      | inl j' =>
        simp only [slotToXOpt, Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq]
        constructor
        · intro h; exact Fin.ext (congrArg Fin.val h).symm
        · intro h; subst h; rfl
      | inr _ => simp [slotToXOpt]
  simp only [hopt, Int.cast_sub, Int.cast_add, apply_ite (Int.cast : ℤ → ZMod q),
             Int.cast_one, Int.cast_zero, Int.cast_ofNat]

lemma colCoeff_projYCol {r s m l : ℕ} (hl : l ≤ r) (t : CrossingTriple s m l) (k : Fin l) :
    (colCoeff (projYCol hl t) ⟨k.1, lt_of_lt_of_le k.isLt hl⟩ : ZMod q) =
      crossingVec q t (Sum.inr (Sum.inr k)) := by
  unfold colCoeff projYCol crossingVec
  have hopt : ∀ p : Slot s m l,
      slotToYOpt hl p = some ⟨k.1, lt_of_lt_of_le k.isLt hl⟩ ↔ Sum.inr (Sum.inr k) = p := by
    intro p
    cases p with
    | inl _ => simp [slotToYOpt]
    | inr p' => cases p' with
      | inl _ => simp [slotToYOpt]
      | inr k' =>
        simp only [slotToYOpt, Option.some.injEq, Sum.inr.injEq]
        constructor
        · intro h; exact Fin.ext (congrArg Fin.val h).symm
        · intro h; subst h; rfl
  simp only [hopt, Int.cast_sub, Int.cast_add, apply_ite (Int.cast : ℤ → ZMod q),
             Int.cast_one, Int.cast_zero, Int.cast_ofNat]

lemma hCoeff_cast {s m l : ℕ} (t : CrossingTriple s m l) (i : Fin s) :
    (hCoeff t i : ZMod q) = crossingVec q t (Sum.inl i) := by
  unfold hCoeff crossingVec
  simp only [eq_comm (a := Sum.inl i), Int.cast_sub, Int.cast_add,
             apply_ite (Int.cast : ℤ → ZMod q), Int.cast_one, Int.cast_zero, Int.cast_ofNat]

lemma charG_crossing_factor [NeZero q] {r s m l : ℕ} (hm : m ≤ r) (hl : l ≤ r)
    (t : CrossingTriple s m l) (η : Fin n → ZMod q)
    (h : Fin s → (Fin n → ZMod q)) (x : Fin m → (Fin n → ZMod q)) (y : Fin l → (Fin n → ZMod q)) :
    charG η (∑ p : Slot s m l, (crossingVec q t p) • slotVal h x y p) =
      (∏ i : Fin s, charG ((hCoeff t i) • η) (h i)) *
      (∏ j : Fin m, charG (evalCol (projXCol hm t) η ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) (x j)) *
      (∏ k : Fin l, charG (evalCol (projYCol hl t) η ⟨k.1, lt_of_lt_of_le k.isLt hl⟩) (y k)) := by
  rw [charG_sum_right]
  unfold Slot
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [slotVal]
      rw [charG_zsmul_left]
      congr 1
      ext a
      simp [← hCoeff_cast t i, zsmul_eq_mul]
    · refine Finset.prod_congr rfl (fun j _ => ?_)
      simp only [slotVal, evalCol]
      rw [charG_zsmul_left]
      congr 1
      ext a
      simp [← colCoeff_projXCol hm t j, zsmul_eq_mul]
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    simp only [slotVal, evalCol]
    rw [charG_zsmul_left]
    congr 1
    ext a
    simp [← colCoeff_projYCol hl t k, zsmul_eq_mul]

/-- Weighted Cauchy-Schwarz for complex products with nonnegative real weights. -/
lemma weighted_cauchy_schwarz {ι : Type*} [Fintype ι]
    (W : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (f g : ι → ℂ) :
    ∑ i : ι, W i * ‖f i‖ * ‖g i‖ ≤
      Real.sqrt (∑ i : ι, W i * ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, W i * ‖g i‖ ^ 2) := by
  have hA : 0 ≤ ∑ i : ι, W i * ‖f i‖ ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hW i) (sq_nonneg _))
  have hB : 0 ≤ ∑ i : ι, W i * ‖g i‖ ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hW i) (sq_nonneg _))
  have hL : 0 ≤ ∑ i : ι, W i * ‖f i‖ * ‖g i‖ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hW i) (norm_nonneg _)) (norm_nonneg _))
  rw [← Real.sqrt_mul hA]
  refine (Real.le_sqrt hL (mul_nonneg hA hB)).mpr ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (W i) * ‖f i‖) (fun i => Real.sqrt (W i) * ‖g i‖)
  have h1 : ∑ i : ι, (Real.sqrt (W i) * ‖f i‖) * (Real.sqrt (W i) * ‖g i‖) =
      ∑ i : ι, W i * ‖f i‖ * ‖g i‖ := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsq : Real.sqrt (W i) * Real.sqrt (W i) = W i := Real.mul_self_sqrt (hW i)
    calc (Real.sqrt (W i) * ‖f i‖) * (Real.sqrt (W i) * ‖g i‖)
        = (Real.sqrt (W i) * Real.sqrt (W i)) * ‖f i‖ * ‖g i‖ := by ring
      _ = W i * ‖f i‖ * ‖g i‖ := by rw [hsq]
  have h2 : ∑ i : ι, (Real.sqrt (W i) * ‖f i‖) ^ 2 = ∑ i : ι, W i * ‖f i‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hW i)]
  have h3 : ∑ i : ι, (Real.sqrt (W i) * ‖g i‖) ^ 2 = ∑ i : ι, W i * ‖g i‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hW i)]
  rwa [h1, h2, h3] at hcs

private lemma prod_le_prod_real' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hprod_nn (le_trans hfa hga)

private lemma lemma_gain_of_pos [Fact q.Prime] {V : Finset (Fin n → ZMod q)}
    (a : Finset (Fin n → ZMod q) → ℝ) {r s m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hsm : s + m ≤ r)
    (spec : KernelSpec r) (e0 : Fin (2 * r)) (j0 : Fin m)
    (hcoeff_ne : (colCoeff (spec.2 e0) ⟨j0.1, by omega⟩ : ZMod q) ≠ 0)
    (hother_zero : ∀ j : Fin m, j ≠ j0 → colCoeff (spec.2 e0) ⟨j.1, by omega⟩ = 0) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    let Q := expectAll r (fun t ζ ω =>
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
    ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
      ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
        ∑ η : Fin (2 * r) → (Fin n → ZMod q),
          ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h (evalKernel spec ω η)‖ ^ 2) ≤
      2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact lemma_gain (V := V) a hr hsm spec e0 j0 hcoeff_ne hother_zero

private lemma sum_powerset_neg_one_pow' {α : Type*} [DecidableEq α] (S : Finset α) (hS : S ≠ ∅) :
    ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card = 0 := by
  have h1 : (∑ D ∈ S.powerset, ∏ _v ∈ D, (-1 : ℝ)) = ∏ _v ∈ S, ((-1 : ℝ) + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl (fun D _ => by simp)
  simp only [Finset.prod_const, neg_add_cancel] at h1
  rw [h1, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]

set_option maxHeartbeats 1600000 in
open Classical in
/-- Core panel bound: for fixed `(s, m, l)` with `s + m ≤ r`, `s + l ≤ r`,
    and active test vector `a`, the contribution of `(s, m, l)` to `|Q - Q_*|`
    is at most `U_const r * 2^(3r) * (2 * A_const r * D_const r) * √(p_rat r) * Q`. -/
lemma panel_bound [Fact q.Prime] (hq2 : q ≠ 2) {V : Finset (Fin n → ZMod q)}
    {r s m l : ℕ} (hr : 1 ≤ r) (hsm : s + m ≤ r) (hsl : s + l ≤ r)
    (a : Finset (Fin n → ZMod q) → ℝ)
    (ha_act : ∀ I, has3AP I → a I = 0) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    let Q := expectAll r (fun t ζ ω =>
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
    |((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
      expectAll r (fun tIdx ζ ω =>
        ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
          if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
              (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
              (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
              (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
          else 0)| ≤
      (U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
        Real.sqrt (p_rat r : ℝ) * Q := by
  classical
  intro idx Q
  have hp_pos : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
  have hp_ne : (p_rat r : ℝ) ≠ 0 := ne_of_gt hp_pos
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hqge : 2 ≤ q := (Fact.out : q.Prime).two_le
    exact hq2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hqge)
  have hQ_nonneg : 0 ≤ Q := by
    refine expectAll_nonneg r _ (fun tIdx ζ ω => ?_)
    have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
      linarith [(fProfile_bounds hr tIdx ζ ω v).1]
    unfold uProfile
    rw [gram_overlap_identity V r hp_ne (fProfile r tIdx ζ ω) hf_ne a]
    refine Finset.sum_nonneg (fun H _ => ?_)
    have hprod_pos : 0 ≤ ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
      Finset.prod_nonneg (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
    positivity
  -- Step 1: Index all CrossingTriple s m l by Fin N_ct (N_ct ≤ B_const r) and apply Lemma 4!
  let eCT : Fin (Fintype.card (CrossingTriple s m l)) ≃ CrossingTriple s m l :=
    (Fintype.equivFin (CrossingTriple s m l)).symm
  let eSlot : Slot s m l ≃ Fin (s + (m + l)) := slotEquiv s m l
  let vecs : Fin (Fintype.card (CrossingTriple s m l)) → (Fin (s + (m + l)) → ZMod q) :=
    fun idxCT a => crossingVec q (eCT idxCT) (eSlot.symm a)
  have hvecs_ne : ∀ i, vecs i ≠ 0 := by
    intro i h0
    apply crossingVec_ne_zero (q := q) (eCT i)
    funext p
    have := congrFun h0 (eSlot p)
    simpa [vecs] using this
  let surv := survivingSubsets vecs
  have hsurv_card : (surv.card : ℝ) ≤ (U_const r : ℝ) := by
    have h1 : surv.card ≤ (Fintype.card (CrossingTriple s m l) + 1) ^ (s + (m + l)) :=
      card_survivingSubsets_le vecs
    have h2 : Fintype.card (CrossingTriple s m l) ≤ B_const r :=
      card_CrossingTriple_le hsm hsl
    have h3 : (Fintype.card (CrossingTriple s m l) + 1) ^ (s + (m + l)) ≤ (B_const r + 1) ^ (2 * r) := by
      calc (Fintype.card (CrossingTriple s m l) + 1) ^ (s + (m + l))
          ≤ (B_const r + 1) ^ (s + (m + l)) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (B_const r + 1) ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1.trans h3
  -- Helper: evaluate a single surviving list S ∈ surv on fixed (tIdx, ζ)
  -- Enumerate S into Fin (2 * r) → Option (CrossingTriple s m l) with index 0 ∈ S!
  have hS_bound : ∀ (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4)
      (S : Finset (Fin (Fintype.card (CrossingTriple s m l)))) (hS : S ∈ surv),
      ‖∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
        ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
          (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
          (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
          (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
          (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
          (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
            then (1 : ℂ) else 0)‖ ≤
        (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
          (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q := by
    intro tIdx ζ S hS
    have hScard := card_le_of_mem_surviving vecs hS
    have hSpos : 1 ≤ S.card := hScard.1
    have hSle2r : S.card ≤ 2 * r := by omega
    -- Enumerate S into Fin (2 * r) → Option (CrossingTriple s m l) via S.toList
    let enumS : Fin (2 * r) → Option (CrossingTriple s m l) := fun e =>
      (S.toList[e.1]?).map eCT
    have henum0_isSome : ∃ t0 : CrossingTriple s m l, enumS ⟨0, by omega⟩ = some t0 := by
      have hlen : 0 < S.toList.length := by rw [Finset.length_toList]; omega
      refine ⟨eCT (S.toList[0]'hlen), ?_⟩
      simp [enumS, List.getElem?_eq_getElem hlen]
    -- Character indicator for ∀ i ∈ S, eq_i(h,x,y) = 0
    have hind_char : ∀ (h : Fin s → V) (x : Fin m → V) (y : Fin l → V),
        (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
          then (1 : ℂ) else 0) =
        (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
          ∑ η : Fin (2 * r) → (Fin n → ZMod q),
            ∏ e : Fin (2 * r),
              match enumS e with
              | none => 1
              | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p) := by
      intro h x y
      let gFun (e : Fin (2 * r)) (ηe : Fin n → ZMod q) : ℂ :=
        match enumS e with
        | none => 1
        | some t => charG ηe (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)
      change _ = (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ * ∑ η : Fin (2 * r) → (Fin n → ZMod q), ∏ e : Fin (2 * r), gFun e (η e)
      rw [← Fintype.prod_sum gFun]
      have hcard : (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ) =
          ∏ _e : Fin (2 * r), (Fintype.card (Fin n → ZMod q) : ℂ) := by
        simp [Fintype.card_pi]
      rw [hcard, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      dsimp only [gFun]
      have hfac : ∀ e : Fin (2 * r),
          (Fintype.card (Fin n → ZMod q) : ℂ)⁻¹ *
            ∑ ηe : Fin n → ZMod q,
              (match enumS e with
                | none => (1 : ℂ)
                | some t => charG ηe (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) =
          match enumS e with
          | none => 1
          | some t => if ∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0 then 1 else 0 := by
        intro e
        cases hopt : enumS e with
        | none =>
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        | some t =>
          exact avg_charG_eq_ite _
      simp_rw [hfac]
      split_ifs with hall
      · symm
        refine Finset.prod_eq_one (fun e _ => ?_)
        cases hopt : enumS e with
        | none => rfl
        | some t =>
          unfold enumS at hopt
          rcases Option.map_eq_some_iff.mp hopt with ⟨i, hi_get, rfl⟩
          have hiS : i ∈ S := Finset.mem_toList.mp (List.mem_of_getElem? hi_get)
          simp only [hall i hiS, ↓reduceIte]
      · push Not at hall
        rcases hall with ⟨i, hiS, hne⟩
        have himem : i ∈ S.toList := Finset.mem_toList.mpr hiS
        rcases List.getElem_of_mem himem with ⟨idxL, hidx_lt, hidx_eq⟩
        have hidx_2r : idxL < 2 * r := by
          have : S.toList.length = S.card := Finset.length_toList S
          omega
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨idxL, hidx_2r⟩ : Fin (2 * r))) ?_
        have hget : enumS ⟨idxL, hidx_2r⟩ = some (eCT i) := by
          simp [enumS, List.getElem?_eq_getElem hidx_lt, hidx_eq]
        rw [hget]
        simp only [hne, ↓reduceIte]
    -- Expand fProfile as ∑ ch : InitSlot r, fCoef tIdx ζ ch * charG (evalInitSingle ch ω) v
    let fCoef (ch : InitSlot r) : ℂ :=
      match ch with
      | none => (gridT r tIdx : ℂ)
      | some (false, a) => (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * zeta4 (ζ a)
      | some (true, a) => (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * star (zeta4 (ζ a))
    let slotFreq (ch : InitSlot r) (ω : Fin r → (Fin n → ZMod q)) : Fin n → ZMod q :=
      match ch with
      | none => 0
      | some (false, a) => ω a
      | some (true, a) => -ω a
    have hf_expand : ∀ ω v,
        (fProfile r tIdx ζ ω v : ℂ) = ∑ ch : InitSlot r, fCoef ch * charG (slotFreq ch ω) v := by
      intro ω v
      unfold fProfile
      push_cast
      rw [gProfile_complex_eq]
      unfold InitSlot
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [fCoef, slotFreq, charG_zero_left, mul_one]
      rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
      have hterm_add : ∀ x : Fin r,
          (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * (zeta4 (ζ x) * charG (ω x) v + star (zeta4 (ζ x)) * charG (-ω x) v) =
          (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * zeta4 (ζ x) * charG (ω x) v +
          (gridT r tIdx : ℂ) * (eps_rat r : ℂ) * star (zeta4 (ζ x)) * charG (-ω x) v := fun _ => by ring
      simp_rw [hterm_add, Finset.sum_add_distrib]
      ring
    have hfCoef_L1 : ∑ ch : InitSlot r, ‖fCoef ch‖ ≤ 2 := by
      unfold InitSlot
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      have ht_le : ‖(gridT r tIdx : ℂ)‖ ≤ 1 := by
        have hb := gridT_bounds hr tIdx
        have h1 : (0 : ℝ) ≤ (gridT r tIdx : ℝ) := by
          have : (1 / 2 : ℝ) ≤ (gridT r tIdx : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hb.1
          linarith
        have h2 : (gridT r tIdx : ℝ) ≤ 1 := by exact_mod_cast hb.2
        rw [show (gridT r tIdx : ℂ) = ((gridT r tIdx : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
        exact h2
      have heps_norm : ‖(eps_rat r : ℂ)‖ = (8 * (r : ℝ))⁻¹ := by
        unfold eps_rat; push_cast
        have hpos : (0 : ℝ) < 8 * (r : ℝ) := by positivity
        rw [one_div, norm_inv,
            show (8 * (r : ℂ)) = (((8 * (r : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      have hsum1 : ∑ a : Fin r, ‖fCoef (some (false, a))‖ ≤ 1 / 8 := by
        have hterm : ∀ a : Fin r, ‖fCoef (some (false, a))‖ ≤ (8 * (r : ℝ))⁻¹ := fun a => by
          simp only [fCoef, norm_mul, norm_zeta4, mul_one, heps_norm]
          calc ‖(gridT r tIdx : ℂ)‖ * (8 * (r : ℝ))⁻¹ ≤ 1 * (8 * (r : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right ht_le (by positivity)
            _ = _ := one_mul _
        calc ∑ a : Fin r, ‖fCoef (some (false, a))‖
            ≤ ∑ _a : Fin r, (8 * (r : ℝ))⁻¹ := Finset.sum_le_sum (fun a _ => hterm a)
          _ = (r : ℝ) * (8 * (r : ℝ))⁻¹ := by simp
          _ = 1 / 8 := by have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hrne]
      have hsum2 : ∑ a : Fin r, ‖fCoef (some (true, a))‖ ≤ 1 / 8 := by
        have hterm : ∀ a : Fin r, ‖fCoef (some (true, a))‖ ≤ (8 * (r : ℝ))⁻¹ := fun a => by
          simp only [fCoef, norm_mul, norm_star, norm_zeta4, mul_one, heps_norm]
          calc ‖(gridT r tIdx : ℂ)‖ * (8 * (r : ℝ))⁻¹ ≤ 1 * (8 * (r : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right ht_le (by positivity)
            _ = _ := one_mul _
        calc ∑ a : Fin r, ‖fCoef (some (true, a))‖
            ≤ ∑ _a : Fin r, (8 * (r : ℝ))⁻¹ := Finset.sum_le_sum (fun a _ => hterm a)
          _ = (r : ℝ) * (8 * (r : ℝ))⁻¹ := by simp
          _ = 1 / 8 := by have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hrne]
      have h0 : ‖fCoef none‖ ≤ 1 := ht_le
      linarith
    -- For fixed profile choices φx : Fin m → InitSlot r, φy : Fin l → InitSlot r,
    -- construct specX and specY and bound the (ω, η, h) inner sum via Cauchy-Schwarz + Lemmas 2 & 3!
    let makeSpecX (φx : Fin m → InitSlot r) : KernelSpec r :=
      (fun i => if hi : i.1 < m then φx ⟨i.1, hi⟩ else none,
       fun e => match enumS e with | none => (none, none, none) | some t => projXCol (by omega) t)
    let makeSpecY (φy : Fin l → InitSlot r) : KernelSpec r :=
      (fun i => if hi : i.1 < l then φy ⟨i.1, hi⟩ else none,
       fun e => match enumS e with | none => (none, none, none) | some t => projYCol (by omega) t)
    let hWeight (ω : Fin r → (Fin n → ZMod q)) (η : Fin (2 * r) → (Fin n → ZMod q)) (h : Fin s → V) : ℂ :=
      (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
      (∏ e : Fin (2 * r), match enumS e with | none => 1 | some t => ∏ i : Fin s, charG ((hCoeff t i) • η e) (h i).1)
    have hWeight_norm : ∀ ω η h, ‖hWeight ω η h‖ ≤ (2 : ℝ) ^ r := by
      intro ω η h
      unfold hWeight
      rw [norm_mul, norm_prod, norm_prod]
      have h1 : ∏ i : Fin s, ‖((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ s := by
        calc ∏ i : Fin s, ‖((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)‖
            ≤ ∏ _i : Fin s, (2 : ℝ) := by
              refine prod_le_prod_real' _ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
              rw [Complex.norm_real, Real.norm_eq_abs]
              have hb := fProfile_mul_one_sub_bounds hr tIdx ζ ω (h i).1
              rw [abs_of_nonneg (by linarith)]
              exact hb.2
          _ = (2 : ℝ) ^ s := by simp
      have h2 : ∏ e : Fin (2 * r), ‖match enumS e with | none => (1 : ℂ) | some t => ∏ i : Fin s, charG ((hCoeff t i) • η e) (h i).1‖ = 1 := by
        refine Finset.prod_eq_one (fun e _ => ?_)
        cases enumS e with
        | none => simp
        | some t =>
          rw [norm_prod]
          exact Finset.prod_eq_one (fun i _ => norm_charG _ _)
      rw [h2, mul_one]
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    -- Bound for fixed (φx, φy):
    have hphi_bound : ∀ (φx : Fin m → InitSlot r) (φy : Fin l → InitSlot r),
        ‖∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
          ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
            ∑ η : Fin (2 * r) → (Fin n → ZMod q),
              ∑ h : Fin s → V,
                hWeight ω η h *
                  Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                  Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η))‖ ≤
        (2 : ℝ) ^ r * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
          (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q := by
      intro φx φy
      -- Apply triangle inequality then weighted Cauchy-Schwarz over (ω, η, h)!
      let W : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V) → ℝ :=
        fun p => (domLaw r (Fin n → ZMod q) p.1 : ℝ) *
          (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹
      have hW_nn : ∀ p, 0 ≤ W p := fun p => by
        have hd : (0 : ℝ) ≤ domLaw r (Fin n → ZMod q) p.1 := by exact_mod_cast domLaw_nonneg r p.1
        positivity
      have htri :
          ‖∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
            ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
              ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                ∑ h : Fin s → V,
                  hWeight ω η h *
                    Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                    Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η))‖ ≤
          (2 : ℝ) ^ r *
            ∑ p : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V),
              W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ *
                ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖ := by
        have hrew :
            ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
              ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                  ∑ h : Fin s → V,
                    hWeight ω η h *
                      Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                      Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η)) =
            ∑ p : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V),
              (W p : ℂ) * hWeight p.1 p.2.1 p.2.2 *
                Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1) *
                Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun η _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          unfold W; push_cast; ring
        rw [hrew, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_nn p)]
        have hw := hWeight_norm p.1 p.2.1 p.2.2
        have hnn : 0 ≤ W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ *
            ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖ := by
          have := hW_nn p; positivity
        calc W p * ‖hWeight p.1 p.2.1 p.2.2‖ *
              ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ *
              ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖
            = ‖hWeight p.1 p.2.1 p.2.2‖ *
                (W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ *
                  ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖) := by ring
          _ ≤ (2 : ℝ) ^ r *
                (W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ *
                  ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖) :=
              mul_le_mul_of_nonneg_right hw hnn
      have hcs := weighted_cauchy_schwarz W hW_nn
        (fun p => Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1))
        (fun p => Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1))
      have hsumX_eq :
          ∑ p : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V),
            W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ ^ 2 =
          ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
            ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
              ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η)‖ ^ 2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun η _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => by unfold W; ring)
      have hsumY_eq :
          ∑ p : (Fin r → (Fin n → ZMod q)) × (Fin (2 * r) → (Fin n → ZMod q)) × (Fin s → V),
            W p * ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖ ^ 2 =
          ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
            ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
              ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                ∑ h : Fin s → V, ‖Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η)‖ ^ 2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun η _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => by unfold W; ring)
      -- Split on which side of t0 = enumS 0 has a singleton slot!
      rcases henum0_isSome with ⟨t0, ht0⟩
      have hsqrt_prod :
          Real.sqrt (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q) *
          Real.sqrt (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q) =
          (2 * (A_const r : ℝ) * (D_const r : ℝ)) * (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q := by
        set M0 := (2 * (A_const r : ℝ) * (D_const r : ℝ)) * (p_rat r : ℝ) ^ s * Q
        have hM0 : 0 ≤ M0 := by positivity
        have h1 : 2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q = M0 * (p_rat r : ℝ) := by
          unfold M0; rw [pow_succ]; ring
        rw [h1, Real.sqrt_mul hM0]
        calc Real.sqrt M0 * Real.sqrt (p_rat r : ℝ) * Real.sqrt M0
            = (Real.sqrt M0 * Real.sqrt M0) * Real.sqrt (p_rat r : ℝ) := by ring
          _ = M0 * Real.sqrt (p_rat r : ℝ) := by rw [Real.mul_self_sqrt hM0]
          _ = _ := by unfold M0; ring
      have hbound_prod :
          Real.sqrt (∑ p, W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ ^ 2) *
          Real.sqrt (∑ p, W p * ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖ ^ 2) ≤
          (2 * (A_const r : ℝ) * (D_const r : ℝ)) * (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q := by
        rw [hsumX_eq, hsumY_eq]
        rcases crossing_has_singleton_side t0 with ⟨j0, hj0_other, hj0_hit⟩ | ⟨k0, hk0_other, hk0_hit⟩
        · -- X-side singleton slot j0 : Fin m (hence m ≥ 1)!
          have hm_pos : 1 ≤ m := by have := j0.isLt; omega
          have hX_gain :
              ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∑ h : Fin s → V, ‖Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η)‖ ^ 2) ≤
              2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by
            refine lemma_gain_of_pos (V := V) a hr hm_pos hsm (makeSpecX φx) ⟨0, by omega⟩ j0 ?_ ?_
            · simp only [makeSpecX, ht0]
              rw [colCoeff_projXCol]
              unfold crossingVec
              rcases hj0_hit with h1 | h2 | h3
              · have h12 : t0.1.1 ≠ t0.1.2.1 := t0.2.1
                have h13 : t0.1.1 ≠ t0.1.2.2 := t0.2.2.1
                rw [← h1]
                simp [h12, h13]
              · have h21 : t0.1.2.1 ≠ t0.1.1 := t0.2.1.symm
                have h23 : t0.1.2.1 ≠ t0.1.2.2 := t0.2.2.2.1
                rw [← h2]
                simp [h21, h23, h2ne]
              · have h31 : t0.1.2.2 ≠ t0.1.1 := t0.2.2.1.symm
                have h32 : t0.1.2.2 ≠ t0.1.2.1 := t0.2.2.2.1.symm
                rw [← h3]
                simp [h31, h32]
            · intro j hjne
              simp only [makeSpecX, ht0]
              have hno := hj0_other j hjne
              unfold colCoeff projXCol
              dsimp only
              have hn1 : slotToXOpt (by omega : m ≤ r) t0.1.1 ≠ some ⟨j.1, by omega⟩ := by
                cases hp1 : t0.1.1 with
                | inl _ => simp [slotToXOpt]
                | inr p' => cases p' with
                  | inl j' =>
                    simp only [slotToXOpt, ne_eq, Option.some.injEq]
                    intro heq; apply hno.1; rw [hp1]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
                  | inr _ => simp [slotToXOpt]
              have hn2 : slotToXOpt (by omega : m ≤ r) t0.1.2.1 ≠ some ⟨j.1, by omega⟩ := by
                cases hp2 : t0.1.2.1 with
                | inl _ => simp [slotToXOpt]
                | inr p' => cases p' with
                  | inl j' =>
                    simp only [slotToXOpt, ne_eq, Option.some.injEq]
                    intro heq; apply hno.2.1; rw [hp2]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
                  | inr _ => simp [slotToXOpt]
              have hn3 : slotToXOpt (by omega : m ≤ r) t0.1.2.2 ≠ some ⟨j.1, by omega⟩ := by
                cases hp3 : t0.1.2.2 with
                | inl _ => simp [slotToXOpt]
                | inr p' => cases p' with
                  | inl j' =>
                    simp only [slotToXOpt, ne_eq, Option.some.injEq]
                    intro heq; apply hno.2.2; rw [hp3]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
                  | inr _ => simp [slotToXOpt]
              simp only [hn1, hn2, hn3, ↓reduceIte, add_zero, sub_zero]
          have hY_ext := lemma_extract_kernel (V := V) a hr hsl (makeSpecY φy)
          dsimp only at hY_ext
          calc Real.sqrt _ * Real.sqrt _
              ≤ Real.sqrt (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q) *
                Real.sqrt (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q) :=
                mul_le_mul (Real.sqrt_le_sqrt hX_gain) (Real.sqrt_le_sqrt hY_ext)
                  (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = _ := hsqrt_prod
        · -- Y-side singleton slot k0 : Fin l (hence l ≥ 1)!
          have hl_pos : 1 ≤ l := by have := k0.isLt; omega
          have hY_gain :
              ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℝ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∑ h : Fin s → V, ‖Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η)‖ ^ 2) ≤
              2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q := by
            refine lemma_gain_of_pos (V := V) a hr hl_pos hsl (makeSpecY φy) ⟨0, by omega⟩ k0 ?_ ?_
            · simp only [makeSpecY, ht0]
              rw [colCoeff_projYCol]
              unfold crossingVec
              rcases hk0_hit with h1 | h2 | h3
              · have h12 : t0.1.1 ≠ t0.1.2.1 := t0.2.1
                have h13 : t0.1.1 ≠ t0.1.2.2 := t0.2.2.1
                rw [← h1]
                simp [h12, h13]
              · have h21 : t0.1.2.1 ≠ t0.1.1 := t0.2.1.symm
                have h23 : t0.1.2.1 ≠ t0.1.2.2 := t0.2.2.2.1
                rw [← h2]
                simp [h21, h23, h2ne]
              · have h31 : t0.1.2.2 ≠ t0.1.1 := t0.2.2.1.symm
                have h32 : t0.1.2.2 ≠ t0.1.2.1 := t0.2.2.2.1.symm
                rw [← h3]
                simp [h31, h32]
            · intro k hkne
              simp only [makeSpecY, ht0]
              have hno := hk0_other k hkne
              unfold colCoeff projYCol
              dsimp only
              have hn1 : slotToYOpt (by omega : l ≤ r) t0.1.1 ≠ some ⟨k.1, by omega⟩ := by
                cases hp1 : t0.1.1 with
                | inl _ => simp [slotToYOpt]
                | inr p' => cases p' with
                  | inl _ => simp [slotToYOpt]
                  | inr k' =>
                    simp only [slotToYOpt, ne_eq, Option.some.injEq]
                    intro heq; apply hno.1; rw [hp1]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
              have hn2 : slotToYOpt (by omega : l ≤ r) t0.1.2.1 ≠ some ⟨k.1, by omega⟩ := by
                cases hp2 : t0.1.2.1 with
                | inl _ => simp [slotToYOpt]
                | inr p' => cases p' with
                  | inl _ => simp [slotToYOpt]
                  | inr k' =>
                    simp only [slotToYOpt, ne_eq, Option.some.injEq]
                    intro heq; apply hno.2.1; rw [hp2]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
              have hn3 : slotToYOpt (by omega : l ≤ r) t0.1.2.2 ≠ some ⟨k.1, by omega⟩ := by
                cases hp3 : t0.1.2.2 with
                | inl _ => simp [slotToYOpt]
                | inr p' => cases p' with
                  | inl _ => simp [slotToYOpt]
                  | inr k' =>
                    simp only [slotToYOpt, ne_eq, Option.some.injEq]
                    intro heq; apply hno.2.2; rw [hp3]; congr 2; exact Fin.ext (by simpa using congrArg Fin.val heq)
              simp only [hn1, hn2, hn3, ↓reduceIte, add_zero, sub_zero]
          have hX_ext := lemma_extract_kernel (V := V) a hr hsm (makeSpecX φx)
          dsimp only at hX_ext
          calc Real.sqrt _ * Real.sqrt _
              ≤ Real.sqrt (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q) *
                Real.sqrt (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q) :=
                mul_le_mul (Real.sqrt_le_sqrt hX_ext) (Real.sqrt_le_sqrt hY_gain)
                  (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = Real.sqrt (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ (s + 1) * Q) *
                Real.sqrt (2 * (A_const r : ℝ) * (D_const r : ℝ) * (p_rat r : ℝ) ^ s * Q) := mul_comm _ _
            _ = _ := hsqrt_prod
      calc ‖_‖
          ≤ (2 : ℝ) ^ r *
              ∑ p, W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ *
                ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖ := htri
        _ ≤ (2 : ℝ) ^ r *
              (Real.sqrt (∑ p, W p * ‖Tsum (m := m) a r (by omega) p.2.2 (evalKernel (makeSpecX φx) p.1 p.2.1)‖ ^ 2) *
               Real.sqrt (∑ p, W p * ‖Tsum (m := l) a r (by omega) p.2.2 (evalKernel (makeSpecY φy) p.1 p.2.1)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ (2 : ℝ) ^ r * ((2 * (A_const r : ℝ) * (D_const r : ℝ)) * (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) :=
            mul_le_mul_of_nonneg_left hbound_prod (by positivity)
        _ = _ := by ring
    -- Now expand the LHS sum over (φx, φy) and factor the inner sum over (x, y) into Tsum * Tsum!
    have hexpand_S :
        ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
            (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
            (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
            (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
            (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
              then (1 : ℂ) else 0) =
        ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
          ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
            ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
              ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                  ∑ h : Fin s → V,
                    hWeight ω η h *
                      Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                      Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η)) := by
      -- Substitute hind_char and hf_expand on x and y, then verify term-by-term!
      have hinner_ω : ∀ ω : Fin r → (Fin n → ZMod q),
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
            (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
            (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
            (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
            (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
              then (1 : ℂ) else 0) =
          ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
              ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                  ∑ h : Fin s → V,
                    hWeight ω η h *
                      Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                      Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η)) := by
        intro ω
        -- First expand both sums on RHS into ∑ h, ∑ η, ∑ φx, ∑ φy, ∑ x, ∑ y
        have hfactor_η : ∀ (η : Fin (2 * r) → (Fin n → ZMod q)) (h : Fin s → V)
            (φx : Fin m → InitSlot r) (φy : Fin l → InitSlot r),
            ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
              (hWeight ω η h *
                Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η)) =
            ∑ x : Fin m → V, ∑ y : Fin l → V,
              (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
              (∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
              (∏ e : Fin (2 * r), match enumS e with
                | none => 1
                | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) := by
          intro η h φx φy
          unfold Tsum
          let A0 : ℂ := (∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))
          let fx : (Fin m → V) → ℂ := fun x =>
            (bTuple a (p_rat r : ℝ) r h x : ℂ) *
              ∏ j : Fin m, charG (evalKernel (makeSpecX φx) ω η ⟨j.1, by omega⟩) (x j).1
          let fy : (Fin l → V) → ℂ := fun y =>
            (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              ∏ k : Fin l, charG (evalKernel (makeSpecY φy) ω η ⟨k.1, by omega⟩) (y k).1
          have hdist :
              A0 * (hWeight ω η h * (∑ x : Fin m → V, fx x) * (∑ y : Fin l → V, fy y)) =
              ∑ x : Fin m → V, ∑ y : Fin l → V, A0 * (hWeight ω η h * fx x * fy y) := by
            have h1 : hWeight ω η h * (∑ x : Fin m → V, fx x) = ∑ x : Fin m → V, hWeight ω η h * fx x :=
              Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
          change A0 * (hWeight ω η h * (∑ x : Fin m → V, fx x) * (∑ y : Fin l → V, fy y)) = _
          rw [hdist]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          dsimp only [A0, fx, fy]
          have hm_le_r : m ≤ r := by omega
          have hl_le_r : l ≤ r := by omega
          -- Factor charG of evalKernel into slotFreq * ∏_e evalCol!
          have hkerX : ∏ j : Fin m, charG (evalKernel (makeSpecX φx) ω η ⟨j.1, lt_of_lt_of_le j.isLt hm_le_r⟩) (x j).1 =
              (∏ j : Fin m, charG (slotFreq (φx j) ω) (x j).1) *
              (∏ e : Fin (2 * r), match enumS e with
                | none => 1
                | some t => ∏ j : Fin m, charG (evalCol (projXCol hm_le_r t) (η e) ⟨j.1, lt_of_lt_of_le j.isLt hm_le_r⟩) (x j).1) := by
            unfold evalKernel
            simp_rw [charG_add_left, Finset.prod_mul_distrib]
            congr 1
            · refine Finset.prod_congr rfl (fun j _ => ?_)
              congr 1; unfold evalInit makeSpecX slotFreq; simp [j.isLt]
              rcases φx j with _ | ⟨_ | _, a⟩ <;> rfl
            · simp_rw [charG_sum_left]
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl (fun e _ => ?_)
              cases hopt : enumS e with
              | none =>
                refine Finset.prod_eq_one (fun j _ => ?_)
                simp [makeSpecX, hopt, evalCol, colCoeff, charG_zero_left]
              | some t =>
                refine Finset.prod_congr rfl (fun j _ => by simp only [makeSpecX, hopt])
          have hkerY : ∏ k : Fin l, charG (evalKernel (makeSpecY φy) ω η ⟨k.1, lt_of_lt_of_le k.isLt hl_le_r⟩) (y k).1 =
              (∏ k : Fin l, charG (slotFreq (φy k) ω) (y k).1) *
              (∏ e : Fin (2 * r), match enumS e with
                | none => 1
                | some t => ∏ k : Fin l, charG (evalCol (projYCol hl_le_r t) (η e) ⟨k.1, lt_of_lt_of_le k.isLt hl_le_r⟩) (y k).1) := by
            unfold evalKernel
            simp_rw [charG_add_left, Finset.prod_mul_distrib]
            congr 1
            · refine Finset.prod_congr rfl (fun k _ => ?_)
              congr 1; unfold evalInit makeSpecY slotFreq; simp [k.isLt]
              rcases φy k with _ | ⟨_ | _, a⟩ <;> rfl
            · simp_rw [charG_sum_left]
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl (fun e _ => ?_)
              cases hopt : enumS e with
              | none =>
                refine Finset.prod_eq_one (fun k _ => ?_)
                simp [makeSpecY, hopt, evalCol, colCoeff, charG_zero_left]
              | some t =>
                refine Finset.prod_congr rfl (fun k _ => by simp only [makeSpecY, hopt])
          have heq_e :
              (∏ e : Fin (2 * r), match enumS e with | none => (1 : ℂ) | some t => ∏ i : Fin s, charG ((hCoeff t i) • η e) (h i).1) *
              (∏ e : Fin (2 * r), match enumS e with | none => (1 : ℂ) | some t => ∏ j : Fin m, charG (evalCol (projXCol hm_le_r t) (η e) ⟨j.1, lt_of_lt_of_le j.isLt hm_le_r⟩) (x j).1) *
              (∏ e : Fin (2 * r), match enumS e with | none => (1 : ℂ) | some t => ∏ k : Fin l, charG (evalCol (projYCol hl_le_r t) (η e) ⟨k.1, lt_of_lt_of_le k.isLt hl_le_r⟩) (y k).1) =
              ∏ e : Fin (2 * r), match enumS e with
                | none => (1 : ℂ)
                | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun e _ => ?_)
            cases enumS e with
            | none => simp
            | some t => exact (charG_crossing_factor hm_le_r hl_le_r t (η e) _ _ _).symm
          rw [hkerX, hkerY, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          unfold hWeight
          rw [← heq_e]
          ring
        -- Now match LHS with RHS by swapping sums!
        symm
        calc ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
              ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∑ h : Fin s → V,
                      hWeight ω η h *
                        Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                        Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η))
            = (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q), ∑ h : Fin s → V,
                    ∑ x : Fin m → V, ∑ y : Fin l → V,
                      (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                      (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                      (∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
                      (∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
                      (∏ e : Fin (2 * r), match enumS e with
                        | none => 1
                        | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun φx _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun φy _ => ?_)
                rw [mul_left_comm, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl (fun η _ => ?_)
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun h _ => hfactor_η η h φx φy)
          _ = ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                (∑ φx : Fin m → InitSlot r, ∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
                (∑ φy : Fin l → InitSlot r, ∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∏ e : Fin (2 * r), match enumS e with
                      | none => 1
                      | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) := by
                -- Swap (φx, φy, η) inside (h, x, y)!
                have hswap1 :
                    ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
                      ∑ η : Fin (2 * r) → (Fin n → ZMod q), ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                        (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                        (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                        (∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
                        (∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
                        (∏ e : Fin (2 * r), match enumS e with
                          | none => 1
                          | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) =
                    ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                      ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r, ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                        (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                        (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                        (∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)) *
                        (∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)) *
                        (∏ e : Fin (2 * r), match enumS e with
                          | none => 1
                          | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)) := by
                  rw [show ∀ (F : (Fin m → InitSlot r) → (Fin l → InitSlot r) → (Fin (2 * r) → (Fin n → ZMod q)) →
                        (Fin s → V) → (Fin m → V) → (Fin l → V) → ℂ),
                      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
                      (∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, F a b c d e f) from fun F => by
                    calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f
                        = ∑ p : ((Fin m → InitSlot r) × (Fin l → InitSlot r)) × (Fin (2 * r) → (Fin n → ZMod q)),
                            ∑ q' : ((Fin s → V) × (Fin m → V)) × (Fin l → V),
                              F p.1.1 p.1.2 p.2 q'.1.1 q'.1.2 q'.2 := by
                            simp only [Fintype.sum_prod_type]
                      _ = ∑ q' : ((Fin s → V) × (Fin m → V)) × (Fin l → V),
                            ∑ p : ((Fin m → InitSlot r) × (Fin l → InitSlot r)) × (Fin (2 * r) → (Fin n → ZMod q)),
                              F p.1.1 p.1.2 p.2 q'.1.1 q'.1.2 q'.2 := Finset.sum_comm
                      _ = _ := by simp only [Fintype.sum_prod_type]]
                rw [hswap1, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun h _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun y _ => ?_)
                let C0 : ℂ := (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                    (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ))
                let FX : (Fin m → InitSlot r) → ℂ := fun φx =>
                    ∏ j : Fin m, (fCoef (φx j) * charG (slotFreq (φx j) ω) (x j).1)
                let FY : (Fin l → InitSlot r) → ℂ := fun φy =>
                    ∏ k : Fin l, (fCoef (φy k) * charG (slotFreq (φy k) ω) (y k).1)
                let FE : (Fin (2 * r) → (Fin n → ZMod q)) → ℂ := fun η =>
                    ∏ e : Fin (2 * r), match enumS e with
                      | none => 1
                      | some t => charG (η e) (∑ p : Slot s m l, (crossingVec q t p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p)
                change (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                    ∑ φx, ∑ φy, ∑ η, C0 * FX φx * FY φy * FE η =
                  C0 * (∑ φx, FX φx) * (∑ φy, FY φy) *
                    ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ * ∑ η, FE η)
                have hfac_inner : ∑ φx, ∑ φy, ∑ η, C0 * FX φx * FY φy * FE η =
                    C0 * (∑ φx, FX φx) * (∑ φy, FY φy) * (∑ η, FE η) := by
                  calc ∑ φx, ∑ φy, ∑ η, C0 * FX φx * FY φy * FE η
                      = ∑ φx, ∑ φy, (C0 * FX φx * FY φy) * ∑ η, FE η :=
                          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm))
                    _ = (∑ φx, ∑ φy, C0 * FX φx * FY φy) * ∑ η, FE η := by
                          simp_rw [← Finset.sum_mul]
                    _ = (∑ φx, (C0 * FX φx) * ∑ φy, FY φy) * ∑ η, FE η := by
                          congr 1; exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
                    _ = ((∑ φx, C0 * FX φx) * ∑ φy, FY φy) * ∑ η, FE η := by
                          rw [← Finset.sum_mul]
                    _ = (C0 * (∑ φx, FX φx) * ∑ φy, FY φy) * ∑ η, FE η := by
                          rw [← Finset.mul_sum]
                rw [hfac_inner]
                ring
          _ = _ := by
                refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_)))
                rw [← hind_char h x y,
                    (Fintype.prod_sum (fun (j : Fin m) (ch : InitSlot r) => fCoef ch * charG (slotFreq ch ω) (x j).1)).symm,
                    (Fintype.prod_sum (fun (k : Fin l) (ch : InitSlot r) => fCoef ch * charG (slotFreq ch ω) (y k).1)).symm]
                simp_rw [← hf_expand ω]
      calc ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) * _
          = ∑ ω : Fin r → (Fin n → ZMod q),
              ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
                (domLaw r (Fin n → ZMod q) ω : ℂ) *
                  (((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
                    ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                      ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                        ∑ h : Fin s → V,
                          hWeight ω η h *
                            Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                            Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η))) := by
              refine Finset.sum_congr rfl (fun ω _ => ?_)
              rw [hinner_ω ω, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun φx _ => Finset.mul_sum _ _ _)
        _ = ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
              ∑ ω : Fin r → (Fin n → ZMod q),
                (domLaw r (Fin n → ZMod q) ω : ℂ) *
                  (((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
                    ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                      ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                        ∑ h : Fin s → V,
                          hWeight ω η h *
                            Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                            Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η))) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun φx _ => Finset.sum_comm)
        _ = _ := by
              refine Finset.sum_congr rfl (fun φx _ => Finset.sum_congr rfl (fun φy _ => ?_))
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ω _ => by ring)
    rw [hexpand_S]
    calc ‖∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            ((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k))) *
              ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∑ h : Fin s → V,
                      hWeight ω η h *
                        Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                        Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η))‖
        ≤ ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            ‖((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k)))‖ *
              ‖∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
                ((Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                  ∑ η : Fin (2 * r) → (Fin n → ZMod q),
                    ∑ h : Fin s → V,
                      hWeight ω η h *
                        Tsum (m := m) a r (by omega) h (evalKernel (makeSpecX φx) ω η) *
                        Tsum (m := l) a r (by omega) h (evalKernel (makeSpecY φy) ω η))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun φx _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun φy _ => ?_))
          rw [norm_mul]
      _ ≤ ∑ φx : Fin m → InitSlot r, ∑ φy : Fin l → InitSlot r,
            ‖((∏ j : Fin m, fCoef (φx j)) * (∏ k : Fin l, fCoef (φy k)))‖ *
              ((2 : ℝ) ^ r * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
                (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) :=
          Finset.sum_le_sum (fun φx _ => Finset.sum_le_sum (fun φy _ =>
            mul_le_mul_of_nonneg_left (hphi_bound φx φy) (norm_nonneg _)))
      _ = (∑ φx : Fin m → InitSlot r, ∏ j : Fin m, ‖fCoef (φx j)‖) *
          (∑ φy : Fin l → InitSlot r, ∏ k : Fin l, ‖fCoef (φy k)‖) *
          ((2 : ℝ) ^ r * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
            (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) := by
          simp_rw [norm_mul, norm_prod, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ (2 * r) *
          ((2 : ℝ) ^ r * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
            (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) := by
          have hL1x : ∑ φx : Fin m → InitSlot r, ∏ j : Fin m, ‖fCoef (φx j)‖ ≤ (2 : ℝ) ^ m := by
            rw [(Fintype.prod_sum (fun (_ : Fin m) (ch : InitSlot r) => ‖fCoef ch‖)).symm]
            calc ∏ _j : Fin m, ∑ ch : InitSlot r, ‖fCoef ch‖
                ≤ ∏ _j : Fin m, (2 : ℝ) := prod_le_prod_real' _ _ _ (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (fun _ _ => hfCoef_L1)
              _ = (2 : ℝ) ^ m := by simp
          have hL1y : ∑ φy : Fin l → InitSlot r, ∏ k : Fin l, ‖fCoef (φy k)‖ ≤ (2 : ℝ) ^ l := by
            rw [(Fintype.prod_sum (fun (_ : Fin l) (ch : InitSlot r) => ‖fCoef ch‖)).symm]
            calc ∏ _k : Fin l, ∑ ch : InitSlot r, ‖fCoef ch‖
                ≤ ∏ _k : Fin l, (2 : ℝ) := prod_le_prod_real' _ _ _ (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (fun _ _ => hfCoef_L1)
              _ = (2 : ℝ) ^ l := by simp
          have hprod_le : (∑ φx : Fin m → InitSlot r, ∏ j : Fin m, ‖fCoef (φx j)‖) *
              (∑ φy : Fin l → InitSlot r, ∏ k : Fin l, ‖fCoef (φy k)‖) ≤ (2 : ℝ) ^ (2 * r) := by
            calc _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ l :=
                  mul_le_mul hL1x hL1y (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))) (by positivity)
              _ = (2 : ℝ) ^ (m + l) := (pow_add 2 m l).symm
              _ ≤ (2 : ℝ) ^ (2 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hrest_nn : 0 ≤ (2 : ℝ) ^ r * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
              (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q := by positivity
          exact mul_le_mul_of_nonneg_right hprod_le hrest_nn
      _ = _ := by
          rw [show (2 : ℝ) ^ (3 * r) = (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r by rw [← pow_add]; congr 1; omega]
          ring
  -- Step 2: Combine Lemma 4 + hS_bound over S ∈ surv, average over (tIdx, ζ), and multiply by p^{-s}/(s!m!l!)!
  have hinner_tζ : ∀ (tIdx : Fin (r + 1)) (ζ : Fin r → Fin 4),
      |∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
        ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
          if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
              (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
              (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
              (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
          else 0| ≤
      (U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
        (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q := by
    intro tIdx ζ
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    have hCeq :
        ((∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) *
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
              bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
                (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
            else 0 : ℝ) : ℂ) =
        ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
          ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℂ) *
            ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
              (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
              (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
              (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                then (1 : ℂ) else 0) := by
      push_cast
      have hterm : ∀ ω (h : Fin s → V) (x : Fin m → V) (y : Fin l → V),
          (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
              (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ))
          else 0) =
          ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
            ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
              (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
              (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                then (1 : ℂ) else 0)) := by
        intro ω h x y
        by_cases hnz : bTuple a (p_rat r : ℝ) r h x = 0 ∨ bTuple a (p_rat r : ℝ) r h y = 0
        · rcases hnz with h0 | h0 <;> simp [h0]
        · push Not at hnz
          have hinjx : Function.Injective (Fin.append h x) := by
            by_contra hc; unfold bTuple at hnz; simp [hc] at hnz
          have hinjy : Function.Injective (Fin.append h y) := by
            by_contra hc; unfold bTuple at hnz; simp [hc] at hnz
          have hactI : ¬ has3AP (tupleSet h ∪ tupleSet x) := by
            intro h3; apply hnz.1; unfold bTuple; simp [ha_act _ h3]
          have hactJ : ¬ has3AP (tupleSet h ∪ tupleSet y) := by
            intro h3; apply hnz.2; unfold bTuple; simp [ha_act _ h3]
          let z : Fin (s + (m + l)) → (Fin n → ZMod q) := fun idx0 =>
            slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) (eSlot.symm idx0)
          have heval_eq : ∀ i : Fin (Fintype.card (CrossingTriple s m l)),
              evalLinForm (vecs i) z =
              ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p := by
            intro i
            unfold evalLinForm vecs z
            exact (Fintype.sum_equiv eSlot _ _ (fun p => by simp)).symm
          have hiff : has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) ↔
              ∃ i : Fin (Fintype.card (CrossingTriple s m l)), evalLinForm (vecs i) z = 0 := by
            rw [crossing_iff_exists_triple hq2 h x y hinjx hinjy hactI hactJ]
            constructor
            · rintro ⟨t, ht⟩; exact ⟨eCT.symm t, by rw [heval_eq]; simpa using ht⟩
            · rintro ⟨i, hi⟩; exact ⟨eCT i, by rwa [← heval_eq]⟩
          have hie := lemma_short_ie vecs hvecs_ne z
          have hieC :
              (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then (1 : ℂ) else 0) =
              ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
                (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                  then (1 : ℂ) else 0) := by
            have hcast : (((if ∃ i, evalLinForm (vecs i) z = 0 then (1 : ℤ) else 0 : ℤ)) : ℂ) =
                (((∑ S ∈ surv, (-1 : ℤ) ^ (S.card - 1) * (if ∀ i ∈ S, evalLinForm (vecs i) z = 0 then (1 : ℤ) else 0) : ℤ)) : ℂ) :=
              congrArg Int.cast hie
            simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
                       apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero] at hcast
            simp only [hiff]
            refine hcast.trans (Finset.sum_congr rfl (fun S _ => ?_))
            simp only [heval_eq]
          have hmul1 :
              (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
                (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ))
              else 0) =
              ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ))) *
              (if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then (1 : ℂ) else 0) := by
            split_ifs <;> ring
          rw [hmul1, hieC, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => by ring)
      have hrew_cast : ∀ (ω : Fin r → (Fin n → ZMod q)) (h : Fin s → V) (x : Fin m → V) (y : Fin l → V),
          ((if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
              (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
              (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
              (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
          else 0 : ℝ) : ℂ) =
          ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
            ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
              (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
              (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
              (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
              (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                then (1 : ℂ) else 0)) := by
        intro ω h x y
        rw [← hterm ω h x y]
        split_ifs
        · simp only [Complex.ofReal_mul, Complex.ofReal_prod]
        · simp
      simp_rw [hrew_cast]
      -- Pull ∑ S ∈ surv all the way to the outside!
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l → V))) (t := surv)]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → V))) (t := surv)]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s → V))) (t := surv)]
      have hmul_out : ∀ ω : Fin r → (Fin n → ZMod q),
          (domLaw r (Fin n → ZMod q) ω : ℂ) *
            ∑ S ∈ surv, ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
              (-1 : ℂ) ^ (S.card - 1) *
                ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
                  (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                    then (1 : ℂ) else 0)) =
          ∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) *
            ((domLaw r (Fin n → ZMod q) ω : ℂ) *
              ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
                  (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                    then (1 : ℂ) else 0)) := by
        intro ω
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        have hpullS :
            ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
              (-1 : ℂ) ^ (S.card - 1) *
                ((bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
                  (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                    then (1 : ℂ) else 0)) =
            (-1 : ℂ) ^ (S.card - 1) *
              ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                (bTuple a (p_rat r : ℝ) r h x : ℂ) * (bTuple a (p_rat r : ℝ) r h y : ℂ) *
                  (∏ i : Fin s, ((fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1) : ℝ) : ℂ)) *
                  (∏ j : Fin m, (fProfile r tIdx ζ ω (x j).1 : ℂ)) *
                  (∏ k : Fin l, (fProfile r tIdx ζ ω (y k).1 : ℂ)) *
                  (if ∀ i ∈ S, ∑ p : Slot s m l, (crossingVec q (eCT i) p) • slotVal (fun u => (h u).1) (fun u => (x u).1) (fun u => (y u).1) p = 0
                    then (1 : ℂ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
        rw [hpullS]
        ring
      simp_rw [hmul_out]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun S _ => by
        rw [Finset.mul_sum]
        push_cast
        rfl)
    rw [hCeq]
    calc ‖∑ S ∈ surv, (-1 : ℂ) ^ (S.card - 1) * _‖
        ≤ ∑ S ∈ surv, ‖(-1 : ℂ) ^ (S.card - 1) * _‖ := norm_sum_le _ _
      _ ≤ ∑ _S ∈ surv,
            ((2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
              (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact hS_bound tIdx ζ S hS
      _ = (surv.card : ℝ) * ((2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
            (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) := by simp
      _ ≤ (U_const r : ℝ) * ((2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
            (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) :=
          mul_le_mul_of_nonneg_right hsurv_card (by positivity)
      _ = _ := by ring
  -- Average hinner_tζ over (tIdx, ζ) and cancel p^{-s} * p^s!
  have hexp_abs :
      |expectAll r (fun tIdx ζ ω =>
        ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
          if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
            bTuple a (p_rat r : ℝ) r h x * bTuple a (p_rat r : ℝ) r h y *
              (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
              (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
              (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
          else 0)| ≤
      (U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
        (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q := by
    unfold expectAll
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹) *
            |∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q), _|
        ≤ ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹) *
            ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4,
              |∑ ω : Fin r → (Fin n → ZMod q), _| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ((r + 1 : ℝ)⁻¹ * (4 ^ r : ℝ)⁻¹) *
            ∑ _tIdx : Fin (r + 1), ∑ _ζ : Fin r → Fin 4,
              ((U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
                (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun tIdx _ => Finset.sum_le_sum (fun ζ _ => hinner_tζ tIdx ζ)))
            (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
                     Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h1 : (r + 1 : ℝ) ≠ 0 := by positivity
          have h2 : (4 ^ r : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [h1, h2]
  have hfac_ge1 : (1 : ℝ) ≤ (s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ) := by
    have h1 : (1 : ℝ) ≤ (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    have h2 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h3 : (1 : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
    have h12 : (1 : ℝ) ≤ (s.factorial : ℝ) * (m.factorial : ℝ) := by nlinarith
    nlinarith
  have hpref_le : ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) ≤
      ((p_rat r : ℝ) ^ s)⁻¹ :=
    div_le_self (by positivity) hfac_ge1
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ))) * |expectAll r _|
      ≤ ((p_rat r : ℝ) ^ s)⁻¹ *
          ((U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
            (p_rat r : ℝ) ^ s * Real.sqrt (p_rat r : ℝ) * Q) :=
        mul_le_mul hpref_le hexp_abs (abs_nonneg _) (by positivity)
    _ = _ := by
        have hps_ne : (p_rat r : ℝ) ^ s ≠ 0 := pow_ne_zero s hp_ne
        field_simp [hps_ne]

set_option maxHeartbeats 600000 in
/-- **Core PSD & Active Positive-Definiteness Theorem**:
    For every `r ≥ 1`, odd prime `q`, `n`, `V ⊆ F_q^n`, and real vector `a`,
    `Q_* ≥ Q / 2 ≥ 0`, with strict inequality `Q_* > 0` whenever `a` is nonzero on some active `I ∈ idx`. -/
theorem maskedMoment_psd_and_active_pd [Fact q.Prime] (hq2 : q ≠ 2)
    (V : Finset (Fin n → ZMod q)) {r : ℕ} (hr : 1 ≤ r) (a : Finset (Fin n → ZMod q) → ℝ) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    0 ≤ ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (maskedMoment r (I ∪ J) : ℝ) ∧
    ((∃ I ∈ idx, ¬ has3AP I ∧ a I ≠ 0) →
      0 < ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (maskedMoment r (I ∪ J) : ℝ)) := by
  classical
  intro idx
  have hp_pos : (0 : ℝ) < p_rat r := by exact_mod_cast p_rat_pos hr
  have hp_ne : (p_rat r : ℝ) ≠ 0 := ne_of_gt hp_pos
  -- Restrict `a` to active sets `a'` without changing the masked quadratic form!
  let a' : Finset (Fin n → ZMod q) → ℝ := fun I => if has3AP I then 0 else a I
  have ha'_act : ∀ I, has3AP I → a' I = 0 := fun I hI => by simp [a', hI]
  have hQstar_eq :
      ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (maskedMoment r (I ∪ J) : ℝ) =
      ∑ I ∈ idx, ∑ J ∈ idx, a' I * a' J * (maskedMoment r (I ∪ J) : ℝ) := by
    refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
    by_cases hI : has3AP I
    · have hIJ : has3AP (I ∪ J) := has3AP_mono Finset.subset_union_left hI
      simp [a', hI, maskedMoment_zero_of_has3AP r hIJ]
    · by_cases hJ : has3AP J
      · have hIJ : has3AP (I ∪ J) := has3AP_mono Finset.subset_union_right hJ
        simp [a', hJ, maskedMoment_zero_of_has3AP r hIJ]
      · simp [a', hI, hJ]
  rw [hQstar_eq]
  set Q := expectAll r (fun t ζ ω =>
    ∑ I ∈ idx, ∑ J ∈ idx, a' I * a' J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
  set Qstar := ∑ I ∈ idx, ∑ J ∈ idx, a' I * a' J * (maskedMoment r (I ∪ J) : ℝ)
  have hQ_nonneg : 0 ≤ Q := by
    refine expectAll_nonneg r _ (fun tIdx ζ ω => ?_)
    have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
      linarith [(fProfile_bounds hr tIdx ζ ω v).1]
    unfold uProfile
    rw [gram_overlap_identity V r hp_ne (fProfile r tIdx ζ ω) hf_ne a']
    refine Finset.sum_nonneg (fun H _ => ?_)
    have hprod_pos : 0 ≤ ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
      Finset.prod_nonneg (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
    positivity
  -- Express Q - Qstar as sum over (s, m, l) via masked_tuple_expansion
  have hdiff :
      Q - Qstar =
      ∑ s ∈ Finset.range (r + 1),
        ∑ m ∈ Finset.range (r + 1 - s),
          ∑ l ∈ Finset.range (r + 1 - s),
            ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
              expectAll r (fun tIdx ζ ω =>
                ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                  if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
                    bTuple a' (p_rat r : ℝ) r h x * bTuple a' (p_rat r : ℝ) r h y *
                      (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                      (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                      (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
                  else 0) := by
    have hQstar_exp : Qstar = expectAll r (fun t ζ ω =>
        ∑ I ∈ idx, ∑ J ∈ idx,
          if has3AP (I ∪ J) then 0 else a' I * a' J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
      unfold Qstar
      have hterm : ∀ I ∈ idx, ∀ J ∈ idx,
          a' I * a' J * (maskedMoment r (I ∪ J) : ℝ) =
          expectAll r (fun t ζ ω =>
            if has3AP (I ∪ J) then 0 else a' I * a' J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) := by
        intro I _ J _
        by_cases hIJ : has3AP (I ∪ J)
        · simp [hIJ, maskedMoment_zero_of_has3AP r hIJ, expectAll_const]
        · simp only [hIJ, ↓reduceIte, maskedMoment, rawMoment_eq]
          rw [expectAll_const_mul]
      rw [Finset.sum_congr rfl (fun I hI => Finset.sum_congr rfl (fun J hJ => hterm I hI J hJ))]
      -- Pull expectAll outside finite sums
      have hexp_sum : ∀ {α' : Type} (s' : Finset α')
          (F : α' → Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ),
          ∑ i ∈ s', expectAll r (F i) = expectAll r (fun t ζ ω => ∑ i ∈ s', F i t ζ ω) := by
        intro α' s' F
        induction s' using Finset.induction_on with
        | empty => simp [expectAll_const]
        | insert x s' hx ih =>
          rw [Finset.sum_insert hx, ih, ← expectAll_add]
          simp [Finset.sum_insert hx]
      have hstep1 : ∀ I ∈ idx,
          ∑ J ∈ idx, expectAll r (fun t ζ ω =>
            if has3AP (I ∪ J) then 0 else a' I * a' J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) =
          expectAll r (fun t ζ ω =>
            ∑ J ∈ idx, if has3AP (I ∪ J) then 0 else a' I * a' J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v) :=
        fun I _ => hexp_sum idx (fun J t ζ ω =>
          if has3AP (I ∪ J) then 0 else a' I * a' J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
      rw [Finset.sum_congr rfl hstep1]
      exact hexp_sum idx (fun I t ζ ω =>
        ∑ J ∈ idx, if has3AP (I ∪ J) then 0 else a' I * a' J * ∏ v ∈ I ∪ J, uProfile r t ζ ω v)
    rw [hQstar_exp, ← expectAll_sub]
    have hsub_in : ∀ tIdx ζ ω,
        (∑ I ∈ idx, ∑ J ∈ idx, a' I * a' J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v) -
        (∑ I ∈ idx, ∑ J ∈ idx, if has3AP (I ∪ J) then 0 else a' I * a' J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v) =
        ∑ I ∈ idx, ∑ J ∈ idx,
          if has3AP (I ∪ J) then a' I * a' J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v else 0 := by
      intro tIdx ζ ω
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun J _ => by split_ifs <;> ring)
    simp_rw [hsub_in]
    have htupl : ∀ tIdx ζ ω,
        (∑ I ∈ idx, ∑ J ∈ idx,
          if has3AP (I ∪ J) then a' I * a' J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v else 0) =
        ∑ s ∈ Finset.range (r + 1),
          ∑ m ∈ Finset.range (r + 1 - s),
            ∑ l ∈ Finset.range (r + 1 - s),
              ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
                ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                  if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
                    bTuple a' (p_rat r : ℝ) r h x * bTuple a' (p_rat r : ℝ) r h y *
                      (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                      (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                      (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
                  else 0 := by
      intro tIdx ζ ω
      have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
        linarith [(fProfile_bounds hr tIdx ζ ω v).1]
      exact masked_tuple_expansion V r hp_ne (fProfile r tIdx ζ ω) hf_ne a' (fun I J => has3AP (I ∪ J))
    simp_rw [htupl]
    have hexp_sum : ∀ {α' : Type} (s' : Finset α')
        (F : α' → Fin (r + 1) → (Fin r → Fin 4) → (Fin r → (Fin n → ZMod q)) → ℝ),
        expectAll r (fun t ζ ω => ∑ i ∈ s', F i t ζ ω) = ∑ i ∈ s', expectAll r (F i) := by
      intro α' s' F
      induction s' using Finset.induction_on with
      | empty => simp [expectAll_const]
      | insert x s' hx ih =>
        simp_rw [Finset.sum_insert hx]
        rw [expectAll_add, ih]
    rw [hexp_sum (Finset.range (r + 1))]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hexp_sum (Finset.range (r + 1 - s))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hexp_sum (Finset.range (r + 1 - s))]
    refine Finset.sum_congr rfl (fun l _ => expectAll_const_mul _ _ _)
  -- Bound |Q - Qstar| ≤ C_const r * √(p_rat r) * Q = Q / 2!
  have habs_diff : |Q - Qstar| ≤ Q / 2 := by
    rw [hdiff]
    let panelTerm (s m l : ℕ) : ℝ :=
      ((p_rat r : ℝ) ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) *
        expectAll r (fun tIdx ζ ω =>
          ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
            if has3AP ((tupleSet h ∪ tupleSet x) ∪ (tupleSet h ∪ tupleSet y)) then
              bTuple a' (p_rat r : ℝ) r h x * bTuple a' (p_rat r : ℝ) r h y *
                (∏ i : Fin s, fProfile r tIdx ζ ω (h i).1 * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω (h i).1)) *
                (∏ j : Fin m, fProfile r tIdx ζ ω (x j).1) *
                (∏ k : Fin l, fProfile r tIdx ζ ω (y k).1)
            else 0)
    change |∑ s ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1 - s), ∑ l ∈ Finset.range (r + 1 - s), panelTerm s m l| ≤ Q / 2
    have htri :
        |∑ s ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1 - s), ∑ l ∈ Finset.range (r + 1 - s), panelTerm s m l| ≤
        ∑ s ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1 - s), ∑ l ∈ Finset.range (r + 1 - s),
          ((U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
            Real.sqrt (p_rat r : ℝ) * Q) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s hs => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsm : s + m ≤ r := by have := Finset.mem_range.mp hm; omega
      have hsl : s + l ≤ r := by have := Finset.mem_range.mp hl; omega
      exact panel_bound hq2 hr hsm hsl a' ha'_act
    have hcnt :
        ∑ s ∈ Finset.range (r + 1), ∑ _m ∈ Finset.range (r + 1 - s), ∑ _l ∈ Finset.range (r + 1 - s), (1 : ℝ) ≤
        ((r + 1) ^ 3 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have h1 : ∀ s ∈ Finset.range (r + 1),
          ((r + 1 - s : ℕ) : ℝ) * ((r + 1 - s : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
        intro s _
        have hle : ((r + 1 - s : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (r + 1) s
        exact mul_le_mul hle hle (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc ∑ s ∈ Finset.range (r + 1), ((r + 1 - s : ℕ) : ℝ) * ((r + 1 - s : ℕ) : ℝ)
          ≤ ∑ _s ∈ Finset.range (r + 1), ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := Finset.sum_le_sum h1
        _ = ((r + 1) ^ 3 : ℝ) := by simp; ring
    have hconst_nn : 0 ≤ (U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
        Real.sqrt (p_rat r : ℝ) * Q := by positivity
    calc |∑ s ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1 - s), ∑ l ∈ Finset.range (r + 1 - s), panelTerm s m l|
        ≤ (∑ s ∈ Finset.range (r + 1), ∑ _m ∈ Finset.range (r + 1 - s), ∑ _l ∈ Finset.range (r + 1 - s), (1 : ℝ)) *
            ((U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
              Real.sqrt (p_rat r : ℝ) * Q) := by
          refine htri.trans_eq ?_
          simp_rw [Finset.sum_mul, one_mul]
      _ ≤ ((r + 1) ^ 3 : ℝ) *
            ((U_const r : ℝ) * (2 : ℝ) ^ (3 * r) * (2 * (A_const r : ℝ) * (D_const r : ℝ)) *
              Real.sqrt (p_rat r : ℝ) * Q) := mul_le_mul_of_nonneg_right hcnt hconst_nn
      _ = ((C_const r : ℝ) * Real.sqrt (p_rat r : ℝ)) * Q := by
          unfold C_const; push_cast; ring
      _ = (1 / 2 : ℝ) * Q := by rw [C_mul_sqrt_p hr]
      _ = Q / 2 := by ring
  have hQstar_ge : Q / 2 ≤ Qstar := by
    have := (abs_le.mp habs_diff).2
    linarith
  refine ⟨by linarith, fun hex => ?_⟩
  -- Active PD: pick an active I0 ∈ idx of maximal cardinality with a' I0 ≠ 0!
  have hQ_pos : 0 < Q := by
    let supp := idx.filter (fun I => a' I ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      rcases hex with ⟨I, hI, hact, hane⟩
      exact ⟨I, Finset.mem_filter.mpr ⟨hI, by simp [a', hact, hane]⟩⟩
    obtain ⟨I0, hI0_supp, hI0_max⟩ := Finset.exists_max_image supp Finset.card hsupp_ne
    have hI0_idx : I0 ∈ idx := (Finset.mem_filter.mp hI0_supp).1
    have hI0_ne : a' I0 ≠ 0 := (Finset.mem_filter.mp hI0_supp).2
    -- For EVERY (tIdx, ζ, ω), the H = I0 term in gram_overlap_identity is strictly positive!
    have hpt_pos : ∀ tIdx ζ ω,
        0 < ∑ I ∈ idx, ∑ J ∈ idx, a' I * a' J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v := by
      intro tIdx ζ ω
      have hf_ne : ∀ v ∈ V, fProfile r tIdx ζ ω v ≠ 0 := fun v _ => by
        linarith [(fProfile_bounds hr tIdx ζ ω v).1]
      unfold uProfile
      rw [gram_overlap_identity V r hp_ne (fProfile r tIdx ζ ω) hf_ne a']
      have hterm_nn : ∀ H ∈ idx,
          0 ≤ ((p_rat r : ℝ) ^ H.card)⁻¹ *
            (∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h))) *
            (∑ I ∈ idx.filter (fun I => H ⊆ I),
              ((p_rat r : ℝ) ^ I.card * a' I) * ∏ v ∈ I \ H, fProfile r tIdx ζ ω v) ^ 2 := by
        intro H _
        have hprod_pos : 0 ≤ ∏ h ∈ H, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
          Finset.prod_nonneg (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
        positivity
      have hI0_term_pos :
          0 < ((p_rat r : ℝ) ^ I0.card)⁻¹ *
            (∏ h ∈ I0, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h))) *
            (∑ I ∈ idx.filter (fun I => I0 ⊆ I),
              ((p_rat r : ℝ) ^ I.card * a' I) * ∏ v ∈ I \ I0, fProfile r tIdx ζ ω v) ^ 2 := by
        have hsum_single :
            ∑ I ∈ idx.filter (fun I => I0 ⊆ I),
              ((p_rat r : ℝ) ^ I.card * a' I) * ∏ v ∈ I \ I0, fProfile r tIdx ζ ω v =
            (p_rat r : ℝ) ^ I0.card * a' I0 := by
          rw [Finset.sum_eq_single I0]
          · simp
          · intro I hI hne
            have hIidx : I ∈ idx := (Finset.mem_filter.mp hI).1
            have hsub : I0 ⊆ I := (Finset.mem_filter.mp hI).2
            have ha0 : a' I = 0 := by
              by_contra hane
              have hle := hI0_max I (Finset.mem_filter.mpr ⟨hIidx, hane⟩)
              exact hne (Finset.eq_of_subset_of_card_le hsub hle).symm
            simp [ha0]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hI0_idx, subset_rfl⟩) hnot
        rw [hsum_single]
        have hprod_pos : 0 < ∏ h ∈ I0, (fProfile r tIdx ζ ω h * (1 - (p_rat r : ℝ) * fProfile r tIdx ζ ω h)) :=
          Finset.prod_pos (fun h _ => by linarith [(fProfile_mul_one_sub_bounds hr tIdx ζ ω h).1])
        have hsq_pos : 0 < ((p_rat r : ℝ) ^ I0.card * a' I0) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hp_ne) hI0_ne)
        positivity
      exact lt_of_lt_of_le hI0_term_pos (Finset.single_le_sum hterm_nn hI0_idx)
    -- Every term in expectAll is ≥ 0, and domLaw sums to 1 so some ω0 has domLaw ω0 > 0!
    unfold Q expectAll
    have hex_ω : ∃ ω0 : Fin r → (Fin n → ZMod q), 0 < (domLaw r (Fin n → ZMod q) ω0 : ℝ) := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) ≤ 0 :=
        Finset.sum_nonpos (fun ω _ => hall ω)
      have hsum1 : ∑ ω : Fin r → (Fin n → ZMod q), (domLaw r (Fin n → ZMod q) ω : ℝ) = 1 := by
        exact_mod_cast domLaw_sum_one (G := Fin n → ZMod q) r
      linarith
    rcases hex_ω with ⟨ω0, hω0⟩
    have hsum_pos : 0 < ∑ tIdx : Fin (r + 1), ∑ ζ : Fin r → Fin 4, ∑ ω : Fin r → (Fin n → ZMod q),
        (domLaw r (Fin n → ZMod q) ω : ℝ) *
          ∑ I ∈ idx, ∑ J ∈ idx, a' I * a' J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v := by
      refine Finset.sum_pos (fun tIdx _ => Finset.sum_pos (fun ζ _ => ?_) Finset.univ_nonempty) Finset.univ_nonempty
      refine lt_of_lt_of_le (mul_pos hω0 (hpt_pos tIdx ζ ω0)) ?_
      refine Finset.single_le_sum
        (f := fun ω => (domLaw r (Fin n → ZMod q) ω : ℝ) *
          ∑ I ∈ idx, ∑ J ∈ idx, a' I * a' J * ∏ v ∈ I ∪ J, uProfile r tIdx ζ ω v)
        (fun ω _ => ?_) (Finset.mem_univ ω0)
      have hd : (0 : ℝ) ≤ domLaw r (Fin n → ZMod q) ω := by exact_mod_cast domLaw_nonneg r ω
      exact mul_nonneg hd (le_of_lt (hpt_pos tIdx ζ ω))
    have hc1 : (0 : ℝ) < ((r : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hc2 : (0 : ℝ) < (4 ^ r : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    exact mul_pos (mul_pos hc1 hc2) hsum_pos
  linarith

end MaskedMomentAndErrorAssembly

/-!
## Headline Theorem 1: Unconditional All-Order Finite-Field Lasserre Barrier
-/

theorem unconditional_lasserre_finite_field {q n r : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hr : 1 ≤ r) (V : Finset (Fin n → ZMod q)) :
    ∃ y : Finset (Fin n → ZMod q) → ℚ,
      y ∅ = 1 ∧
      (∀ S, 0 ≤ y S) ∧
      (∀ S, has3AP S → y S = 0) ∧
      (∀ a : Finset (Fin n → ZMod q) → ℝ,
        let idx := V.powerset.filter (fun I => I.card ≤ r)
        0 ≤ ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (y (I ∪ J) : ℝ)) ∧
      (∀ a : Finset (Fin n → ZMod q) → ℝ,
        let idx := V.powerset.filter (fun I => I.card ≤ r)
        (∃ I ∈ idx, ¬ has3AP I ∧ a I ≠ 0) →
          0 < ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (y (I ∪ J) : ℝ)) ∧
      (∑ v ∈ V, (y {v} : ℝ) = (c_rat r : ℝ) * (V.card : ℝ)) := by
  refine ⟨maskedMoment (q := q) (n := n) r,
    maskedMoment_empty r,
    maskedMoment_nonneg hr,
    fun S hS => maskedMoment_zero_of_has3AP r hS,
    fun a => (maskedMoment_psd_and_active_pd hq2 V hr a).1,
    fun a => (maskedMoment_psd_and_active_pd hq2 V hr a).2,
    ?_⟩
  simp_rw [maskedMoment_singleton hr]
  simp [mul_comm]

/-!
## Headline Theorem 2: Unconditional All-Order Integer Interval Lasserre Barrier for `H_k(N)`
-/

def hasIntKAP (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.1 * d ∈ S

lemma hasInt3AP_of_hasIntKAP {k : ℕ} (hk : 3 ≤ k) {S : Finset ℕ} (hS : hasIntKAP k S) :
    hasIntKAP 3 S := by
  rcases hS with ⟨a, d, hd, hmem⟩
  exact ⟨a, d, hd, fun j => hmem ⟨j.1, by omega⟩⟩

theorem unconditional_lasserre_interval {r k N : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k) :
    ∃ y : Finset ℕ → ℚ,
      y ∅ = 1 ∧
      (∀ S, 0 ≤ y S) ∧
      (∀ S, S ⊆ Finset.range N → hasIntKAP k S → y S = 0) ∧
      (∀ a : Finset ℕ → ℝ,
        let idx := (Finset.range N).powerset.filter (fun I => I.card ≤ r)
        0 ≤ ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (y (I ∪ J) : ℝ)) ∧
      (∑ v ∈ Finset.range N, (y {v} : ℝ) = (c_rat r : ℝ) * (N : ℝ)) := by
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (2 * N + 3)
  have : Fact q.Prime := ⟨hqprime⟩
  have hq2 : q ≠ 2 := by omega
  let emb : ℕ → (Fin 1 → ZMod q) := fun m _ => (m : ZMod q)
  have hemb_inj : Set.InjOn emb (Finset.range N : Set ℕ) := by
    intro a ha b hb heq
    have haN : a < N := Finset.mem_range.mp ha
    have hbN : b < N := Finset.mem_range.mp hb
    have hmod : (a : ZMod q) = (b : ZMod q) := congrFun heq 0
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  let V : Finset (Fin 1 → ZMod q) := (Finset.range N).image emb
  obtain ⟨yG, hyEmpty, hyNN, hy3AP, hyPSD, _, hySum⟩ :=
    unconditional_lasserre_finite_field (q := q) (n := 1) hq2 hr V
  refine ⟨fun S => yG (S.image emb), ?_, fun S => hyNN _, ?_, ?_, ?_⟩
  · simp [hyEmpty]
  · intro S hSN hKAP
    apply hy3AP
    rcases hasInt3AP_of_hasIntKAP hk hKAP with ⟨a, d, hd, hmem⟩
    have haS : a ∈ S := by simpa using hmem ⟨0, by omega⟩
    have hbS : a + d ∈ S := by simpa using hmem ⟨1, by omega⟩
    have hcS : a + 2 * d ∈ S := by simpa using hmem ⟨2, by omega⟩
    have haN : a < N := Finset.mem_range.mp (hSN haS)
    have hbN : a + d < N := Finset.mem_range.mp (hSN hbS)
    have hcN : a + 2 * d < N := Finset.mem_range.mp (hSN hcS)
    refine ⟨emb a, Finset.mem_image_of_mem emb haS,
            emb (a + d), Finset.mem_image_of_mem emb hbS,
            emb (a + 2 * d), Finset.mem_image_of_mem emb hcS,
            ?_, ?_, ?_, ?_⟩
    · intro h; have := hemb_inj (hSN haS) (hSN hbS) h; omega
    · intro h; have := hemb_inj (hSN haS) (hSN hcS) h; omega
    · intro h; have := hemb_inj (hSN hbS) (hSN hcS) h; omega
    · funext _; simp only [emb, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_ofNat]
      push_cast; ring
  · intro a
    dsimp only
    let idxN := (Finset.range N).powerset.filter (fun I => I.card ≤ r)
    let idxV := V.powerset.filter (fun I => I.card ≤ r)
    -- Transport `a` along the bijection `I ↦ I.image emb` from `idxN` onto `idxV`!
    let aG : Finset (Fin 1 → ZMod q) → ℝ := fun K =>
      a ((Finset.range N).filter (fun m => emb m ∈ K))
    have himg_bij : ∀ I ∈ idxN,
        (Finset.range N).filter (fun m => emb m ∈ I.image emb) = I := by
      intro I hI
      have hIN : I ⊆ Finset.range N := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      ext m
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hmN, ⟨x, hxI, hx_eq⟩⟩
        rw [← hemb_inj (hIN hxI) hmN hx_eq]
        exact hxI
      · intro hmI
        exact ⟨hIN hmI, ⟨m, hmI, rfl⟩⟩
    have hsum_eq :
        ∑ I ∈ idxN, ∑ J ∈ idxN, a I * a J * (yG ((I ∪ J).image emb) : ℝ) =
        ∑ K ∈ idxV, ∑ L ∈ idxV, aG K * aG L * (yG (K ∪ L) : ℝ) := by
      refine Finset.sum_bij (fun I _ => I.image emb) ?_ ?_ ?_ ?_
      · intro I hI
        have hIN : I ⊆ Finset.range N := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        have hIr : I.card ≤ r := (Finset.mem_filter.mp hI).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hIN), ?_⟩
        exact Finset.card_image_le.trans hIr
      · intro I1 hI1 I2 hI2 heq
        rw [← himg_bij I1 hI1, ← himg_bij I2 hI2, heq]
      · intro K hK
        have hKV : K ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
        have hKr : K.card ≤ r := (Finset.mem_filter.mp hK).2
        let I := (Finset.range N).filter (fun m => emb m ∈ K)
        have hI_img : I.image emb = K := by
          ext v
          simp only [I, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨m, ⟨_, hmK⟩, rfl⟩; exact hmK
          · intro hvK
            rcases Finset.mem_image.mp (hKV hvK) with ⟨m, hmN, rfl⟩
            exact ⟨m, ⟨hmN, hvK⟩, rfl⟩
        have hI_card : I.card = K.card := by
          rw [← hI_img, Finset.card_image_of_injOn (hemb_inj.mono (Finset.filter_subset _ _))]
        refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), by omega⟩, hI_img⟩
      · intro I hI
        refine Finset.sum_bij (fun J _ => J.image emb) ?_ ?_ ?_ ?_
        · intro J hJ
          have hJN : J ⊆ Finset.range N := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
          have hJr : J.card ≤ r := (Finset.mem_filter.mp hJ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hJN), ?_⟩
          exact Finset.card_image_le.trans hJr
        · intro J1 hJ1 J2 hJ2 heq
          rw [← himg_bij J1 hJ1, ← himg_bij J2 hJ2, heq]
        · intro L hL
          have hLV : L ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1
          have hLr : L.card ≤ r := (Finset.mem_filter.mp hL).2
          let J := (Finset.range N).filter (fun m => emb m ∈ L)
          have hJ_img : J.image emb = L := by
            ext v; simp only [J, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨m, ⟨_, hmL⟩, rfl⟩; exact hmL
            · intro hvL; rcases Finset.mem_image.mp (hLV hvL) with ⟨m, hmN, rfl⟩; exact ⟨m, ⟨hmN, hvL⟩, rfl⟩
          have hJ_card : J.card = L.card := by
            rw [← hJ_img, Finset.card_image_of_injOn (hemb_inj.mono (Finset.filter_subset _ _))]
          refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), by omega⟩, hJ_img⟩
        · intro J hJ
          simp only [aG, himg_bij I hI, himg_bij J hJ, Finset.image_union]
    rw [hsum_eq]
    exact hyPSD aG
  · have hcardV : V.card = N := by
      unfold V
      rw [Finset.card_image_of_injOn hemb_inj, Finset.card_range]
    have hsum_eq : ∑ v ∈ Finset.range N, (yG (({v} : Finset ℕ).image emb) : ℝ) =
        ∑ w ∈ V, (yG {w} : ℝ) := by
      unfold V
      rw [Finset.sum_image (fun x hx y hy h => hemb_inj hx hy h)]
      simp
    rw [hsum_eq, hySum, hcardV]

/-!
## Headline Theorem 3: Cap-Set Lasserre Degree Lower Bound `r = Ω_ρ(n / log(2n))`
-/

theorem unconditional_lasserre_capset_degree {n r : ℕ} (hr : 1 ≤ r)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (_hρ_lt : ρ < 3) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ y : Finset (Fin n → ZMod 3) → ℚ,
      y ∅ = 1 ∧
      (∀ S, 0 ≤ y S) ∧
      (∀ S, has3AP S → y S = 0) ∧
      (∀ a : Finset (Fin n → ZMod 3) → ℝ,
        let idx := (Finset.univ : Finset (Fin n → ZMod 3)).powerset.filter (fun I => I.card ≤ r)
        0 ≤ ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (y (I ∪ J) : ℝ)) ∧
      (∑ v : Fin n → ZMod 3, (y {v} : ℝ) = (c_rat r : ℝ) * (3 : ℝ) ^ n) ∧
      ((∑ v : Fin n → ZMod 3, (y {v} : ℝ)) ≤ ρ ^ n →
        (n : ℝ) * Real.log (3 / ρ) ≤ 84 * (r : ℝ) * Real.log (2 * (r : ℝ))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨y, hyE, hyNN, hy3, hyPSD, _, hySum⟩ :=
    unconditional_lasserre_finite_field (q := 3) (n := n) (by norm_num) hr Finset.univ
  have hcard : ((Finset.univ : Finset (Fin n → ZMod 3)).card : ℝ) = (3 : ℝ) ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  rw [hcard] at hySum
  refine ⟨y, hyE, hyNN, hy3, hyPSD, hySum, fun hle => ?_⟩
  rw [hySum] at hle
  have hc_pos : (0 : ℝ) < c_rat r := by exact_mod_cast c_rat_pos hr
  have hratio : (3 / ρ) ^ n ≤ 1 / (c_rat r : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hc_pos, one_mul]
    linarith
  have hlog : Real.log ((3 / ρ) ^ n) ≤ Real.log (1 / (c_rat r : ℝ)) :=
    Real.log_le_log (by positivity) hratio
  rw [Real.log_pow] at hlog
  exact hlog.trans (log_inv_c_rat_le hr)

/-!
## Headline Theorem 4: Localizing Inequalities (`r + 2 → r` Boolean Quotient Lift)
-/

/-- Evaluate the Boolean pseudoexpectation `ℒ` induced by `y` on a squarefree polynomial
    `∑ I ∈ idx, g I * X_I` multiplied by a squarefree polynomial `∑ J, h J * X_J`:
    in the Boolean quotient `X_v^2 = X_v`, `X_I * X_J = X_{I ∪ J}`. -/
def pseudoEvalPoly {α : Type*} [DecidableEq α] (y : Finset α → ℚ)
    (idx1 idx2 : Finset (Finset α)) (f1 f2 : Finset α → ℝ) : ℝ :=
  ∑ I ∈ idx1, ∑ J ∈ idx2, f1 I * f2 J * (y (I ∪ J) : ℝ)

/-- **Localizing Inequality Theorem**:
    Restricting the order-`(r + 2)` witness `y` to order `r` satisfies EVERY localizing
    inequality for 3-AP triples `e = {u, v, w}` (with `deg(g) ≤ r - 1`) AND every singleton
    localizing inequality `ℒ(X_v g^2) ≥ 0`, `ℒ((1 - X_v) g^2) ≥ 0` (with `deg(g) ≤ r`)! -/
theorem unconditional_lasserre_localizing {q n r : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hr : 1 ≤ r) (V : Finset (Fin n → ZMod q)) :
    ∃ y : Finset (Fin n → ZMod q) → ℚ,
      y ∅ = 1 ∧
      (∀ S, 0 ≤ y S) ∧
      (∀ S, has3AP S → y S = 0) ∧
      (∑ v ∈ V, (y {v} : ℝ) = (c_rat (r + 2) : ℝ) * (V.card : ℝ)) ∧
      -- 1. Order-r PSD
      (∀ g : Finset (Fin n → ZMod q) → ℝ,
        let idx := V.powerset.filter (fun I => I.card ≤ r)
        0 ≤ ∑ I ∈ idx, ∑ J ∈ idx, g I * g J * (y (I ∪ J) : ℝ)) ∧
      -- 2. Singleton localizing inequalities: ℒ(X_v g^2) ≥ 0 and ℒ((1 - X_v) g^2) ≥ 0 for deg(g) ≤ r
      (∀ v ∈ V, ∀ g : Finset (Fin n → ZMod q) → ℝ,
        let idx := V.powerset.filter (fun I => I.card ≤ r)
        0 ≤ ∑ I ∈ idx, ∑ J ∈ idx, g I * g J * (y (insert v (I ∪ J)) : ℝ) ∧
        0 ≤ ∑ I ∈ idx, ∑ J ∈ idx, g I * g J * ((y (I ∪ J) : ℝ) - (y (insert v (I ∪ J)) : ℝ))) ∧
      -- 3. 3-AP edge localizing inequality: ℒ((2 - X_a - X_b - X_c) g^2) ≥ 0 for deg(g) ≤ r - 1!
      (∀ e : Finset (Fin n → ZMod q), e ⊆ V → e.card = 3 → has3AP e →
        ∀ g : Finset (Fin n → ZMod q) → ℝ,
          let idx := V.powerset.filter (fun I => I.card ≤ r - 1)
          0 ≤ ∑ I ∈ idx, ∑ J ∈ idx, g I * g J *
            (2 * (y (I ∪ J) : ℝ) - ∑ v ∈ e, (y (insert v (I ∪ J)) : ℝ))) := by
  classical
  obtain ⟨y, hyE, hyNN, hy3, hyPSD_r2, _, hySum⟩ :=
    unconditional_lasserre_finite_field (q := q) (n := n) hq2 (by omega : 1 ≤ r + 2) V
  let idxR2 := V.powerset.filter (fun I => I.card ≤ r + 2)
  -- Helper: any polynomial supported on idxR2 satisfies ℒ(h^2) ≥ 0
  have hPSD_sub : ∀ (h : Finset (Fin n → ZMod q) → ℝ),
      0 ≤ ∑ I ∈ idxR2, ∑ J ∈ idxR2, h I * h J * (y (I ∪ J) : ℝ) := hyPSD_r2
  -- Helper: for any T ⊆ e ⊆ V (e.card ≤ 3) and g supported on deg ≤ r - 1,
  -- δ_T(X) = ∏_{v ∈ T} X_v * ∏_{v ∈ e \ T} (1 - X_v) = ∑_{A ⊆ e \ T} (-1)^|A| X_{T ∪ A}
  -- has ℒ((g * δ_T)^2) ≥ 0 AND equals ∑_{I, J} g I * g J * (if (I ∪ J) ∩ e ⊆ ...)!
  -- Specifically, for ANY A, B ⊆ e, (g * δ_T) has squarefree expansion on idxR2!
  have hsq_delta : ∀ (e : Finset (Fin n → ZMod q)) (heV : e ⊆ V) (he3 : e.card ≤ 3)
      (T : Finset (Fin n → ZMod q)) (hTe : T ⊆ e)
      (g : Finset (Fin n → ZMod q) → ℝ) (d : ℕ) (hd : d + e.card ≤ r + 2),
      let idxD := V.powerset.filter (fun I => I.card ≤ d)
      0 ≤ ∑ I ∈ idxD, ∑ J ∈ idxD, g I * g J *
        ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ) := by
    intro e heV he3 T hTe g d hd idxD
    -- Define h(K) = ∑ I ∈ idxD, ∑ A ∈ (e \ T).powerset, if I ∪ T ∪ A = K then g I * (-1)^|A| else 0
    let h : Finset (Fin n → ZMod q) → ℝ := fun K =>
      ∑ I ∈ idxD, ∑ A ∈ (e \ T).powerset,
        if I ∪ T ∪ A = K then g I * (-1 : ℝ) ^ A.card else 0
    have hmem_idxR2 : ∀ I ∈ idxD, ∀ A ∈ (e \ T).powerset, I ∪ T ∪ A ∈ idxR2 := by
      intro I hI A hA
      have hIV : I ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      have hId : I.card ≤ d := (Finset.mem_filter.mp hI).2
      have hAe : A ⊆ e := (Finset.mem_powerset.mp hA).trans Finset.sdiff_subset
      have hTA : T ∪ A ⊆ e := Finset.union_subset hTe hAe
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.union_subset (Finset.union_subset hIV (hTe.trans heV)) (hAe.trans heV)
      · calc (I ∪ T ∪ A).card = (I ∪ (T ∪ A)).card := by rw [Finset.union_assoc]
          _ ≤ I.card + (T ∪ A).card := Finset.card_union_le _ _
          _ ≤ d + e.card := Nat.add_le_add hId (Finset.card_le_card hTA)
          _ ≤ r + 2 := hd
    -- Expand ∑ K ∈ idxR2, ∑ L ∈ idxR2, h K * h L * y(K ∪ L)
    have hexpand :
        ∑ K ∈ idxR2, ∑ L ∈ idxR2, h K * h L * (y (K ∪ L) : ℝ) =
        ∑ I ∈ idxD, ∑ J ∈ idxD, g I * g J *
          ∑ A ∈ (e \ T).powerset, ∑ B ∈ (e \ T).powerset,
            (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * (y (I ∪ J ∪ T ∪ (A ∪ B)) : ℝ) := by
      unfold h
      -- Swap (K, L) inside (I, A, J, B) and collapse K = I ∪ T ∪ A, L = J ∪ T ∪ B!
      have hK : ∀ (I : Finset (Fin n → ZMod q)) (A : Finset (Fin n → ZMod q))
          (J : Finset (Fin n → ZMod q)) (B : Finset (Fin n → ZMod q)),
          I ∈ idxD → A ∈ (e \ T).powerset → J ∈ idxD → B ∈ (e \ T).powerset →
          ∑ K ∈ idxR2, ∑ L ∈ idxR2,
            (if I ∪ T ∪ A = K then g I * (-1 : ℝ) ^ A.card else 0) *
            (if J ∪ T ∪ B = L then g J * (-1 : ℝ) ^ B.card else 0) * (y (K ∪ L) : ℝ) =
          g I * g J * ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * (y (I ∪ J ∪ T ∪ (A ∪ B)) : ℝ)) := by
        intro I A J B hI hA hJ hB
        rw [Finset.sum_eq_single (I ∪ T ∪ A)]
        · rw [Finset.sum_eq_single (J ∪ T ∪ B)]
          · simp only [↓reduceIte]
            have hunion : (I ∪ T ∪ A) ∪ (J ∪ T ∪ B) = I ∪ J ∪ T ∪ (A ∪ B) := by
              ext x; simp only [Finset.mem_union]; tauto
            rw [hunion]; ring
          · intro L _ hL; simp only [Ne.symm hL, ↓reduceIte, mul_zero, zero_mul]
          · intro hnot; exact absurd (hmem_idxR2 J hJ B hB) hnot
        · intro K _ hK
          refine Finset.sum_eq_zero (fun L _ => by simp only [Ne.symm hK, ↓reduceIte, zero_mul])
        · intro hnot; exact absurd (hmem_idxR2 I hI A hA) hnot
      have h1 :
          ∑ K ∈ idxR2, ∑ L ∈ idxR2,
            (∑ I ∈ idxD, ∑ A ∈ (e \ T).powerset, if I ∪ T ∪ A = K then g I * (-1 : ℝ) ^ A.card else 0) *
            (∑ J ∈ idxD, ∑ B ∈ (e \ T).powerset, if J ∪ T ∪ B = L then g J * (-1 : ℝ) ^ B.card else 0) * (y (K ∪ L) : ℝ) =
          ∑ K ∈ idxR2, ∑ L ∈ idxR2,
            ∑ I ∈ idxD, ∑ A ∈ (e \ T).powerset,
              ∑ J ∈ idxD, ∑ B ∈ (e \ T).powerset,
                (if I ∪ T ∪ A = K then g I * (-1 : ℝ) ^ A.card else 0) *
                (if J ∪ T ∪ B = L then g J * (-1 : ℝ) ^ B.card else 0) * (y (K ∪ L) : ℝ) := by
        refine Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun L _ => ?_))
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun A _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
      have hcomm :
          ∑ K ∈ idxR2, ∑ L ∈ idxR2,
            ∑ I ∈ idxD, ∑ A ∈ (e \ T).powerset,
              ∑ J ∈ idxD, ∑ B ∈ (e \ T).powerset,
                (if I ∪ T ∪ A = K then g I * (-1 : ℝ) ^ A.card else 0) *
                (if J ∪ T ∪ B = L then g J * (-1 : ℝ) ^ B.card else 0) * (y (K ∪ L) : ℝ) =
          ∑ I ∈ idxD, ∑ J ∈ idxD, ∑ A ∈ (e \ T).powerset, ∑ B ∈ (e \ T).powerset,
            ∑ K ∈ idxR2, ∑ L ∈ idxR2,
              (if I ∪ T ∪ A = K then g I * (-1 : ℝ) ^ A.card else 0) *
              (if J ∪ T ∪ B = L then g J * (-1 : ℝ) ^ B.card else 0) * (y (K ∪ L) : ℝ) := by
        let F (K L I A J B : Finset (Fin n → ZMod q)) : ℝ :=
          (if I ∪ T ∪ A = K then g I * (-1 : ℝ) ^ A.card else 0) *
          (if J ∪ T ∪ B = L then g J * (-1 : ℝ) ^ B.card else 0) * (y (K ∪ L) : ℝ)
        calc ∑ K ∈ idxR2, ∑ L ∈ idxR2, ∑ I ∈ idxD, ∑ A ∈ (e \ T).powerset, ∑ J ∈ idxD, ∑ B ∈ (e \ T).powerset, F K L I A J B
            = ∑ p ∈ idxR2 ×ˢ idxR2, ∑ q' ∈ (idxD ×ˢ (e \ T).powerset) ×ˢ (idxD ×ˢ (e \ T).powerset),
                F p.1 p.2 q'.1.1 q'.1.2 q'.2.1 q'.2.2 := by
                simp only [Finset.sum_product]
          _ = ∑ q' ∈ (idxD ×ˢ (e \ T).powerset) ×ˢ (idxD ×ˢ (e \ T).powerset), ∑ p ∈ idxR2 ×ˢ idxR2,
                F p.1 p.2 q'.1.1 q'.1.2 q'.2.1 q'.2.2 := Finset.sum_comm
          _ = ∑ I ∈ idxD, ∑ A ∈ (e \ T).powerset, ∑ J ∈ idxD, ∑ B ∈ (e \ T).powerset,
                ∑ K ∈ idxR2, ∑ L ∈ idxR2, F K L I A J B := by
                simp only [Finset.sum_product]
          _ = ∑ I ∈ idxD, ∑ J ∈ idxD, ∑ A ∈ (e \ T).powerset, ∑ B ∈ (e \ T).powerset,
                ∑ K ∈ idxR2, ∑ L ∈ idxR2, F K L I A J B :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [h1, hcomm]
      refine Finset.sum_congr rfl (fun I hI => Finset.sum_congr rfl (fun J hJ => ?_))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun A hA => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun B hB => hK I A J B hI hA hJ hB)
    -- Idempotence of δ_T: ∑_{A, B ⊆ U} (-1)^(|A|+|B|) F(A ∪ B) = ∑_{C ⊆ U} (-1)^|C| F(C)!
    have hidemp : ∀ (U : Finset (Fin n → ZMod q)) (F : Finset (Fin n → ZMod q) → ℝ),
        ∑ A ∈ U.powerset, ∑ B ∈ U.powerset, (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F (A ∪ B) =
        ∑ C ∈ U.powerset, (-1 : ℝ) ^ C.card * F C := by
      intro U F
      -- Group by C = A ∪ B; for each C, ∑_{A ∪ B = C} (-1)^(|A|+|B|) = ∏_{v ∈ C} (-1 + -1 + 1) = (-1)^|C|!
      have hpart :
          ∑ A ∈ U.powerset, ∑ B ∈ U.powerset, (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F (A ∪ B) =
          ∑ C ∈ U.powerset,
            (∑ A ∈ C.powerset, ∑ B ∈ C.powerset,
              if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card else 0) * F C := by
        have hstep : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset,
            (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F (A ∪ B) =
            ∑ C ∈ U.powerset,
              if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F C else 0 := by
          intro A hA B hB
          rw [Finset.sum_eq_single (A ∪ B)]
          · simp
          · intro C _ hC; simp [Ne.symm hC]
          · intro hnot
            exact absurd (Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))) hnot
        rw [Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B hB => hstep A hA B hB))]
        have hswapU :
            ∑ A ∈ U.powerset, ∑ B ∈ U.powerset, ∑ C ∈ U.powerset,
              (if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F C else 0) =
            ∑ C ∈ U.powerset, ∑ A ∈ U.powerset, ∑ B ∈ U.powerset,
              (if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F C else 0) := by
          calc _ = ∑ A ∈ U.powerset, ∑ C ∈ U.powerset, ∑ B ∈ U.powerset,
                (if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F C else 0) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = _ := Finset.sum_comm
        rw [hswapU]
        refine Finset.sum_congr rfl (fun C hC => ?_)
        rw [Finset.sum_mul]
        have hCU : C ⊆ U := Finset.mem_powerset.mp hC
        have hsubC : ∀ A ∈ U.powerset,
            (∑ B ∈ U.powerset, if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F C else 0) =
            if A ⊆ C then ∑ B ∈ C.powerset, if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * F C else 0 else 0 := by
          intro A _
          by_cases hAC : A ⊆ C
          · simp only [hAC, ↓reduceIte]
            symm
            refine Finset.sum_subset (Finset.powerset_mono.mpr hCU) (fun B _ hBC => ?_)
            have hne : A ∪ B ≠ C := fun heq => hBC (Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_right))
            simp [hne]
          · simp only [hAC, ↓reduceIte]
            refine Finset.sum_eq_zero (fun B _ => ?_)
            have hne : A ∪ B ≠ C := fun heq => hAC (heq ▸ Finset.subset_union_left)
            simp [hne]
        rw [Finset.sum_congr rfl hsubC, ← Finset.sum_filter]
        have hfilt : U.powerset.filter (fun A => A ⊆ C) = C.powerset := by
          ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨h.trans hCU, h⟩⟩
        rw [hfilt]
        refine Finset.sum_congr rfl (fun A _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun B _ => by split_ifs <;> ring)
      rw [hpart]
      refine Finset.sum_congr rfl (fun C _ => ?_)
      congr 1
      -- For fixed C: A ∪ B = C ↔ C \ A ⊆ B (for A, B ⊆ C)!
      -- So ∑_{B : C \ A ⊆ B ⊆ C} (-1)^|B| = (-1)^|C\A| * ∑_{D ⊆ A} (-1)^|D| = (if A = ∅ then (-1)^|C| else 0)!
      have hinnerA : ∀ A ∈ C.powerset,
          (∑ B ∈ C.powerset, if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card else 0) =
          if A = ∅ then (-1 : ℝ) ^ C.card else 0 := by
        intro A hA
        have hAC : A ⊆ C := Finset.mem_powerset.mp hA
        have hbij :
            (∑ B ∈ C.powerset, if A ∪ B = C then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card else 0) =
            ∑ D ∈ A.powerset, (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ ((C \ A).card + D.card) := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun D _ => (C \ A) ∪ D) ?_ ?_ ?_ ?_).symm
          · intro D hD
            have hDA : D ⊆ A := Finset.mem_powerset.mp hD
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset Finset.sdiff_subset (hDA.trans hAC)), ?_⟩
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          · intro D1 hD1 D2 hD2 heq
            have h1 : Disjoint (C \ A) D1 := disjoint_sdiff_self_left.mono_right (Finset.mem_powerset.mp hD1)
            have h2 : Disjoint (C \ A) D2 := disjoint_sdiff_self_left.mono_right (Finset.mem_powerset.mp hD2)
            rw [← Finset.union_sdiff_cancel_left h1, ← Finset.union_sdiff_cancel_left h2, heq]
          · intro B hB
            have hBC : B ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
            have hAB : A ∪ B = C := (Finset.mem_filter.mp hB).2
            refine ⟨B ∩ A, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
            ext x
            have hmem : x ∈ C ↔ x ∈ A ∨ x ∈ B := by rw [← hAB, Finset.mem_union]
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            constructor
            · rintro (⟨hxC, hxA⟩ | ⟨hxB, _⟩)
              · exact (hmem.mp hxC).resolve_left hxA
              · exact hxB
            · intro hxB
              by_cases hxA : x ∈ A
              · exact Or.inr ⟨hxB, hxA⟩
              · exact Or.inl ⟨hBC hxB, hxA⟩
          · intro D hD
            have hdisj : Disjoint (C \ A) D := disjoint_sdiff_self_left.mono_right (Finset.mem_powerset.mp hD)
            rw [Finset.card_union_of_disjoint hdisj]
        rw [hbij]
        have hpow_fac : ∀ D : Finset (Fin n → ZMod q),
            (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ ((C \ A).card + D.card) =
            (-1 : ℝ) ^ C.card * (-1 : ℝ) ^ D.card := fun D => by
          rw [pow_add, ← mul_assoc, ← pow_add, add_comm A.card, Finset.card_sdiff_add_card_eq_card hAC]
        simp_rw [hpow_fac, ← Finset.mul_sum]
        by_cases hA0 : A = ∅
        · subst hA0; simp
        · simp only [hA0, ↓reduceIte]
          rw [sum_powerset_neg_one_pow' A hA0, mul_zero]
      rw [Finset.sum_congr rfl hinnerA]
      simp
    have h0 := hPSD_sub h
    rw [hexpand] at h0
    refine h0.trans_eq ?_
    refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
    congr 1
    exact hidemp (e \ T) (fun C => (y (I ∪ J ∪ T ∪ C) : ℝ))
  refine ⟨y, hyE, hyNN, hy3, hySum, ?_, ?_, ?_⟩
  · -- 1. Order-r PSD
    intro g
    dsimp only
    let g' : Finset (Fin n → ZMod q) → ℝ := fun I => if I.card ≤ r then g I else 0
    have h0 := hPSD_sub g'
    refine h0.trans_eq ?_
    have hsub : V.powerset.filter (fun I => I.card ≤ r) ⊆ idxR2 := by
      intro I hI
      simp only [idxR2, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
      exact ⟨hI.1, by omega⟩
    symm
    have hinner : ∀ I ∈ V.powerset.filter (fun I => I.card ≤ r),
        ∑ J ∈ V.powerset.filter (fun J => J.card ≤ r), g I * g J * (y (I ∪ J) : ℝ) =
        ∑ J ∈ idxR2, g' I * g' J * (y (I ∪ J) : ℝ) := by
      intro I hI
      have hIr : I.card ≤ r := (Finset.mem_filter.mp hI).2
      refine Finset.sum_subset_zero_on_sdiff hsub (fun J hJ => ?_) (fun J hJ => ?_)
      · have hJidx := (Finset.mem_sdiff.mp hJ).1
        have hJnot := (Finset.mem_sdiff.mp hJ).2
        have hJr : ¬ J.card ≤ r := fun h => hJnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hJidx).1, h⟩)
        simp [g', hJr]
      · have hJr : J.card ≤ r := (Finset.mem_filter.mp hJ).2
        simp [g', hIr, hJr]
    refine Finset.sum_subset_zero_on_sdiff hsub (fun I hI => ?_) hinner
    have hIidx := (Finset.mem_sdiff.mp hI).1
    have hInot := (Finset.mem_sdiff.mp hI).2
    have hIr : ¬ I.card ≤ r := fun h => hInot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hIidx).1, h⟩)
    simp [g', hIr]
  · -- 2. Singleton localizing inequalities
    intro v hvV g
    dsimp only
    constructor
    · have h1 := hsq_delta {v} (Finset.singleton_subset_iff.mpr hvV) (by simp) {v} subset_rfl g r (by simp)
      refine h1.trans_eq ?_
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
      simp [Finset.union_singleton]
    · have h2 := hsq_delta {v} (Finset.singleton_subset_iff.mpr hvV) (by simp) ∅ (Finset.empty_subset _) g r (by simp)
      refine h2.trans_eq ?_
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
      have hpv : ({v} \ ∅ : Finset (Fin n → ZMod q)).powerset = {∅, {v}} := by
        ext s; simp only [Finset.sdiff_empty, Finset.mem_powerset, Finset.subset_singleton_iff,
                          Finset.mem_insert, Finset.mem_singleton]
      rw [hpv, Finset.sum_pair (by simp)]
      simp only [Finset.union_empty, Finset.card_empty, pow_zero, one_mul, Finset.card_singleton,
                 pow_one, Finset.union_singleton]
      ring
  · -- 3. 3-AP edge localizing inequality: 2 - ∑_{v ∈ e} X_v = ∑_{T ⊊ e} (2 - |T|) δ_T - δ_e (and δ_e vanishes!)
    intro e heV he3 heAP g
    dsimp only
    let idx := V.powerset.filter (fun I => I.card ≤ r - 1)
    -- Sum (2 - |T|) * hsq_delta(T) over T ∈ e.powerset.filter (· ≠ e)!
    have hsum_nn :
        0 ≤ ∑ T ∈ e.powerset.filter (fun T => T ≠ e),
          (2 - (T.card : ℝ)) *
            ∑ I ∈ idx, ∑ J ∈ idx, g I * g J *
              ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ) := by
      refine Finset.sum_nonneg (fun T hT => ?_)
      have hTe : T ⊆ e := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTne : T ≠ e := (Finset.mem_filter.mp hT).2
      have hTle : T.card ≤ 2 := by
        have hlt : T.card < e.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTe, hTne⟩)
        omega
      have hcoef : (0 : ℝ) ≤ 2 - (T.card : ℝ) := by
        have : (T.card : ℝ) ≤ 2 := by exact_mod_cast hTle
        linarith
      exact mul_nonneg hcoef (hsq_delta e heV (by omega) T hTe g (r - 1) (by omega))
    refine hsum_nn.trans_eq ?_
    -- Swap sums and evaluate the exact Möbius identity on `e`!
    have hreord :
        ∑ T ∈ e.powerset.filter (fun T => T ≠ e),
          (2 - (T.card : ℝ)) *
            ∑ I ∈ idx, ∑ J ∈ idx, g I * g J *
              ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ) =
        ∑ I ∈ idx, ∑ J ∈ idx,
          ∑ T ∈ e.powerset.filter (fun T => T ≠ e),
            (2 - (T.card : ℝ)) * (g I * g J *
              ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ)) := by
      calc _ = ∑ T ∈ e.powerset.filter (fun T => T ≠ e),
            ∑ I ∈ idx, ∑ J ∈ idx, (2 - (T.card : ℝ)) * (g I * g J *
              ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ)) := by
            refine Finset.sum_congr rfl (fun T _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun I _ => Finset.mul_sum _ _ _)
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun I _ => Finset.sum_comm)
    rw [hreord]
    refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
    -- Show: ∑_{T ⊊ e} (2 - |T|) * ∑_{A ⊆ e \ T} (-1)^|A| y(I ∪ J ∪ T ∪ A) = 2 y(I ∪ J) - ∑_{v ∈ e} y(insert v (I ∪ J))!
    have hkey :
        ∑ T ∈ e.powerset.filter (fun T => T ≠ e),
          (2 - (T.card : ℝ)) * (g I * g J * ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ)) =
        g I * g J * (2 * (y (I ∪ J) : ℝ) - ∑ v ∈ e, (y (insert v (I ∪ J)) : ℝ)) := by
      -- Since e is a 3-AP, the T = e term has y(I ∪ J ∪ e) = 0, so we can sum over ALL T ⊆ e!
      have hT_full : ∑ A ∈ (e \ e).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ e ∪ A) : ℝ) = 0 := by
        simp only [Finset.sdiff_self, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
                   pow_zero, one_mul, Finset.union_empty]
        have h3 : has3AP (I ∪ J ∪ e) := has3AP_mono Finset.subset_union_right heAP
        rw [hy3 _ h3]; simp
      have hadd_e :
          ∑ T ∈ e.powerset.filter (fun T => T ≠ e),
            (2 - (T.card : ℝ)) * ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ) =
          ∑ T ∈ e.powerset,
            (2 - (T.card : ℝ)) * ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ) := by
        have hsplit : e.powerset = insert e (e.powerset.filter (fun T => T ≠ e)) := by
          ext T; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
          constructor
          · intro h; by_cases hTe : T = e
            · exact Or.inl hTe
            · exact Or.inr ⟨h, hTe⟩
          · rintro (rfl | ⟨h, _⟩)
            · exact subset_rfl
            · exact h
        conv_rhs => rw [hsplit, Finset.sum_insert (by simp)]
        rw [hT_full, mul_zero, zero_add]
      have hpull :
          ∑ T ∈ e.powerset.filter (fun T => T ≠ e),
            (2 - (T.card : ℝ)) * (g I * g J * ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ)) =
          g I * g J * ∑ T ∈ e.powerset.filter (fun T => T ≠ e),
            (2 - (T.card : ℝ)) * ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T _ => by ring)
      rw [hpull, hadd_e]
      congr 1
      -- Group by S = T ∪ A ⊆ e! For each S ⊆ e, coefficient of y(I ∪ J ∪ S) is
      -- ∑_{T ⊆ S} (2 - |T|) (-1)^(|S| - |T|) = 2 * 1_{S=∅} - 1_{|S|=1}!
      have hgroup :
          ∑ T ∈ e.powerset, (2 - (T.card : ℝ)) * ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ) =
          ∑ S ∈ e.powerset, (∑ T ∈ S.powerset, (2 - (T.card : ℝ)) * (-1 : ℝ) ^ (S \ T).card) * (y (I ∪ J ∪ S) : ℝ) := by
        have h1 : ∀ T ∈ e.powerset,
            (2 - (T.card : ℝ)) * ∑ A ∈ (e \ T).powerset, (-1 : ℝ) ^ A.card * (y (I ∪ J ∪ T ∪ A) : ℝ) =
            ∑ S ∈ e.powerset,
              if T ⊆ S then (2 - (T.card : ℝ)) * (-1 : ℝ) ^ (S \ T).card * (y (I ∪ J ∪ S) : ℝ) else 0 := by
          intro T hT
          have hTe : T ⊆ e := Finset.mem_powerset.mp hT
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_bij (fun A _ => T ∪ A) ?_ ?_ ?_ ?_
          · intro A hA
            have hAe : A ⊆ e \ T := Finset.mem_powerset.mp hA
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hTe (hAe.trans Finset.sdiff_subset)), Finset.subset_union_left⟩
          · intro A1 hA1 A2 hA2 heq
            have hd1 : Disjoint T A1 := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hA1)
            have hd2 : Disjoint T A2 := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hA2)
            rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
          · intro S hS
            have hSe : S ⊆ e := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
            have hTS : T ⊆ S := (Finset.mem_filter.mp hS).2
            refine ⟨S \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSe subset_rfl), Finset.union_sdiff_of_subset hTS⟩
          · intro A hA
            have hd : Disjoint T A := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hA)
            rw [Finset.union_sdiff_cancel_left hd, Finset.union_assoc]
            ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hSe : S ⊆ e := Finset.mem_powerset.mp hS
        rw [← Finset.sum_filter, Finset.sum_mul]
        have hfilt : e.powerset.filter (fun T => T ⊆ S) = S.powerset := by
          ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨h.trans hSe, h⟩⟩
        rw [hfilt]
      rw [hgroup]
      -- Compute the Möbius coefficient for each S ⊆ e directly!
      have hmob : ∀ S : Finset (Fin n → ZMod q),
          ∑ T ∈ S.powerset, (2 - (T.card : ℝ)) * (-1 : ℝ) ^ (S \ T).card =
          (if S = ∅ then (2 : ℝ) else 0) - (if S.card = 1 then (1 : ℝ) else 0) := by
        intro S
        have hpart1 : ∑ T ∈ S.powerset, (2 : ℝ) * (-1 : ℝ) ^ (S \ T).card =
            if S = ∅ then (2 : ℝ) else 0 := by
          rw [← Finset.mul_sum]
          have hbij : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card = ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card :=
            Finset.sum_bij (fun T _ => S \ T) (fun T _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
              (fun T1 hT1 T2 hT2 heq => by
                rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT1),
                    ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT2), heq])
              (fun D hD => ⟨S \ D, Finset.mem_powerset.mpr Finset.sdiff_subset,
                Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hD)⟩)
              (fun _ _ => rfl)
          rw [hbij]
          by_cases hS0 : S = ∅
          · subst hS0; simp
          · simp only [hS0, ↓reduceIte]
            rw [sum_powerset_neg_one_pow' S hS0, mul_zero]
        have hpart2 : ∑ T ∈ S.powerset, (T.card : ℝ) * (-1 : ℝ) ^ (S \ T).card =
            if S.card = 1 then (1 : ℝ) else 0 := by
          have hswap : ∑ T ∈ S.powerset, (T.card : ℝ) * (-1 : ℝ) ^ (S \ T).card =
              ∑ v ∈ S, ∑ T ∈ S.powerset.filter (fun T => v ∈ T), (-1 : ℝ) ^ (S \ T).card := by
            have hcard_sum : ∀ T ∈ S.powerset, (T.card : ℝ) * (-1 : ℝ) ^ (S \ T).card =
                ∑ v ∈ S, if v ∈ T then (-1 : ℝ) ^ (S \ T).card else 0 := by
              intro T hT
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT), Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_congr rfl hcard_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun v _ => (Finset.sum_filter _ _).symm)
          rw [hswap]
          have hinner_v : ∀ v ∈ S,
              ∑ T ∈ S.powerset.filter (fun T => v ∈ T), (-1 : ℝ) ^ (S \ T).card =
              if S.erase v = ∅ then (1 : ℝ) else 0 := by
            intro v hvS
            have hbij : ∑ T ∈ S.powerset.filter (fun T => v ∈ T), (-1 : ℝ) ^ (S \ T).card =
                ∑ D ∈ (S.erase v).powerset, (-1 : ℝ) ^ D.card := by
              refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
              · intro T hT
                have hvT : v ∈ T := (Finset.mem_filter.mp hT).2
                refine Finset.mem_powerset.mpr (fun x hx => Finset.mem_erase.mpr ⟨?_, (Finset.mem_sdiff.mp hx).1⟩)
                intro hxv; subst hxv; exact (Finset.mem_sdiff.mp hx).2 hvT
              · intro T1 hT1 T2 hT2 heq
                rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1),
                    ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1), heq]
              · intro D hD
                have hDe : D ⊆ S.erase v := Finset.mem_powerset.mp hD
                have hDS : D ⊆ S := hDe.trans (Finset.erase_subset v S)
                have hvD : v ∉ D := fun h => (Finset.mem_erase.mp (hDe h)).1 rfl
                refine ⟨S \ D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
                  Finset.mem_sdiff.mpr ⟨hvS, hvD⟩⟩, Finset.sdiff_sdiff_eq_self hDS⟩
              · intro _ _; rfl
            rw [hbij]
            by_cases hE0 : S.erase v = ∅
            · rw [hE0]; simp
            · simp only [hE0, ↓reduceIte]
              exact sum_powerset_neg_one_pow' (S.erase v) hE0
          rw [Finset.sum_congr rfl hinner_v]
          by_cases hS1 : S.card = 1
          · rcases Finset.card_eq_one.mp hS1 with ⟨v0, rfl⟩
            simp only [Finset.sum_singleton, Finset.erase_singleton, ↓reduceIte, Finset.card_singleton]
          · simp only [hS1, ↓reduceIte]
            refine Finset.sum_eq_zero (fun v hvS => ?_)
            have hne : S.erase v ≠ ∅ := by
              intro h0
              have hc := Finset.card_erase_of_mem hvS
              rw [h0, Finset.card_empty] at hc
              have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
              omega
            simp [hne]
        have hsplit : ∑ T ∈ S.powerset, (2 - (T.card : ℝ)) * (-1 : ℝ) ^ (S \ T).card =
            (∑ T ∈ S.powerset, (2 : ℝ) * (-1 : ℝ) ^ (S \ T).card) -
            (∑ T ∈ S.powerset, (T.card : ℝ) * (-1 : ℝ) ^ (S \ T).card) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun T _ => by ring)
        rw [hsplit, hpart1, hpart2]
      simp_rw [hmob, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single ∅]
        · simp
        · intro S _ hS; simp [hS]
        · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset e)) hnot
      · simp_rw [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun S hS => Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2)) ?_ ?_ ?_ ?_
        · intro S hS
          have hSe : S ⊆ e := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hspec := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2)
          set x0 := Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2)
          have hx0S : x0 ∈ S := by rw [hspec]; exact Finset.mem_singleton_self x0
          exact hSe hx0S
        · intro S1 hS1 S2 hS2 heq
          have h1 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS1).2)
          have h2 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS2).2)
          rw [h1, h2, heq]
        · intro v hv
          refine ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv), by simp⟩, ?_⟩
          have hspec := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton v))
          exact (Finset.singleton_injective hspec).symm
        · intro S hS
          have hspec := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2)
          conv_lhs => rw [hspec]
          simp [Finset.union_singleton]
    exact hkey

end UnconditionalLasserre
