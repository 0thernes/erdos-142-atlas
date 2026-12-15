import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import UnconditionalLasserre.DominatingLaw

namespace UnconditionalLasserre

open scoped BigOperators

/-!
# Additive Characters on `F_q^n`, Parseval Identity, Rationality of `domLaw`, and Gram Overlap Expansion
-/

section AdditiveCharacters

def dotG {q n : ℕ} (x y : Fin n → ZMod q) : ZMod q :=
  ∑ i : Fin n, x i * y i

noncomputable def charZ {q : ℕ} (x : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ))

noncomputable def charG {q n : ℕ} (lam x : Fin n → ZMod q) : ℂ :=
  charZ (dotG lam x)

lemma dotG_comm {q n : ℕ} (x y : Fin n → ZMod q) : dotG x y = dotG y x := by
  unfold dotG
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma dotG_add_left {q n : ℕ} (x y z : Fin n → ZMod q) :
    dotG (x + y) z = dotG x z + dotG y z := by
  unfold dotG
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotG_add_right {q n : ℕ} (x y z : Fin n → ZMod q) :
    dotG x (y + z) = dotG x y + dotG x z := by
  rw [dotG_comm, dotG_add_left, dotG_comm y, dotG_comm z]

lemma dotG_neg_left {q n : ℕ} (x y : Fin n → ZMod q) :
    dotG (-x) y = -dotG x y := by
  unfold dotG
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dotG_neg_right {q n : ℕ} (x y : Fin n → ZMod q) :
    dotG x (-y) = -dotG x y := by
  rw [dotG_comm, dotG_neg_left, dotG_comm]

lemma dotG_zero_left {q n : ℕ} (y : Fin n → ZMod q) : dotG 0 y = 0 := by
  unfold dotG
  simp

lemma dotG_zero_right {q n : ℕ} (x : Fin n → ZMod q) : dotG x 0 = 0 := by
  unfold dotG
  simp

lemma dotG_smul_left {q n : ℕ} (c : ZMod q) (x y : Fin n → ZMod q) :
    dotG (c • x) y = c * dotG x y := by
  unfold dotG
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma dotG_zsmul_left {q n : ℕ} (c : ℤ) (x y : Fin n → ZMod q) :
    dotG (c • x) y = (c : ZMod q) * dotG x y := by
  unfold dotG
  simp only [Pi.smul_apply, zsmul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma dotG_zsmul_right {q n : ℕ} (c : ℤ) (x y : Fin n → ZMod q) :
    dotG x (c • y) = (c : ZMod q) * dotG x y := by
  rw [dotG_comm, dotG_zsmul_left, dotG_comm]

lemma charZ_zero {q : ℕ} : charZ (0 : ZMod q) = 1 := by
  unfold charZ
  simp

lemma norm_charZ {q : ℕ} (x : ZMod q) : ‖charZ x‖ = 1 := by
  unfold charZ
  have hrew :
      2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (x.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_charG {q n : ℕ} (lam x : Fin n → ZMod q) : ‖charG lam x‖ = 1 :=
  norm_charZ _

lemma charZ_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    charZ (x + y) = charZ x * charZ y := by
  unfold charZ
  rw [← Complex.exp_add]
  have hval : (x + y).val = (x.val + y.val) % q := ZMod.val_add x y
  set k : ℕ := (x.val + y.val) / q
  have hdiv : x.val + y.val = (x + y).val + q * k := by
    rw [hval]
    exact (Nat.mod_add_div (x.val + y.val) q).symm
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (q : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (q : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (q : ℂ) +
      (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hdivC : (x.val : ℂ) + (y.val : ℂ) = ((x + y).val : ℂ) + (q : ℂ) * (k : ℂ) := by
      exact_mod_cast hdiv
    calc 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (q : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (q : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (q : ℂ) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * (((x + y).val : ℂ) + (q : ℂ) * (k : ℂ)) / (q : ℂ) := by
          rw [hdivC]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (q : ℂ) +
          (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          field_simp [hqne]
          push_cast
          ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma charZ_neg {q : ℕ} [NeZero q] (x : ZMod q) :
    charZ (-x) = star (charZ x) := by
  have hmul : charZ (-x) * charZ x = 1 := by
    rw [← charZ_add, neg_add_cancel, charZ_zero]
  have hconj : star (charZ x) * charZ x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_charZ]
    norm_num
  have hne : charZ x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    norm_num at hmul
  exact mul_right_cancel₀ hne (hmul.trans hconj.symm)

lemma charZ_sum {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    charZ (∑ i ∈ s, f i) = ∏ i ∈ s, charZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charZ_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, charZ_add, ih]

lemma charG_zero_left {q n : ℕ} (x : Fin n → ZMod q) : charG 0 x = 1 := by
  unfold charG; rw [dotG_zero_left, charZ_zero]

lemma charG_zero_right {q n : ℕ} (lam : Fin n → ZMod q) : charG lam 0 = 1 := by
  unfold charG; rw [dotG_zero_right, charZ_zero]

lemma charG_add_left {q n : ℕ} [NeZero q] (lam1 lam2 x : Fin n → ZMod q) :
    charG (lam1 + lam2) x = charG lam1 x * charG lam2 x := by
  unfold charG; rw [dotG_add_left, charZ_add]

lemma charG_add_right {q n : ℕ} [NeZero q] (lam x y : Fin n → ZMod q) :
    charG lam (x + y) = charG lam x * charG lam y := by
  unfold charG; rw [dotG_add_right, charZ_add]

lemma charG_neg_left {q n : ℕ} [NeZero q] (lam x : Fin n → ZMod q) :
    charG (-lam) x = star (charG lam x) := by
  unfold charG; rw [dotG_neg_left, charZ_neg]

lemma charG_neg_right {q n : ℕ} [NeZero q] (lam x : Fin n → ZMod q) :
    charG lam (-x) = star (charG lam x) := by
  unfold charG; rw [dotG_neg_right, charZ_neg]

lemma charG_sum_left {q n : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → ZMod q) (x : Fin n → ZMod q) :
    charG (∑ i ∈ s, f i) x = ∏ i ∈ s, charG (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charG_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, charG_add_left, ih]

lemma charG_sum_right {q n : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (lam : Fin n → ZMod q) (f : ι → Fin n → ZMod q) :
    charG lam (∑ i ∈ s, f i) = ∏ i ∈ s, charG lam (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charG_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, charG_add_right, ih]

lemma charG_zsmul_left {q n : ℕ} (c : ℤ) (lam x : Fin n → ZMod q) :
    charG (c • lam) x = charG lam (c • x) := by
  unfold charG
  rw [dotG_zsmul_left, dotG_zsmul_right]

lemma charZ_one_ne_one {q : ℕ} [Fact q.Prime] : charZ (1 : ZMod q) ≠ 1 := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have : Fact (1 < q) := ⟨by omega⟩
  unfold charZ
  rw [ZMod.val_one, Nat.cast_one, mul_one]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : ℂ) = (k : ℂ) * (q : ℂ) := by
    have hmul : 2 * (Real.pi : ℂ) * Complex.I =
        ((k : ℂ) * (q : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have := congrArg (· * (q : ℂ)) hk
      rw [div_mul_cancel₀ _ hqne] at this
      linear_combination this
    exact mul_right_cancel₀ hpi (by linear_combination hmul)
  have hkint : (1 : ℤ) = k * (q : ℤ) := by
    exact_mod_cast h1
  have hdvd : (q : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hqle : q ≤ 1 := by
    have := Int.le_of_dvd (by norm_num) hdvd
    omega
  omega

lemma sum_charZ_all {q : ℕ} [Fact q.Prime] :
    ∑ a : ZMod q, charZ a = 0 := by
  have hshift : charZ (1 : ZMod q) * ∑ a : ZMod q, charZ a = ∑ a : ZMod q, charZ a := by
    rw [Finset.mul_sum]
    simp_rw [← charZ_add]
    exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod q)) _ _ (fun _ => rfl)
  have hsub : (charZ (1 : ZMod q) - 1) * ∑ a : ZMod q, charZ a = 0 := by
    linear_combination hshift
  have hne : charZ (1 : ZMod q) - 1 ≠ 0 := sub_ne_zero.mpr charZ_one_ne_one
  exact (mul_eq_zero.mp hsub).resolve_left hne

lemma sum_charZ_mul {q : ℕ} [Fact q.Prime] (x : ZMod q) :
    ∑ a : ZMod q, charZ (a * x) = if x = 0 then (q : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [charZ_zero, ZMod.card]
  · simp only [hx, ↓reduceIte]
    let e : ZMod q ≃ ZMod q := Equiv.mulRight₀ x hx
    calc ∑ a : ZMod q, charZ (a * x)
        = ∑ b : ZMod q, charZ b := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 0 := sum_charZ_all

lemma sum_charG {q n : ℕ} [Fact q.Prime] (x : Fin n → ZMod q) :
    ∑ lam : Fin n → ZMod q, charG lam x =
      if x = 0 then (Fintype.card (Fin n → ZMod q) : ℂ) else 0 := by
  have hprod :
      ∑ lam : Fin n → ZMod q, charG lam x =
      ∏ i : Fin n, ∑ a : ZMod q, charZ (a * x i) := by
    unfold charG dotG
    simp_rw [charZ_sum]
    exact (Fintype.prod_sum (fun i a => charZ (a * x i))).symm
  rw [hprod]
  simp_rw [sum_charZ_mul]
  by_cases hx : x = 0
  · subst hx
    simp [Fintype.card_pi, ZMod.card]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma avg_charG_eq_ite {q n : ℕ} [Fact q.Prime] (x : Fin n → ZMod q) :
    (Fintype.card (Fin n → ZMod q) : ℂ)⁻¹ * ∑ lam : Fin n → ZMod q, charG lam x =
      if x = 0 then 1 else 0 := by
  rw [sum_charG]
  have hne : (Fintype.card (Fin n → ZMod q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs
  · exact inv_mul_cancel₀ hne
  · simp

lemma avg_charG_smul_eq_ite {q n : ℕ} [Fact q.Prime] {c : ZMod q} (hc : c ≠ 0)
    (x : Fin n → ZMod q) :
    (Fintype.card (Fin n → ZMod q) : ℂ)⁻¹ * ∑ tau : Fin n → ZMod q, charG (c • tau) x =
      if x = 0 then 1 else 0 := by
  have heq : ∑ tau : Fin n → ZMod q, charG (c • tau) x =
      ∑ lam : Fin n → ZMod q, charG lam x := by
    let e : (Fin n → ZMod q) ≃ (Fin n → ZMod q) :=
      Equiv.piCongrRight (fun _ => Equiv.mulLeft₀ c hc)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [heq]
  exact avg_charG_eq_ite x

lemma parseval_single_slot {q n : ℕ} [Fact q.Prime] {c : ZMod q} (hc : c ≠ 0)
    (V : Finset (Fin n → ZMod q)) (lam0 : Fin n → ZMod q)
    (F : (Fin n → ZMod q) → ℂ) :
    (Fintype.card (Fin n → ZMod q) : ℝ)⁻¹ *
      ∑ tau : Fin n → ZMod q,
        ‖∑ v ∈ V, charG (lam0 + c • tau) v * F v‖ ^ 2 =
      ∑ v ∈ V, ‖F v‖ ^ 2 := by
  have hC :
      (((Fintype.card (Fin n → ZMod q) : ℝ)⁻¹ *
        ∑ tau : Fin n → ZMod q,
          ‖∑ v ∈ V, charG (lam0 + c • tau) v * F v‖ ^ 2 : ℝ) : ℂ) =
      ((∑ v ∈ V, ‖F v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnormSq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    simp_rw [hnormSq, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := V)]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    simp_rw [← Finset.mul_sum]
    have hinner :
        ∑ w ∈ V,
          (Fintype.card (Fin n → ZMod q) : ℂ)⁻¹ *
            ∑ tau : Fin n → ZMod q,
              charG (lam0 + c • tau) v * F v * (star (charG (lam0 + c • tau) w) * star (F w)) =
        F v * star (F v) := by
      have hterm : ∀ w ∈ V,
          (Fintype.card (Fin n → ZMod q) : ℂ)⁻¹ *
            ∑ tau : Fin n → ZMod q,
              charG (lam0 + c • tau) v * F v * (star (charG (lam0 + c • tau) w) * star (F w)) =
          if v = w then F v * star (F v) else 0 := by
        intro w _
        have hstep : ∀ tau : Fin n → ZMod q,
            charG (lam0 + c • tau) v * F v * (star (charG (lam0 + c • tau) w) * star (F w)) =
            (charG lam0 (v - w) * (F v * star (F w))) * charG (c • tau) (v - w) := by
          intro tau
          rw [← charG_neg_right, charG_add_left, charG_add_left, sub_eq_add_neg,
              charG_add_right lam0 v (-w), charG_add_right (c • tau) v (-w)]
          ring
        simp_rw [hstep, ← Finset.mul_sum]
        rw [mul_left_comm, avg_charG_smul_eq_ite hc (v - w)]
        by_cases hvw : v = w
        · subst hvw
          simp [charG_zero_right]
        · have hsub : v - w ≠ 0 := sub_ne_zero.mpr hvw
          simp [hvw, hsub]
      rw [Finset.sum_congr rfl hterm]
      simp [hv]
    rw [Finset.mul_sum]
    exact hinner
  exact Complex.ofReal_injective hC

/-!
## Rationality of Character Expectations under `domLaw`
-/

def initAdj {G : Type*} [AddCommGroup G] {r : ℕ}
    (init : Fin r → InitSlot r) (u : Fin r → G) (j : Fin r) : G :=
  ∑ i : Fin r,
    match init i with
    | none => 0
    | some (false, k) => if k = j then u i else 0
    | some (true, k) => if k = j then -u i else 0

def colAdj {G : Type*} [AddCommGroup G] {r : ℕ}
    (c : ColSpec r) (u : Fin r → G) : G :=
  ∑ i : Fin r, (colCoeff c i) • u i

noncomputable def charProd {q n r : ℕ} (u ω : Fin r → (Fin n → ZMod q)) : ℂ :=
  ∏ i : Fin r, charG (ω i) (u i)

lemma charProd_evalInit {q n r : ℕ} [NeZero q]
    (init : Fin r → InitSlot r) (u ω : Fin r → (Fin n → ZMod q)) :
    charProd u (evalInit init ω) = charProd (initAdj init u) ω := by
  unfold charProd evalInit initAdj
  simp_rw [charG_sum_right]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases h : init i with
  | none =>
    simp [charG_zero_left, charG_zero_right]
  | some p =>
    rcases p with ⟨sgn, k⟩
    cases sgn with
    | false =>
      have hprod : ∏ j : Fin r, charG (ω j) (if k = j then u i else 0) = charG (ω k) (u i) := by
        rw [Finset.prod_eq_single k]
        · simp
        · intro j _ hjk
          simp [Ne.symm hjk, charG_zero_right]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      exact hprod.symm
    | true =>
      have hprod : ∏ j : Fin r, charG (ω j) (if k = j then -u i else 0) = charG (-ω k) (u i) := by
        rw [Finset.prod_eq_single k]
        · simp [charG_neg_left, charG_neg_right]
        · intro j _ hjk
          simp [Ne.symm hjk, charG_zero_right]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      exact hprod.symm

lemma charProd_evalKernel_avg {q n r : ℕ} [Fact q.Prime]
    (spec : KernelSpec r) (u ω : Fin r → (Fin n → ZMod q)) :
    (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
      ∑ η : Fin (2 * r) → (Fin n → ZMod q), charProd u (evalKernel spec ω η) =
      (if ∀ e : Fin (2 * r), colAdj (spec.2 e) u = 0 then (1 : ℂ) else 0) *
        charProd (initAdj spec.1 u) ω := by
  have hfactor : ∀ η : Fin (2 * r) → (Fin n → ZMod q),
      charProd u (evalKernel spec ω η) =
      charProd (initAdj spec.1 u) ω *
        ∏ e : Fin (2 * r), charG (η e) (colAdj (spec.2 e) u) := by
    intro η
    rw [← charProd_evalInit]
    unfold charProd evalKernel evalCol colAdj
    simp_rw [charG_add_left, Finset.prod_mul_distrib]
    congr 1
    simp_rw [charG_sum_left, charG_sum_right, charG_zsmul_left]
    exact Finset.prod_comm
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [mul_left_comm]
  have hsum_prod :
      (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
        ∑ η : Fin (2 * r) → (Fin n → ZMod q),
          ∏ e : Fin (2 * r), charG (η e) (colAdj (spec.2 e) u) =
      if ∀ e : Fin (2 * r), colAdj (spec.2 e) u = 0 then (1 : ℂ) else 0 := by
    rw [(Fintype.prod_sum (fun e a => charG a (colAdj (spec.2 e) u))).symm]
    have hcard :
        (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ) =
        ∏ _e : Fin (2 * r), (Fintype.card (Fin n → ZMod q) : ℂ) := by
      simp [Fintype.card_pi]
    rw [hcard, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    simp_rw [avg_charG_eq_ite]
    by_cases hall : ∀ e : Fin (2 * r), colAdj (spec.2 e) u = 0
    · simp [hall]
    · simp only [hall, ↓reduceIte]
      push_neg at hall
      rcases hall with ⟨e, he⟩
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])
  rw [hsum_prod, mul_comm]

lemma iterDist_charProd_rat {q n r : ℕ} [Fact q.Prime] (j : ℕ)
    (u : Fin r → (Fin n → ZMod q)) :
    ∃ qval : ℚ,
      ∑ ω : Fin r → (Fin n → ZMod q),
        (iterDist (avgKernel (kernelProb (G := Fin n → ZMod q) (r := r))) j ω : ℂ) *
          charProd u ω = (qval : ℂ) := by
  induction j generalizing u with
  | zero =>
    unfold iterDist
    push_cast
    rw [← Finset.mul_sum]
    have hsum : ∑ ω : Fin r → (Fin n → ZMod q), charProd u ω =
        ∏ i : Fin r, ∑ lam : Fin n → ZMod q, charG lam (u i) := by
      unfold charProd
      exact (Fintype.prod_sum (fun i lam => charG lam (u i))).symm
    rw [hsum]
    simp_rw [sum_charG]
    by_cases hu : u = 0
    · subst hu
      refine ⟨1, ?_⟩
      simp [Fintype.card_pi]
    · refine ⟨0, ?_⟩
      have hex : ∃ i : Fin r, u i ≠ 0 := by
        by_contra h; push_neg at h; exact hu (funext h)
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
      simp
  | succ j ih =>
    simp only [iterDist]
    have hstep :
        ∑ ω' : Fin r → (Fin n → ZMod q),
          ((∑ ω, iterDist (avgKernel (kernelProb (G := Fin n → ZMod q) (r := r))) j ω *
              avgKernel (kernelProb (G := Fin n → ZMod q) (r := r)) ω ω' : ℚ) : ℂ) *
            charProd u ω' =
        ((Fintype.card (KernelSpec r) : ℚ)⁻¹ : ℂ) *
          ∑ spec : KernelSpec r,
            (if ∀ e : Fin (2 * r), colAdj (spec.2 e) u = 0 then (1 : ℂ) else 0) *
              ∑ ω : Fin r → (Fin n → ZMod q),
                (iterDist (avgKernel (kernelProb (G := Fin n → ZMod q) (r := r))) j ω : ℂ) *
                  charProd (initAdj spec.1 u) ω := by
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ ω,
          ∑ ω', (iterDist (avgKernel (kernelProb (G := Fin n → ZMod q) (r := r))) j ω : ℂ) *
              (avgKernel (kernelProb (G := Fin n → ZMod q) (r := r)) ω ω' : ℂ) *
              charProd u ω' =
          ((Fintype.card (KernelSpec r) : ℚ)⁻¹ : ℂ) *
            ∑ spec : KernelSpec r,
              (iterDist (avgKernel (kernelProb (G := Fin n → ZMod q) (r := r))) j ω : ℂ) *
                ((if ∀ e : Fin (2 * r), colAdj (spec.2 e) u = 0 then (1 : ℂ) else 0) *
                  charProd (initAdj spec.1 u) ω) := by
        intro ω
        unfold avgKernel
        push_cast
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hswap :
            ∑ ω', (∑ spec : KernelSpec r, (kernelProb spec ω ω' : ℂ)) /
                (Fintype.card (KernelSpec r) : ℂ) * charProd u ω' =
            ((Fintype.card (KernelSpec r) : ℂ))⁻¹ *
              ∑ spec : KernelSpec r,
                ∑ ω', (kernelProb spec ω ω' : ℂ) * charProd u ω' := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun spec _ => ?_)
          refine Finset.sum_congr rfl (fun ω' _ => by ring)
        rw [hswap]
        have hker : ∀ spec : KernelSpec r,
            ∑ ω', (kernelProb spec ω ω' : ℂ) * charProd u ω' =
            (if ∀ e : Fin (2 * r), colAdj (spec.2 e) u = 0 then (1 : ℂ) else 0) *
              charProd (initAdj spec.1 u) ω := by
          intro spec
          rw [← charProd_evalKernel_avg spec u ω]
          unfold kernelProb
          push_cast
          have hrew :
              ∑ ω',
                ((Finset.univ.filter (fun η : Fin (2 * r) → (Fin n → ZMod q) =>
                    evalKernel spec ω η = ω')).card : ℂ) /
                  (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ) * charProd u ω' =
              (Fintype.card (Fin (2 * r) → (Fin n → ZMod q)) : ℂ)⁻¹ *
                ∑ ω', ∑ η ∈ Finset.univ.filter (fun η => evalKernel spec ω η = ω'),
                  charProd u (evalKernel spec ω η) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ω' _ => ?_)
            have hc : ∑ η ∈ Finset.univ.filter (fun η => evalKernel spec ω η = ω'),
                charProd u (evalKernel spec ω η) =
                ((Finset.univ.filter (fun η => evalKernel spec ω η = ω')).card : ℂ) *
                  charProd u ω' := by
              calc ∑ η ∈ Finset.univ.filter (fun η => evalKernel spec ω η = ω'),
                      charProd u (evalKernel spec ω η)
                  = ∑ _η ∈ Finset.univ.filter (fun η => evalKernel spec ω η = ω'),
                      charProd u ω' := by
                    refine Finset.sum_congr rfl (fun η hη => ?_)
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
                    rw [hη]
                _ = _ := by simp [nsmul_eq_mul]
            rw [hc, div_eq_inv_mul]
            ring
          rw [hrew]
          congr 1
          rw [← Finset.sum_biUnion]
          · have huniv : Finset.univ.biUnion
                (fun ω' => Finset.univ.filter (fun η : Fin (2 * r) → (Fin n → ZMod q) =>
                  evalKernel spec ω η = ω')) = Finset.univ := by
              ext η; simp
            rw [huniv]
          · intro x _ y _ hxy
            simp only [Function.onFun, Finset.disjoint_left]
            intro η hx hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            exact hxy (hx.symm.trans hy)
        simp_rw [hker]
        rw [← mul_assoc, mul_comm (iterDist _ j ω : ℂ), mul_assoc, Finset.mul_sum]
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun spec _ => ?_)
      refine Finset.sum_congr rfl (fun ω _ => by ring)
    rw [hstep]
    choose f hf using fun spec : KernelSpec r => ih (initAdj spec.1 u)
    refine ⟨(Fintype.card (KernelSpec r) : ℚ)⁻¹ *
      ∑ spec : KernelSpec r,
        (if ∀ e : Fin (2 * r), colAdj (spec.2 e) u = 0 then (1 : ℚ) else 0) * f spec, ?_⟩
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun spec _ => ?_)
    rw [hf spec]
    split_ifs <;> simp

lemma domLaw_charProd_rat {q n r : ℕ} [Fact q.Prime]
    (u : Fin r → (Fin n → ZMod q)) :
    ∃ qval : ℚ,
      ∑ ω : Fin r → (Fin n → ZMod q),
        (domLaw r (Fin n → ZMod q) ω : ℂ) * charProd u ω = (qval : ℂ) := by
  unfold domLaw domDist unnormDom
  choose f hf using fun j => iterDist_charProd_rat (q := q) (n := n) (r := r) j u
  refine ⟨(domNormConst (Fintype.card (Fin r → (Fin n → ZMod q))))⁻¹ *
      ∑ j ∈ Finset.range (Fintype.card (Fin r → (Fin n → ZMod q)) + 1),
        (1 / 2 : ℚ) ^ j * f j, ?_⟩
  push_cast
  simp_rw [div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← hf j, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

end AdditiveCharacters

/-!
## Exact Gram Overlap Identity and Ordered-Tuple Intersection Expansion
-/

section GramOverlap

variable {α : Type*} [DecidableEq α]

lemma prod_union_intersection_expand (I J : Finset α) (u : α → ℝ)
    (hu : ∀ v ∈ I ∩ J, u v ≠ 0) :
    (∏ v ∈ I ∪ J, u v) =
      ∑ H ∈ (I ∩ J).powerset,
        (∏ h ∈ H, ((u h)⁻¹ - 1)) * (∏ v ∈ I, u v) * (∏ v ∈ J, u v) := by
  have h1 : (∏ v ∈ I ∪ J, u v) * (∏ v ∈ I ∩ J, u v) = (∏ v ∈ I, u v) * (∏ v ∈ J, u v) :=
    Finset.prod_union_inter
  have hne : (∏ v ∈ I ∩ J, u v) ≠ 0 := Finset.prod_ne_zero_iff.mpr hu
  have h2 : (∏ v ∈ I ∪ J, u v) =
      (∏ v ∈ I ∩ J, (u v)⁻¹) * (∏ v ∈ I, u v) * (∏ v ∈ J, u v) := by
    have hinv : (∏ v ∈ I ∩ J, (u v)⁻¹) * (∏ v ∈ I ∩ J, u v) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun v hv => inv_mul_cancel₀ (hu v hv))
    calc ∏ v ∈ I ∪ J, u v
        = (∏ v ∈ I ∪ J, u v) * ((∏ v ∈ I ∩ J, (u v)⁻¹) * (∏ v ∈ I ∩ J, u v)) := by rw [hinv, mul_one]
      _ = (∏ v ∈ I ∩ J, (u v)⁻¹) * ((∏ v ∈ I ∪ J, u v) * (∏ v ∈ I ∩ J, u v)) := by ring
      _ = (∏ v ∈ I ∩ J, (u v)⁻¹) * ((∏ v ∈ I, u v) * (∏ v ∈ J, u v)) := by rw [h1]
      _ = (∏ v ∈ I ∩ J, (u v)⁻¹) * (∏ v ∈ I, u v) * (∏ v ∈ J, u v) := by ring
  rw [h2]
  have hpow : ∏ v ∈ I ∩ J, (u v)⁻¹ =
      ∑ H ∈ (I ∩ J).powerset, ∏ h ∈ H, ((u h)⁻¹ - 1) := by
    have hrewrite : ∀ v ∈ I ∩ J, (u v)⁻¹ = ((u v)⁻¹ - 1) + 1 := fun v _ => by ring
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_add]
    refine Finset.sum_congr rfl (fun H _ => by simp)
  rw [hpow, Finset.sum_mul, Finset.sum_mul]

lemma term_H_rewrite {I J H : Finset α} (hHI : H ⊆ I) (hHJ : H ⊆ J)
    {p : ℝ} (hp : p ≠ 0) {f : α → ℝ} (hf : ∀ h ∈ H, f h ≠ 0) (aI aJ : ℝ) :
    aI * aJ * (∏ h ∈ H, ((p * f h)⁻¹ - 1)) * (∏ v ∈ I, (p * f v)) * (∏ v ∈ J, (p * f v)) =
      (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
        ((p ^ I.card * aI) * ∏ v ∈ I \ H, f v) *
        ((p ^ J.card * aJ) * ∏ v ∈ J \ H, f v) := by
  have hI : ∏ v ∈ I, (p * f v) = p ^ I.card * (∏ h ∈ H, f h) * (∏ v ∈ I \ H, f v) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    exact (Finset.prod_sdiff hHI).symm.trans (mul_comm _ _)
  have hJ : ∏ v ∈ J, (p * f v) = p ^ J.card * (∏ h ∈ H, f h) * (∏ v ∈ J \ H, f v) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    exact (Finset.prod_sdiff hHJ).symm.trans (mul_comm _ _)
  have hH : (∏ h ∈ H, ((p * f h)⁻¹ - 1)) * (∏ h ∈ H, f h) * (∏ h ∈ H, f h) =
      (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) := by
    rw [← Finset.prod_const, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun h hh => ?_)
    have hfh : f h ≠ 0 := hf h hh
    field_simp [hp, hfh]
  rw [hI, hJ]
  calc aI * aJ * (∏ h ∈ H, ((p * f h)⁻¹ - 1)) *
        (p ^ I.card * (∏ h ∈ H, f h) * (∏ v ∈ I \ H, f v)) *
        (p ^ J.card * (∏ h ∈ H, f h) * (∏ v ∈ J \ H, f v))
      = ((∏ h ∈ H, ((p * f h)⁻¹ - 1)) * (∏ h ∈ H, f h) * (∏ h ∈ H, f h)) *
          ((p ^ I.card * aI) * ∏ v ∈ I \ H, f v) *
          ((p ^ J.card * aJ) * ∏ v ∈ J \ H, f v) := by ring
    _ = _ := by rw [hH]

theorem gram_overlap_identity (V : Finset α) (r : ℕ) {p : ℝ} (hp : p ≠ 0)
    (f : α → ℝ) (hf : ∀ v ∈ V, f v ≠ 0) (a : Finset α → ℝ) :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (∏ v ∈ I ∪ J, (p * f v)) =
      ∑ H ∈ idx, (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
        (∑ I ∈ idx.filter (fun I => H ⊆ I), (p ^ I.card * a I) * ∏ v ∈ I \ H, f v) ^ 2 := by
  intro idx
  have hexp : ∀ I ∈ idx, ∀ J ∈ idx,
      a I * a J * (∏ v ∈ I ∪ J, (p * f v)) =
      ∑ H ∈ idx.filter (fun H => H ⊆ I ∧ H ⊆ J),
        (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
          ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
          ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v) := by
    intro I hI J hJ
    have hIV : I ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
    have hIr : I.card ≤ r := (Finset.mem_filter.mp hI).2
    have hJV : J ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
    have hu : ∀ v ∈ I ∩ J, p * f v ≠ 0 := fun v hv =>
      mul_ne_zero hp (hf v (hIV (Finset.mem_inter.mp hv).1))
    rw [prod_union_intersection_expand I J (fun v => p * f v) hu, Finset.mul_sum]
    have hset : (I ∩ J).powerset = idx.filter (fun H => H ⊆ I ∧ H ⊆ J) := by
      ext H
      simp only [idx, Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨h1.trans hIV, (Finset.card_le_card h1).trans hIr⟩, h1, h2⟩
      · intro ⟨_, h1, h2⟩
        exact ⟨h1, h2⟩
    rw [hset]
    refine Finset.sum_congr rfl (fun H hH => ?_)
    have hHI : H ⊆ I := (Finset.mem_filter.mp hH).2.1
    have hHJ : H ⊆ J := (Finset.mem_filter.mp hH).2.2
    have hfH : ∀ h ∈ H, f h ≠ 0 := fun h hh => hf h (hIV (hHI hh))
    calc a I * a J * ((∏ h ∈ H, ((p * f h)⁻¹ - 1)) * (∏ v ∈ I, (p * f v)) * (∏ v ∈ J, (p * f v)))
        = a I * a J * (∏ h ∈ H, ((p * f h)⁻¹ - 1)) * (∏ v ∈ I, (p * f v)) * (∏ v ∈ J, (p * f v)) := by ring
      _ = _ := term_H_rewrite hHI hHJ hp hfH (a I) (a J)
  calc ∑ I ∈ idx, ∑ J ∈ idx, a I * a J * (∏ v ∈ I ∪ J, (p * f v))
      = ∑ I ∈ idx, ∑ J ∈ idx, ∑ H ∈ idx,
          if H ⊆ I ∧ H ⊆ J then
            (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
              ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
              ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
          else 0 := by
        refine Finset.sum_congr rfl (fun I hI => Finset.sum_congr rfl (fun J hJ => ?_))
        rw [hexp I hI J hJ, Finset.sum_filter]
    _ = ∑ H ∈ idx, ∑ I ∈ idx, ∑ J ∈ idx,
          (if H ⊆ I ∧ H ⊆ J then
            (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
              ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
              ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
          else 0) := by
        calc ∑ I ∈ idx, ∑ J ∈ idx, ∑ H ∈ idx,
              (if H ⊆ I ∧ H ⊆ J then
                (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
                  ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
                  ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
              else 0)
            = ∑ I ∈ idx, ∑ H ∈ idx, ∑ J ∈ idx,
                (if H ⊆ I ∧ H ⊆ J then
                  (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
                    ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
                    ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
                else 0) := by
              refine Finset.sum_congr rfl (fun I _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
    _ = ∑ H ∈ idx, (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
          (∑ I ∈ idx.filter (fun I => H ⊆ I), (p ^ I.card * a I) * ∏ v ∈ I \ H, f v) ^ 2 := by
        refine Finset.sum_congr rfl (fun H _ => ?_)
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        by_cases hHI : H ⊆ I
        · simp only [hHI, true_and, ↓reduceIte]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun J _ => ?_)
          by_cases hHJ : H ⊆ J
          · simp only [hHJ, ↓reduceIte]; ring
          · simp [hHJ]
        · simp [hHI]

theorem masked_overlap_identity (V : Finset α) (r : ℕ) {p : ℝ} (hp : p ≠ 0)
    (f : α → ℝ) (hf : ∀ v ∈ V, f v ≠ 0) (a : Finset α → ℝ)
    (M : Finset α → Finset α → Prop) [DecidableRel M] :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    ∑ I ∈ idx, ∑ J ∈ idx, (if M I J then a I * a J * (∏ v ∈ I ∪ J, (p * f v)) else 0) =
      ∑ H ∈ idx, ∑ I ∈ idx.filter (fun I => H ⊆ I), ∑ J ∈ idx.filter (fun J => H ⊆ J),
        if M I J then
          (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
            ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
            ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
        else 0 := by
  intro idx
  have hexp : ∀ I ∈ idx, ∀ J ∈ idx,
      (if M I J then a I * a J * (∏ v ∈ I ∪ J, (p * f v)) else 0) =
      ∑ H ∈ idx,
        if H ⊆ I ∧ H ⊆ J then
          if M I J then
            (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
              ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
              ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
          else 0
        else 0 := by
    intro I hI J hJ
    by_cases hM : M I J
    · simp only [hM, ↓reduceIte]
      have hIV : I ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      have hIr : I.card ≤ r := (Finset.mem_filter.mp hI).2
      have hu : ∀ v ∈ I ∩ J, p * f v ≠ 0 := fun v hv =>
        mul_ne_zero hp (hf v (hIV (Finset.mem_inter.mp hv).1))
      rw [prod_union_intersection_expand I J (fun v => p * f v) hu, Finset.mul_sum]
      have hset : (I ∩ J).powerset = idx.filter (fun H => H ⊆ I ∧ H ⊆ J) := by
        ext H
        simp only [idx, Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨⟨h1.trans hIV, (Finset.card_le_card h1).trans hIr⟩, h1, h2⟩
        · intro ⟨_, h1, h2⟩
          exact ⟨h1, h2⟩
      rw [hset, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun H _ => ?_)
      by_cases hH : H ⊆ I ∧ H ⊆ J
      · simp only [hH, ↓reduceIte]
        have hfH : ∀ h ∈ H, f h ≠ 0 := fun h hh => hf h (hIV (hH.1 hh))
        calc a I * a J * ((∏ h ∈ H, ((p * f h)⁻¹ - 1)) * (∏ v ∈ I, (p * f v)) * (∏ v ∈ J, (p * f v)))
            = a I * a J * (∏ h ∈ H, ((p * f h)⁻¹ - 1)) * (∏ v ∈ I, (p * f v)) * (∏ v ∈ J, (p * f v)) := by ring
          _ = _ := term_H_rewrite hH.1 hH.2 hp hfH (a I) (a J)
      · simp [hH]
    · simp [hM]
  calc ∑ I ∈ idx, ∑ J ∈ idx, (if M I J then a I * a J * (∏ v ∈ I ∪ J, (p * f v)) else 0)
      = ∑ I ∈ idx, ∑ J ∈ idx, ∑ H ∈ idx,
          if H ⊆ I ∧ H ⊆ J then
            if M I J then
              (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
                ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
                ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
            else 0
          else 0 := Finset.sum_congr rfl (fun I hI => Finset.sum_congr rfl (fun J hJ => hexp I hI J hJ))
    _ = ∑ I ∈ idx, ∑ H ∈ idx, ∑ J ∈ idx,
          if H ⊆ I ∧ H ⊆ J then
            if M I J then
              (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
                ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
                ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
            else 0
          else 0 := Finset.sum_congr rfl (fun I _ => Finset.sum_comm)
    _ = ∑ H ∈ idx, ∑ I ∈ idx, ∑ J ∈ idx,
          if H ⊆ I ∧ H ⊆ J then
            if M I J then
              (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
                ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
                ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
            else 0
          else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun H _ => ?_)
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        by_cases hHI : H ⊆ I
        · simp only [hHI, true_and, ↓reduceIte]
          conv_rhs => rw [Finset.sum_filter]
        · simp [hHI]

def tupleSet {V : Finset α} {k : ℕ} (t : Fin k → V) : Finset α :=
  Finset.univ.image (fun i => (t i).1)

lemma tupleSet_subset {V : Finset α} {k : ℕ} (t : Fin k → V) : tupleSet t ⊆ V := by
  intro v hv
  unfold tupleSet at hv
  rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
  exact (t i).2

lemma tupleSet_card_of_inj {V : Finset α} {k : ℕ} {t : Fin k → V}
    (ht : Function.Injective t) : (tupleSet t).card = k := by
  unfold tupleSet
  rw [Finset.card_image_of_injective _ (fun i j hij => ht (Subtype.ext hij)), Finset.card_univ, Fintype.card_fin]

lemma prod_tupleSet_of_inj {V : Finset α} {k : ℕ} {t : Fin k → V}
    (ht : Function.Injective t) (g : α → ℝ) :
    ∏ i : Fin k, g (t i).1 = ∏ v ∈ tupleSet t, g v := by
  unfold tupleSet
  rw [Finset.prod_image (fun i _ j _ hij => ht (Subtype.ext hij))]

lemma card_injective_tuples_eq_factorial (V : Finset α) {k : ℕ} (S : Finset α)
    (hSV : S ⊆ V) (hSk : S.card = k) :
    (Finset.univ.filter (fun t : Fin k → V => Function.Injective t ∧ tupleSet t = S)).card =
      k.factorial := by
  let P : Set (Fin k → V) := {t | Function.Injective t ∧ tupleSet t = S}
  let e1 : (Fin k ≃ S) ≃ {t : Fin k → V // Function.Injective t ∧ tupleSet t = S} :=
    { toFun := fun e =>
        ⟨fun i => ⟨(e i).1, hSV (e i).2⟩,
         ⟨fun i j hij => e.injective (Subtype.ext (congrArg (fun x : V => x.1) hij)),
          by
            ext v
            simp only [tupleSet, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (e i).2
            · intro hv; exact ⟨e.symm ⟨v, hv⟩, by simp⟩⟩⟩
      invFun := fun ⟨t, ht_inj, ht_img⟩ =>
        Equiv.ofBijective
          (fun i => ⟨(t i).1, by rw [← ht_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
          ⟨fun i j hij => ht_inj (Subtype.ext (congrArg (fun x : S => x.1) hij)),
           fun ⟨v, hv⟩ => by
             rw [← ht_img] at hv
             rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
             exact ⟨i, Subtype.ext hi⟩⟩
      left_inv := fun e => by ext i; rfl
      right_inv := fun ⟨t, _, _⟩ => by ext i; rfl }
  have hcard1 :
      (Finset.univ.filter (fun t : Fin k → V => Function.Injective t ∧ tupleSet t = S)).card =
      Fintype.card {t : Fin k → V // Function.Injective t ∧ tupleSet t = S} := by
    rw [Fintype.card_subtype]
  rw [hcard1, ← Fintype.card_congr e1]
  have eS : S ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSk])
  have e2 : (Fin k ≃ S) ≃ Equiv.Perm (Fin k) := Equiv.equivCongr (Equiv.refl _) eS
  rw [Fintype.card_congr e2, Fintype.card_perm, Fintype.card_fin]

lemma sum_injective_tuples_eq_factorial_mul (V : Finset α) (k : ℕ) (F : Finset α → ℝ) :
    ∑ t : Fin k → V, (if Function.Injective t then F (tupleSet t) else 0) =
      (k.factorial : ℝ) * ∑ S ∈ V.powerset.filter (fun S => S.card = k), F S := by
  have hpart :
      ∑ t : Fin k → V, (if Function.Injective t then F (tupleSet t) else 0) =
      ∑ S ∈ V.powerset.filter (fun S => S.card = k),
        ∑ t ∈ Finset.univ.filter (fun t : Fin k → V => Function.Injective t ∧ tupleSet t = S),
          F (tupleSet t) := by
    rw [← Finset.sum_biUnion]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                 Finset.mem_powerset]
      constructor
      · intro ht
        exact ⟨tupleSet t, ⟨tupleSet_subset t, tupleSet_card_of_inj ht⟩, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩
        exact ht
    · intro S1 _ S2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      exact hne (ht1.2.symm.trans ht2.2)
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSV : S ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hSk : S.card = k := (Finset.mem_filter.mp hS).2
  have hconst :
      ∑ t ∈ Finset.univ.filter (fun t : Fin k → V => Function.Injective t ∧ tupleSet t = S),
        F (tupleSet t) =
      ∑ _t ∈ Finset.univ.filter (fun t : Fin k → V => Function.Injective t ∧ tupleSet t = S),
        F S := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [(Finset.mem_filter.mp ht).2.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_injective_tuples_eq_factorial V S hSV hSk]

def bTuple {V : Finset α} (a : Finset α → ℝ) (p : ℝ) (r : ℕ)
    {s m : ℕ} (h : Fin s → V) (x : Fin m → V) : ℝ :=
  if s + m ≤ r ∧ Function.Injective (Fin.append h x) then
    p ^ (s + m) * a (tupleSet h ∪ tupleSet x)
  else 0

lemma injective_append_iff {V : Finset α} {s m : ℕ} (h : Fin s → V) (x : Fin m → V) :
    Function.Injective (Fin.append h x) ↔
      Function.Injective h ∧ Function.Injective x ∧ Disjoint (tupleSet h) (tupleSet x) := by
  constructor
  · intro hinj
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, ?_⟩
    · have := hinj (show Fin.append h x (Fin.castAdd m i) = Fin.append h x (Fin.castAdd m j) by
        simpa [Fin.append_left] using hij)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · have := hinj (show Fin.append h x (Fin.natAdd s i) = Fin.append h x (Fin.natAdd s j) by
        simpa [Fin.append_right] using hij)
      have hv := congrArg Fin.val this
      simp only [Fin.val_natAdd] at hv
      exact Fin.ext (by omega)
    · rw [Finset.disjoint_left]
      intro v hvh hvx
      rcases Finset.mem_image.mp hvh with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hvx with ⟨j, _, hji⟩
      have heq : Fin.append h x (Fin.castAdd m i) = Fin.append h x (Fin.natAdd s j) := by
        simp [Fin.append_left, Fin.append_right, Subtype.ext hji.symm]
      have hidx := hinj heq
      have hlt : (Fin.castAdd m i).val < s := i.isLt
      have hge : s ≤ (Fin.natAdd s j).val := Nat.le_add_right s j.val
      rw [hidx] at hlt
      omega
  · rintro ⟨hh, hx, hdisj⟩ i j
    refine Fin.addCases (m := s) (n := m) (motive := fun i => Fin.append h x i = Fin.append h x j → i = j)
      (fun i1 => ?_) (fun i2 => ?_) i
    · refine Fin.addCases (m := s) (n := m) (motive := fun j => Fin.append h x (Fin.castAdd m i1) = Fin.append h x j → Fin.castAdd m i1 = j)
        (fun j1 => ?_) (fun j2 => ?_) j
      · intro hij'
        simp only [Fin.append_left] at hij'
        rw [hh hij']
      · intro hij'
        simp only [Fin.append_left, Fin.append_right] at hij'
        exfalso
        have hv1 : (h i1).1 ∈ tupleSet h := Finset.mem_image_of_mem _ (Finset.mem_univ i1)
        have hv2 : (h i1).1 ∈ tupleSet x := by
          rw [hij']; exact Finset.mem_image_of_mem _ (Finset.mem_univ j2)
        exact Finset.disjoint_left.mp hdisj hv1 hv2
    · refine Fin.addCases (m := s) (n := m) (motive := fun j => Fin.append h x (Fin.natAdd s i2) = Fin.append h x j → Fin.natAdd s i2 = j)
        (fun j1 => ?_) (fun j2 => ?_) j
      · intro hij'
        simp only [Fin.append_left, Fin.append_right] at hij'
        exfalso
        have hv1 : (h j1).1 ∈ tupleSet h := Finset.mem_image_of_mem _ (Finset.mem_univ j1)
        have hv2 : (h j1).1 ∈ tupleSet x := by
          rw [← hij']; exact Finset.mem_image_of_mem _ (Finset.mem_univ i2)
        exact Finset.disjoint_left.mp hdisj hv1 hv2
      · intro hij'
        simp only [Fin.append_right] at hij'
        rw [hx hij']

theorem masked_tuple_expansion (V : Finset α) (r : ℕ) {p : ℝ} (hp : p ≠ 0)
    (f : α → ℝ) (hf : ∀ v ∈ V, f v ≠ 0) (a : Finset α → ℝ)
    (M : Finset α → Finset α → Prop) [DecidableRel M] :
    let idx := V.powerset.filter (fun I => I.card ≤ r)
    ∑ I ∈ idx, ∑ J ∈ idx, (if M I J then a I * a J * (∏ v ∈ I ∪ J, (p * f v)) else 0) =
      ∑ s ∈ Finset.range (r + 1),
        ∑ m ∈ Finset.range (r + 1 - s),
          ∑ l ∈ Finset.range (r + 1 - s),
            ((p ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ))) *
              ∑ h : Fin s → V, ∑ x : Fin m → V, ∑ y : Fin l → V,
                if M (tupleSet h ∪ tupleSet x) (tupleSet h ∪ tupleSet y) then
                  bTuple a p r h x * bTuple a p r h y *
                    (∏ i : Fin s, f (h i).1 * (1 - p * f (h i).1)) *
                    (∏ j : Fin m, f (x j).1) *
                    (∏ k : Fin l, f (y k).1)
                else 0 := by
  intro idx
  rw [masked_overlap_identity V r hp f hf a M]
  have hinner_m : ∀ (H : Finset α) (hH : H ∈ idx) (s : ℕ) (hs : H.card = s)
      (m l : ℕ) (hm : s + m ≤ r) (hl : s + l ≤ r),
      ((m.factorial : ℝ) * (l.factorial : ℝ))⁻¹ *
        ∑ x : Fin m → V, ∑ y : Fin l → V,
          (if Function.Injective x ∧ Disjoint H (tupleSet x) ∧
              Function.Injective y ∧ Disjoint H (tupleSet y) ∧
              M (H ∪ tupleSet x) (H ∪ tupleSet y) then
            (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ tupleSet y)) *
              (∏ v ∈ tupleSet x, f v) * (∏ v ∈ tupleSet y, f v)
          else 0) =
      ∑ I ∈ idx.filter (fun I => H ⊆ I ∧ I.card = s + m),
        ∑ J ∈ idx.filter (fun J => H ⊆ J ∧ J.card = s + l),
          if M I J then
            ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
            ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
          else 0 := by
    intro H hH s hs m l hm hl
    have hHV : H ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
    have hstep1 :
        ∑ x : Fin m → V, ∑ y : Fin l → V,
          (if Function.Injective x ∧ Disjoint H (tupleSet x) ∧
              Function.Injective y ∧ Disjoint H (tupleSet y) ∧
              M (H ∪ tupleSet x) (H ∪ tupleSet y) then
            (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ tupleSet y)) *
              (∏ v ∈ tupleSet x, f v) * (∏ v ∈ tupleSet y, f v)
          else 0) =
        ∑ x : Fin m → V,
          if Function.Injective x then
            if Disjoint H (tupleSet x) then
              ∑ y : Fin l → V,
                if Function.Injective y then
                  if Disjoint H (tupleSet y) ∧ M (H ∪ tupleSet x) (H ∪ tupleSet y) then
                    (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ tupleSet y)) *
                      (∏ v ∈ tupleSet x, f v) * (∏ v ∈ tupleSet y, f v)
                  else 0
                else 0
            else 0
          else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : Function.Injective x <;> by_cases hdx : Disjoint H (tupleSet x)
      · simp only [hx, hdx, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hy : Function.Injective y <;> simp [hy]
      · simp [hx, hdx]
      · simp [hx, hdx]
      · simp [hx, hdx]
    rw [hstep1]
    have hstep_l :
        ∑ x : Fin m → V,
          (if Function.Injective x then
            if Disjoint H (tupleSet x) then
              ∑ y : Fin l → V,
                if Function.Injective y then
                  if Disjoint H (tupleSet y) ∧ M (H ∪ tupleSet x) (H ∪ tupleSet y) then
                    (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ tupleSet y)) *
                      (∏ v ∈ tupleSet x, f v) * (∏ v ∈ tupleSet y, f v)
                  else 0
                else 0
            else 0
          else 0) =
        ∑ x : Fin m → V,
          (if Function.Injective x then
            if Disjoint H (tupleSet x) then
              (l.factorial : ℝ) * ∑ Y ∈ V.powerset.filter (fun Y => Y.card = l),
                if Disjoint H Y ∧ M (H ∪ tupleSet x) (H ∪ Y) then
                  (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ Y)) *
                    (∏ v ∈ tupleSet x, f v) * (∏ v ∈ Y, f v)
                else 0
            else 0
          else 0) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : Function.Injective x
      · by_cases hdx : Disjoint H (tupleSet x)
        · simp only [hx, hdx, ↓reduceIte]
          exact sum_injective_tuples_eq_factorial_mul V l (fun Y =>
            if Disjoint H Y ∧ M (H ∪ tupleSet x) (H ∪ Y) then
              (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ Y)) *
                (∏ v ∈ tupleSet x, f v) * (∏ v ∈ Y, f v)
            else 0)
        · simp [hx, hdx]
      · simp [hx]
    rw [hstep_l]
    have hpull_l :
        ∑ x : Fin m → V,
          (if Function.Injective x then
            if Disjoint H (tupleSet x) then
              (l.factorial : ℝ) * ∑ Y ∈ V.powerset.filter (fun Y => Y.card = l),
                if Disjoint H Y ∧ M (H ∪ tupleSet x) (H ∪ Y) then
                  (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ Y)) *
                    (∏ v ∈ tupleSet x, f v) * (∏ v ∈ Y, f v)
                else 0
            else 0
          else 0) =
        (l.factorial : ℝ) * ∑ x : Fin m → V,
          if Function.Injective x then
            if Disjoint H (tupleSet x) then
              ∑ Y ∈ V.powerset.filter (fun Y => Y.card = l),
                if Disjoint H Y ∧ M (H ∪ tupleSet x) (H ∪ Y) then
                  (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ Y)) *
                    (∏ v ∈ tupleSet x, f v) * (∏ v ∈ Y, f v)
                else 0
            else 0
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
    rw [hpull_l, sum_injective_tuples_eq_factorial_mul V m (fun X =>
      if Disjoint H X then
        ∑ Y ∈ V.powerset.filter (fun Y => Y.card = l),
          if Disjoint H Y ∧ M (H ∪ X) (H ∪ Y) then
            (p ^ (s + m) * a (H ∪ X)) * (p ^ (s + l) * a (H ∪ Y)) *
              (∏ v ∈ X, f v) * (∏ v ∈ Y, f v)
          else 0
      else 0)]
    have hfac_ne : ((m.factorial : ℝ) * (l.factorial : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
    have hcancel :
        ((m.factorial : ℝ) * (l.factorial : ℝ))⁻¹ *
          ((l.factorial : ℝ) * ((m.factorial : ℝ) *
            ∑ X ∈ V.powerset.filter (fun X => X.card = m),
              if Disjoint H X then
                ∑ Y ∈ V.powerset.filter (fun Y => Y.card = l),
                  if Disjoint H Y ∧ M (H ∪ X) (H ∪ Y) then
                    (p ^ (s + m) * a (H ∪ X)) * (p ^ (s + l) * a (H ∪ Y)) *
                      (∏ v ∈ X, f v) * (∏ v ∈ Y, f v)
                  else 0
              else 0)) =
        ∑ X ∈ (V.powerset.filter (fun X => X.card = m)).filter (fun X => Disjoint H X),
          ∑ Y ∈ (V.powerset.filter (fun Y => Y.card = l)).filter (fun Y => Disjoint H Y),
            if M (H ∪ X) (H ∪ Y) then
              ((p ^ (s + m) * a (H ∪ X)) * ∏ v ∈ X, f v) *
              ((p ^ (s + l) * a (H ∪ Y)) * ∏ v ∈ Y, f v)
            else 0 := by
      have hmul : ((m.factorial : ℝ) * (l.factorial : ℝ))⁻¹ * ((l.factorial : ℝ) * (m.factorial : ℝ)) = 1 := by
        rw [mul_comm (l.factorial : ℝ), inv_mul_cancel₀ hfac_ne]
      rw [← mul_assoc, ← mul_assoc, mul_assoc ((m.factorial : ℝ) * (l.factorial : ℝ))⁻¹, hmul, one_mul]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun X _ => ?_)
      by_cases hX : Disjoint H X
      · simp only [hX, ↓reduceIte]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun Y _ => ?_)
        by_cases hY : Disjoint H Y
        · simp only [hY, true_and, ↓reduceIte]
          split_ifs <;> ring
        · simp [hY]
      · simp [hX]
    rw [hcancel]
    refine Finset.sum_bij (fun X _ => H ∪ X) ?_ ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset, idx] at hX ⊢
      refine ⟨⟨Finset.union_subset hHV hX.1.1, ?_⟩, Finset.subset_union_left, ?_⟩
      · rw [Finset.card_union_of_disjoint hX.2, hs, hX.1.2]; exact hm
      · rw [Finset.card_union_of_disjoint hX.2, hs, hX.1.2]
    · intro X1 hX1 X2 hX2 heq
      have hd1 : Disjoint H X1 := (Finset.mem_filter.mp hX1).2
      have hd2 : Disjoint H X2 := (Finset.mem_filter.mp hX2).2
      have h1 : (H ∪ X1) \ H = X1 := Finset.union_sdiff_cancel_left hd1
      have h2 : (H ∪ X2) \ H = X2 := Finset.union_sdiff_cancel_left hd2
      rw [← h1, ← h2, heq]
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_powerset, idx] at hI
      refine ⟨I \ H, ?_, Finset.union_sdiff_of_subset hI.2.1⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨Finset.sdiff_subset.trans hI.1.1, ?_⟩, disjoint_sdiff_self_right⟩
      rw [Finset.card_sdiff_of_subset hI.2.1, hI.2.2, hs]; omega
    · intro X hX
      have hdX : Disjoint H X := (Finset.mem_filter.mp hX).2
      have hXm : X.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2
      have hcardHX : (H ∪ X).card = s + m := by
        rw [Finset.card_union_of_disjoint hdX, hs, hXm]
      have hsdiffHX : (H ∪ X) \ H = X := Finset.union_sdiff_cancel_left hdX
      refine Finset.sum_bij (fun Y _ => H ∪ Y) ?_ ?_ ?_ ?_
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_powerset, idx] at hY ⊢
        refine ⟨⟨Finset.union_subset hHV hY.1.1, ?_⟩, Finset.subset_union_left, ?_⟩
        · rw [Finset.card_union_of_disjoint hY.2, hs, hY.1.2]; exact hl
        · rw [Finset.card_union_of_disjoint hY.2, hs, hY.1.2]
      · intro Y1 hY1 Y2 hY2 heq
        have hd1 : Disjoint H Y1 := (Finset.mem_filter.mp hY1).2
        have hd2 : Disjoint H Y2 := (Finset.mem_filter.mp hY2).2
        have h1 : (H ∪ Y1) \ H = Y1 := Finset.union_sdiff_cancel_left hd1
        have h2 : (H ∪ Y2) \ H = Y2 := Finset.union_sdiff_cancel_left hd2
        rw [← h1, ← h2, heq]
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_powerset, idx] at hJ
        refine ⟨J \ H, ?_, Finset.union_sdiff_of_subset hJ.2.1⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.sdiff_subset.trans hJ.1.1, ?_⟩, disjoint_sdiff_self_right⟩
        rw [Finset.card_sdiff_of_subset hJ.2.1, hJ.2.2, hs]; omega
      · intro Y hY
        have hdY : Disjoint H Y := (Finset.mem_filter.mp hY).2
        have hYl : Y.card = l := (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).2
        have hcardHY : (H ∪ Y).card = s + l := by
          rw [Finset.card_union_of_disjoint hdY, hs, hYl]
        have hsdiffHY : (H ∪ Y) \ H = Y := Finset.union_sdiff_cancel_left hdY
        rw [hcardHX, hcardHY, hsdiffHX, hsdiffHY]
  -- Now group the LHS sum by s = H.card, m = I.card - s, l = J.card - s
  have hgroup_H :
      ∑ H ∈ idx, ∑ I ∈ idx.filter (fun I => H ⊆ I), ∑ J ∈ idx.filter (fun J => H ⊆ J),
        (if M I J then
          (p ^ H.card)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
            ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
            ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
        else 0) =
      ∑ s ∈ Finset.range (r + 1),
        ∑ H ∈ V.powerset.filter (fun H => H.card = s),
          ∑ m ∈ Finset.range (r + 1 - s),
            ∑ l ∈ Finset.range (r + 1 - s),
              (p ^ s)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
                ∑ I ∈ idx.filter (fun I => H ⊆ I ∧ I.card = s + m),
                  ∑ J ∈ idx.filter (fun J => H ⊆ J ∧ J.card = s + l),
                    if M I J then
                      ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
                      ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
                    else 0 := by
    have hidx_part : idx = (Finset.range (r + 1)).biUnion (fun s => V.powerset.filter (fun H => H.card = s)) := by
      ext H
      simp only [idx, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨H.card, by omega, h1, rfl⟩
      · rintro ⟨s, hs, h1, h2⟩; exact ⟨h1, by omega⟩
    refine (Finset.sum_congr hidx_part (fun _ _ => rfl)).trans ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun s hs => ?_)
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      refine Finset.sum_congr rfl (fun H hH => ?_)
      have hHs : H.card = s := (Finset.mem_filter.mp hH).2
      have hI_part : idx.filter (fun I => H ⊆ I) =
          (Finset.range (r + 1 - s)).biUnion (fun m => idx.filter (fun I => H ⊆ I ∧ I.card = s + m)) := by
        ext I
        simp only [idx, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro ⟨⟨h1, h2⟩, h3⟩
          have hle : s ≤ I.card := hHs ▸ Finset.card_le_card h3
          exact ⟨I.card - s, by omega, ⟨h1, h2⟩, h3, by omega⟩
        · rintro ⟨m, hm, ⟨h1, h2⟩, h3, _⟩
          exact ⟨⟨h1, h2⟩, h3⟩
      rw [hI_part, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun m _ => ?_)
        have hJ_disj : Set.PairwiseDisjoint (Finset.range (r + 1 - s) : Set ℕ)
            (fun l => idx.filter (fun J => H ⊆ J ∧ J.card = s + l)) := by
          intro l1 _ l2 _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro J h1 h2
          have e1 := (Finset.mem_filter.mp h1).2.2
          have e2 := (Finset.mem_filter.mp h2).2.2
          exact hne (by omega)
        simp_rw [Finset.sum_biUnion hJ_disj]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [hHs]
        split_ifs <;> ring
      · intro m1 _ m2 _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro I h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.2
        have e2 := (Finset.mem_filter.mp h2).2.2
        exact hne (by omega)
    · intro s1 _ s2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro H h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
  rw [hgroup_H]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hsm : s + m ≤ r := by
    have := Finset.mem_range.mp hm; omega
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hsl : s + l ≤ r := by
    have := Finset.mem_range.mp hl; omega
  have hsub :
      ∑ H ∈ V.powerset.filter (fun H => H.card = s),
        (p ^ s)⁻¹ * (∏ h ∈ H, (f h * (1 - p * f h))) *
          ∑ I ∈ idx.filter (fun I => H ⊆ I ∧ I.card = s + m),
            ∑ J ∈ idx.filter (fun J => H ⊆ J ∧ J.card = s + l),
              (if M I J then
                ((p ^ I.card * a I) * ∏ v ∈ I \ H, f v) *
                ((p ^ J.card * a J) * ∏ v ∈ J \ H, f v)
              else 0) =
      ((p ^ s)⁻¹ / ((m.factorial : ℝ) * (l.factorial : ℝ))) *
        ∑ H ∈ V.powerset.filter (fun H => H.card = s),
          (∏ h ∈ H, (f h * (1 - p * f h))) *
            ∑ x : Fin m → V, ∑ y : Fin l → V,
              if Function.Injective x ∧ Disjoint H (tupleSet x) ∧
                  Function.Injective y ∧ Disjoint H (tupleSet y) ∧
                  M (H ∪ tupleSet x) (H ∪ tupleSet y) then
                (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ tupleSet y)) *
                  (∏ v ∈ tupleSet x, f v) * (∏ v ∈ tupleSet y, f v)
              else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun H hH => ?_)
    have hHidx : H ∈ idx := by
      simp only [idx, Finset.mem_filter, Finset.mem_powerset] at hH ⊢
      exact ⟨hH.1, by omega⟩
    have hHs : H.card = s := (Finset.mem_filter.mp hH).2
    rw [← hinner_m H hHidx s hHs m l hsm hsl, div_eq_inv_mul]
    ring
  rw [hsub]
  have hs_fac_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hsum_h := sum_injective_tuples_eq_factorial_mul V s (fun H =>
    (∏ h ∈ H, (f h * (1 - p * f h))) *
      ∑ x : Fin m → V, ∑ y : Fin l → V,
        if Function.Injective x ∧ Disjoint H (tupleSet x) ∧
            Function.Injective y ∧ Disjoint H (tupleSet y) ∧
            M (H ∪ tupleSet x) (H ∪ tupleSet y) then
          (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ tupleSet y)) *
            (∏ v ∈ tupleSet x, f v) * (∏ v ∈ tupleSet y, f v)
        else 0)
  have hcancel_s :
      ∑ H ∈ V.powerset.filter (fun H => H.card = s),
        (∏ h ∈ H, (f h * (1 - p * f h))) *
          ∑ x : Fin m → V, ∑ y : Fin l → V,
            (if Function.Injective x ∧ Disjoint H (tupleSet x) ∧
                Function.Injective y ∧ Disjoint H (tupleSet y) ∧
                M (H ∪ tupleSet x) (H ∪ tupleSet y) then
              (p ^ (s + m) * a (H ∪ tupleSet x)) * (p ^ (s + l) * a (H ∪ tupleSet y)) *
                (∏ v ∈ tupleSet x, f v) * (∏ v ∈ tupleSet y, f v)
            else 0) =
      (s.factorial : ℝ)⁻¹ *
        ∑ h : Fin s → V,
          if Function.Injective h then
            (∏ h' ∈ tupleSet h, (f h' * (1 - p * f h'))) *
              ∑ x : Fin m → V, ∑ y : Fin l → V,
                if Function.Injective x ∧ Disjoint (tupleSet h) (tupleSet x) ∧
                    Function.Injective y ∧ Disjoint (tupleSet h) (tupleSet y) ∧
                    M (tupleSet h ∪ tupleSet x) (tupleSet h ∪ tupleSet y) then
                  (p ^ (s + m) * a (tupleSet h ∪ tupleSet x)) *
                    (p ^ (s + l) * a (tupleSet h ∪ tupleSet y)) *
                    (∏ v ∈ tupleSet x, f v) * (∏ v ∈ tupleSet y, f v)
                else 0
          else 0 := by
    rw [hsum_h, inv_mul_cancel_left₀ hs_fac_ne]
  rw [hcancel_s, ← mul_assoc]
  have hcoef :
      (p ^ s)⁻¹ / ((m.factorial : ℝ) * (l.factorial : ℝ)) * (s.factorial : ℝ)⁻¹ =
      (p ^ s)⁻¹ / ((s.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ)) := by
    ring
  rw [hcoef]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  by_cases hh : Function.Injective h
  · simp only [hh, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    unfold bTuple
    by_cases hx : Function.Injective x ∧ Disjoint (tupleSet h) (tupleSet x)
    · by_cases hy : Function.Injective y ∧ Disjoint (tupleSet h) (tupleSet y)
      · have hax : Function.Injective (Fin.append h x) :=
          (injective_append_iff h x).mpr ⟨hh, hx.1, hx.2⟩
        have hay : Function.Injective (Fin.append h y) :=
          (injective_append_iff h y).mpr ⟨hh, hy.1, hy.2⟩
        simp only [hsm, hsl, hax, hay, hx.1, hx.2, hy.1, hy.2, true_and, ↓reduceIte]
        rw [prod_tupleSet_of_inj hh (fun v => f v * (1 - p * f v)),
            prod_tupleSet_of_inj hx.1 f, prod_tupleSet_of_inj hy.1 f]
        split_ifs <;> ring
      · have hay : ¬ Function.Injective (Fin.append h y) := by
          intro h1; exact hy ⟨((injective_append_iff h y).mp h1).2.1, ((injective_append_iff h y).mp h1).2.2⟩
        simp only [hay, and_false, ↓reduceIte, mul_zero, zero_mul]
        have hcond : ¬ (Function.Injective x ∧ Disjoint (tupleSet h) (tupleSet x) ∧
            Function.Injective y ∧ Disjoint (tupleSet h) (tupleSet y) ∧
            M (tupleSet h ∪ tupleSet x) (tupleSet h ∪ tupleSet y)) := by
          tauto
        simp [hcond]
    · have hax : ¬ Function.Injective (Fin.append h x) := by
        intro h1; exact hx ⟨((injective_append_iff h x).mp h1).2.1, ((injective_append_iff h x).mp h1).2.2⟩
      simp only [hax, and_false, ↓reduceIte, mul_zero, zero_mul]
      have hcond : ¬ (Function.Injective x ∧ Disjoint (tupleSet h) (tupleSet x) ∧
          Function.Injective y ∧ Disjoint (tupleSet h) (tupleSet y) ∧
          M (tupleSet h ∪ tupleSet x) (tupleSet h ∪ tupleSet y)) := by
        tauto
      simp [hcond]
  · simp only [hh, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
    have hax : ¬ Function.Injective (Fin.append h x) := by
      intro h1; exact hh ((injective_append_iff h x).mp h1).1
    unfold bTuple
    simp [hax]

end GramOverlap

end UnconditionalLasserre

