import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import UnconditionalLasserre.Constants

namespace UnconditionalLasserre

open scoped BigOperators

/-!
# Lemma 1: Uniform Dominating Probability Law for Stochastic Kernel Families

Given a nonempty finite set `W` and a nonempty finite family of at most `A`
rational stochastic kernels `K : ι → W → W → ℚ`, we construct an explicit
rational probability law `domDist K : W → ℚ` satisfying
`∑ w, domDist K w * K a w w' ≤ 2 * A * domDist K w'` pointwise for every `a` and `w'`.

We then instantiate this on `W = (Fin r → (Fin n → ZMod q))` with the family
`KernelSpec r` of signed-coordinate maps plus up to `2r` three-slot equation columns.
-/

section GenericDomination

variable {W ι : Type*} [Fintype W] [Fintype ι]

def avgKernel (K : ι → W → W → ℚ) (w w' : W) : ℚ :=
  (∑ a : ι, K a w w') / (Fintype.card ι : ℚ)

def iterDist (Kavg : W → W → ℚ) : ℕ → W → ℚ
  | 0, _ => 1 / (Fintype.card W : ℚ)
  | j + 1, w' => ∑ w : W, iterDist Kavg j w * Kavg w w'

def unnormDom (K : ι → W → W → ℚ) (w : W) : ℚ :=
  ∑ j ∈ Finset.range (Fintype.card W + 1),
    (1 / 2 : ℚ) ^ j * iterDist (avgKernel K) j w

def domNormConst (M : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℚ) ^ j

def domDist (K : ι → W → W → ℚ) (w : W) : ℚ :=
  unnormDom K w / domNormConst (Fintype.card W)

omit [Fintype W] in
lemma avgKernel_nonneg [Nonempty ι] {K : ι → W → W → ℚ}
    (hnonneg : ∀ a w w', 0 ≤ K a w w') (w w' : W) :
    0 ≤ avgKernel K w w' := by
  unfold avgKernel
  apply div_nonneg
  · exact Finset.sum_nonneg (fun a _ => hnonneg a w w')
  · positivity

lemma avgKernel_sum_one [Nonempty ι] {K : ι → W → W → ℚ}
    (hsum : ∀ a w, ∑ w' : W, K a w w' = 1) (w : W) :
    ∑ w' : W, avgKernel K w w' = 1 := by
  unfold avgKernel
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hpos

lemma iterDist_nonneg [Nonempty W] {Kavg : W → W → ℚ}
    (hnonneg : ∀ w w', 0 ≤ Kavg w w') (j : ℕ) (w : W) :
    0 ≤ iterDist Kavg j w := by
  induction j generalizing w with
  | zero =>
    unfold iterDist
    positivity
  | succ j ih =>
    unfold iterDist
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (ih u) (hnonneg u w))

lemma iterDist_sum_one [Nonempty W] {Kavg : W → W → ℚ}
    (hsum : ∀ w, ∑ w' : W, Kavg w w' = 1) (j : ℕ) :
    ∑ w : W, iterDist Kavg j w = 1 := by
  induction j with
  | zero =>
    unfold iterDist
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  | succ j ih =>
    simp only [iterDist]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum, mul_one]
    exact ih

lemma iterDist_le_one [Nonempty W] {Kavg : W → W → ℚ}
    (hnonneg : ∀ w w', 0 ≤ Kavg w w')
    (hsum : ∀ w, ∑ w' : W, Kavg w w' = 1) (j : ℕ) (w : W) :
    iterDist Kavg j w ≤ 1 := by
  rw [← iterDist_sum_one hsum j]
  exact Finset.single_le_sum (fun u _ => iterDist_nonneg hnonneg j u) (Finset.mem_univ w)

lemma domNormConst_pos (M : ℕ) : 0 < domNormConst M := by
  unfold domNormConst
  rw [Finset.sum_range_succ']
  have hsum : 0 ≤ ∑ k ∈ Finset.range M, (1 / 2 : ℚ) ^ (k + 1) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith [pow_zero (1 / 2 : ℚ)]

lemma unnormDom_nonneg [Nonempty W] [Nonempty ι] {K : ι → W → W → ℚ}
    (hnonneg : ∀ a w w', 0 ≤ K a w w') (w : W) :
    0 ≤ unnormDom K w := by
  unfold unnormDom
  exact Finset.sum_nonneg (fun j _ =>
    mul_nonneg (by positivity) (iterDist_nonneg (avgKernel_nonneg hnonneg) j w))

lemma unnormDom_sum [Nonempty W] [Nonempty ι] {K : ι → W → W → ℚ}
    (hsum : ∀ a w, ∑ w' : W, K a w w' = 1) :
    ∑ w : W, unnormDom K w = domNormConst (Fintype.card W) := by
  unfold unnormDom domNormConst
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.mul_sum, iterDist_sum_one (avgKernel_sum_one hsum) j, mul_one]

lemma domDist_nonneg [Nonempty W] [Nonempty ι] {K : ι → W → W → ℚ}
    (hnonneg : ∀ a w w', 0 ≤ K a w w') (w : W) :
    0 ≤ domDist K w :=
  div_nonneg (unnormDom_nonneg hnonneg w) (le_of_lt (domNormConst_pos _))

lemma domDist_sum_one [Nonempty W] [Nonempty ι] {K : ι → W → W → ℚ}
    (hsum : ∀ a w, ∑ w' : W, K a w w' = 1) :
    ∑ w : W, domDist K w = 1 := by
  unfold domDist
  rw [← Finset.sum_div, unnormDom_sum hsum]
  exact div_self (ne_of_gt (domNormConst_pos _))

lemma unnormDom_avg_push_le [Nonempty W] [Nonempty ι] {K : ι → W → W → ℚ}
    (hnonneg : ∀ a w w', 0 ≤ K a w w')
    (hsum : ∀ a w, ∑ w' : W, K a w w' = 1) (w' : W) :
    ∑ w : W, unnormDom K w * avgKernel K w w' ≤ 2 * unnormDom K w' := by
  set M := Fintype.card W
  set Kavg := avgKernel K
  have hMpos : 0 < M := Fintype.card_pos
  have hLHS :
      ∑ w : W, unnormDom K w * Kavg w w' =
      ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℚ) ^ j * iterDist Kavg (j + 1) w' := by
    unfold unnormDom
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rfl
  rw [hLHS, Finset.sum_range_succ]
  have hshift :
      ∑ j ∈ Finset.range M, (1 / 2 : ℚ) ^ j * iterDist Kavg (j + 1) w' =
      2 * (unnormDom K w' - iterDist Kavg 0 w') := by
    unfold unnormDom
    change ∑ j ∈ Finset.range M, (1 / 2 : ℚ) ^ j * iterDist Kavg (j + 1) w' =
      2 * ((∑ j ∈ Finset.range (M + 1), (1 / 2 : ℚ) ^ j * iterDist Kavg j w') - iterDist Kavg 0 w')
    rw [Finset.sum_range_succ', pow_zero, one_mul, add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_succ']
    ring
  rw [hshift]
  have htail_le : (1 / 2 : ℚ) ^ M * iterDist Kavg (M + 1) w' ≤ 2 * iterDist Kavg 0 w' := by
    have h1 : iterDist Kavg (M + 1) w' ≤ 1 :=
      iterDist_le_one (avgKernel_nonneg hnonneg) (avgKernel_sum_one hsum) (M + 1) w'
    have h2 : (M : ℚ) ≤ (2 : ℚ) ^ M := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := M))
    have h3 : (1 / 2 : ℚ) ^ M ≤ 1 / (M : ℚ) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact h2
    have h0 : iterDist Kavg 0 w' = 1 / (M : ℚ) := rfl
    rw [h0]
    have hMnonneg : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
    calc (1 / 2 : ℚ) ^ M * iterDist Kavg (M + 1) w'
        ≤ (1 / 2 : ℚ) ^ M * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / 2 : ℚ) ^ M := mul_one _
      _ ≤ 1 / (M : ℚ) := h3
      _ ≤ 2 * (1 / (M : ℚ)) := by linarith
  linarith

lemma domDist_push_le [Nonempty W] [Nonempty ι] {K : ι → W → W → ℚ}
    (hnonneg : ∀ a w w', 0 ≤ K a w w')
    (hsum : ∀ a w, ∑ w' : W, K a w w' = 1)
    {A : ℕ} (hA : Fintype.card ι ≤ A) (a : ι) (w' : W) :
    ∑ w : W, domDist K w * K a w w' ≤ 2 * (A : ℚ) * domDist K w' := by
  have hK_le : ∀ w, K a w w' ≤ (A : ℚ) * avgKernel K w w' := by
    intro w
    unfold avgKernel
    have hle1 : K a w w' ≤ ∑ b : ι, K b w w' :=
      Finset.single_le_sum (fun b _ => hnonneg b w w') (Finset.mem_univ a)
    have hcard_pos : (0 : ℚ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_le : (Fintype.card ι : ℚ) ≤ (A : ℚ) := Nat.cast_le.mpr hA
    have hsum_nonneg : 0 ≤ ∑ b : ι, K b w w' := Finset.sum_nonneg (fun b _ => hnonneg b w w')
    rw [mul_div_assoc', le_div_iff₀ hcard_pos]
    calc K a w w' * (Fintype.card ι : ℚ)
        ≤ (∑ b : ι, K b w w') * (Fintype.card ι : ℚ) :=
          mul_le_mul_of_nonneg_right hle1 (le_of_lt hcard_pos)
      _ ≤ (∑ b : ι, K b w w') * (A : ℚ) :=
          mul_le_mul_of_nonneg_left hcard_le hsum_nonneg
      _ = (A : ℚ) * ∑ b : ι, K b w w' := mul_comm _ _
  have hZpos : 0 < domNormConst (Fintype.card W) := domNormConst_pos _
  calc ∑ w : W, domDist K w * K a w w'
      ≤ ∑ w : W, domDist K w * ((A : ℚ) * avgKernel K w w') :=
        Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hK_le w) (domDist_nonneg hnonneg w))
    _ = (A : ℚ) * ((∑ w : W, unnormDom K w * avgKernel K w w') / domNormConst (Fintype.card W)) := by
        unfold domDist
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        ring
    _ ≤ (A : ℚ) * ((2 * unnormDom K w') / domNormConst (Fintype.card W)) := by
        have hA0 : (0 : ℚ) ≤ A := Nat.cast_nonneg A
        have hpush := unnormDom_avg_push_le hnonneg hsum w'
        gcongr
    _ = 2 * (A : ℚ) * domDist K w' := by
        unfold domDist
        ring

lemma domDist_expect_le [Nonempty W] [Nonempty ι] {K : ι → W → W → ℚ}
    (hnonneg : ∀ a w w', 0 ≤ K a w w')
    (hsum : ∀ a w, ∑ w' : W, K a w w' = 1)
    {A : ℕ} (hA : Fintype.card ι ≤ A) (a : ι)
    (g : W → ℝ) (hg : ∀ w, 0 ≤ g w) :
    ∑ w : W, (domDist K w : ℝ) * ∑ w' : W, (K a w w' : ℝ) * g w' ≤
      2 * (A : ℝ) * ∑ w : W, (domDist K w : ℝ) * g w := by
  have hrew :
      ∑ w : W, (domDist K w : ℝ) * ∑ w' : W, (K a w w' : ℝ) * g w' =
      ∑ w' : W, (∑ w : W, (domDist K w : ℝ) * (K a w w' : ℝ)) * g w' := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => by ring)
  rw [hrew, Finset.mul_sum]
  refine Finset.sum_le_sum (fun w' _ => ?_)
  have hq : (∑ w : W, domDist K w * K a w w' : ℚ) ≤ 2 * (A : ℚ) * domDist K w' :=
    domDist_push_le hnonneg hsum hA a w'
  have hr : ∑ w : W, (domDist K w : ℝ) * (K a w w' : ℝ) ≤ 2 * (A : ℝ) * (domDist K w' : ℝ) := by
    exact_mod_cast hq
  calc (∑ w : W, (domDist K w : ℝ) * (K a w w' : ℝ)) * g w'
      ≤ (2 * (A : ℝ) * (domDist K w' : ℝ)) * g w' :=
        mul_le_mul_of_nonneg_right hr (hg w')
    _ = 2 * (A : ℝ) * ((domDist K w' : ℝ) * g w') := by ring

end GenericDomination

/-!
## Instantiation on `G^r` for `G = Fin n → ZMod q`

Each kernel specification `spec : KernelSpec r` consists of:
1. `init : Fin r → Option (Bool × Fin r)` choosing `0`, `+ω_j`, or `-ω_j` in each slot;
2. `cols : Fin (2 * r) → ColSpec r` where each `ColSpec r = Option (Fin r) × Option (Fin r) × Option (Fin r)`
   specifies the positions of the `+1`, `+1`, and `-2` entries of one uniform shift column.
-/

abbrev InitSlot (r : ℕ) := Option (Bool × Fin r)
abbrev ColSpec (r : ℕ) := Option (Fin r) × Option (Fin r) × Option (Fin r)
abbrev KernelSpec (r : ℕ) := (Fin r → InitSlot r) × (Fin (2 * r) → ColSpec r)

def colCoeff {r : ℕ} (c : ColSpec r) (i : Fin r) : ℤ :=
  (if c.1 = some i then (1 : ℤ) else 0) +
  (if c.2.1 = some i then (1 : ℤ) else 0) -
  (if c.2.2 = some i then (2 : ℤ) else 0)

def evalInit {G : Type*} [AddCommGroup G] {r : ℕ}
    (init : Fin r → InitSlot r) (ω : Fin r → G) (i : Fin r) : G :=
  match init i with
  | none => 0
  | some (false, j) => ω j
  | some (true, j) => -ω j

def evalCol {G : Type*} [AddCommGroup G] {r : ℕ}
    (c : ColSpec r) (η : G) (i : Fin r) : G :=
  (colCoeff c i) • η

def evalKernel {G : Type*} [AddCommGroup G] {r : ℕ}
    (spec : KernelSpec r) (ω : Fin r → G) (η : Fin (2 * r) → G) (i : Fin r) : G :=
  evalInit spec.1 ω i + ∑ e : Fin (2 * r), evalCol (spec.2 e) (η e) i

lemma card_InitSlot (r : ℕ) : Fintype.card (InitSlot r) = 2 * r + 1 := by
  unfold InitSlot
  simp [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

lemma card_ColSpec (r : ℕ) : Fintype.card (ColSpec r) = (r + 1) ^ 3 := by
  unfold ColSpec
  simp [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  ring

lemma card_KernelSpec_le {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (KernelSpec r) ≤ A_const r := by
  unfold KernelSpec A_const U_const B_const
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_InitSlot, card_ColSpec]
  have h1 : (r + 1) ^ 3 ≤ (2 * r) ^ 3 + 1 := by
    have : r + 1 ≤ 2 * r := by omega
    calc (r + 1) ^ 3 ≤ (2 * r) ^ 3 := Nat.pow_le_pow_left this 3
      _ ≤ (2 * r) ^ 3 + 1 := Nat.le_succ _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 (2 * r))

noncomputable def kernelProb {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℕ}
    (spec : KernelSpec r) (ω ω' : Fin r → G) : ℚ :=
  ((Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω')).card : ℚ) /
    (Fintype.card (Fin (2 * r) → G) : ℚ)

lemma kernelProb_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℕ}
    (spec : KernelSpec r) (ω ω' : Fin r → G) :
    0 ≤ kernelProb spec ω ω' := by
  unfold kernelProb
  positivity

lemma kernelProb_sum_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ} (spec : KernelSpec r) (ω : Fin r → G) :
    ∑ ω' : Fin r → G, kernelProb spec ω ω' = 1 := by
  unfold kernelProb
  rw [← Finset.sum_div]
  have hpart :
      ∑ ω' : Fin r → G,
        ((Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω')).card : ℚ) =
      (Fintype.card (Fin (2 * r) → G) : ℚ) := by
    norm_cast
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion
          (fun ω' : Fin r → G =>
            Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω')) =
          Finset.univ := by
        ext η
        simp
      rw [huniv, Finset.card_univ]
    · intro x _ y _ hxy
      simp only [Function.onFun, Finset.disjoint_left]
      intro η hx hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hxy (hx.symm.trans hy)
  rw [hpart]
  have hne : (Fintype.card (Fin (2 * r) → G) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hne

lemma kernelProb_expect_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ} (spec : KernelSpec r) (ω : Fin r → G) (g : (Fin r → G) → ℝ) :
    ∑ ω' : Fin r → G, (kernelProb spec ω ω' : ℝ) * g ω' =
      (Fintype.card (Fin (2 * r) → G) : ℝ)⁻¹ *
        ∑ η : Fin (2 * r) → G, g (evalKernel spec ω η) := by
  unfold kernelProb
  push_cast
  have hrew :
      ∑ ω' : Fin r → G,
        ((Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω')).card : ℝ) /
          (Fintype.card (Fin (2 * r) → G) : ℝ) * g ω' =
      (Fintype.card (Fin (2 * r) → G) : ℝ)⁻¹ *
        ∑ ω' : Fin r → G,
          ∑ η ∈ Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω'),
            g (evalKernel spec ω η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ω' _ => ?_)
    have hcongr :
        ∑ η ∈ Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω'),
          g (evalKernel spec ω η) =
        ((Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω')).card : ℝ) *
          g ω' := by
      calc ∑ η ∈ Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω'),
              g (evalKernel spec ω η)
          = ∑ _η ∈ Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω'),
              g ω' := by
              refine Finset.sum_congr rfl (fun η hη => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
              rw [hη]
        _ = _ := by simp [nsmul_eq_mul]
    rw [hcongr, div_eq_inv_mul]
    ring
  rw [hrew]
  congr 1
  rw [← Finset.sum_biUnion]
  · have huniv : Finset.univ.biUnion
        (fun ω' : Fin r → G =>
          Finset.univ.filter (fun η : Fin (2 * r) → G => evalKernel spec ω η = ω')) =
        Finset.univ := by
      ext η
      simp
    rw [huniv]
  · intro x _ y _ hxy
    simp only [Function.onFun, Finset.disjoint_left]
    intro η hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hxy (hx.symm.trans hy)

noncomputable def domLaw (r : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (Fin r → G) → ℚ :=
  domDist (kernelProb (G := G) (r := r))

lemma domLaw_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (r : ℕ) (ω : Fin r → G) :
    0 ≤ domLaw r G ω :=
  domDist_nonneg (fun s w w' => kernelProb_nonneg s w w') ω

lemma domLaw_sum_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (r : ℕ) :
    ∑ ω : Fin r → G, domLaw r G ω = 1 :=
  domDist_sum_one (fun s w => kernelProb_sum_one s w)

theorem domLaw_expect_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ} (hr : 1 ≤ r) (spec : KernelSpec r)
    (g : (Fin r → G) → ℝ) (hg : ∀ ω, 0 ≤ g ω) :
    ∑ ω : Fin r → G, (domLaw r G ω : ℝ) *
      ((Fintype.card (Fin (2 * r) → G) : ℝ)⁻¹ *
        ∑ η : Fin (2 * r) → G, g (evalKernel spec ω η)) ≤
      2 * (A_const r : ℝ) * ∑ ω : Fin r → G, (domLaw r G ω : ℝ) * g ω := by
  have h := domDist_expect_le
    (K := kernelProb (G := G) (r := r))
    (fun s w w' => kernelProb_nonneg s w w')
    (fun s w => kernelProb_sum_one s w)
    (card_KernelSpec_le hr) spec g hg
  simpa [domLaw, kernelProb_expect_eq] using h

end UnconditionalLasserre
