import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From rational nodal enclosures to growth comparisons

The finite witness and the interpolation error must be established separately.
The size of the node set and the geometry of each cell are immaterial here.
-/
noncomputable section
namespace TwoState
set_option maxHeartbeats 2200000

def lo : ℝ := 580509634454/1000000000000
def hi : ℝ := 580509669844/1000000000000

theorem coefficient :
    Real.sqrt (8 * Real.log (1/lo) / Real.log 2) < 2505367173/1000000000 := by
  have h₁ := Real.log_div_le_sum_range_add
    (by norm_num : (0:ℝ) ≤ 419490365546/1580509634454) (by norm_num) 11
  have h₂ := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 12
  rw [show ((1 + 419490365546/1580509634454)/(1-419490365546/1580509634454):ℝ) =
    1/lo by norm_num [lo]] at h₁
  rw [show ((1 + 1/3)/(1-1/3):ℝ) = 2 by norm_num] at h₂
  norm_num [Finset.sum_range_succ] at h₁ h₂
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2505367173/1000000000)).mpr
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  rw [one_div,Real.log_inv]
  linarith only [h₁,h₂]

variable {α ι : Type*} [Fintype ι]

/-- A rectangle uses its four nonnegative bilinear corner weights. -/
theorem interpolate (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (v t : ι → ℝ) (f y : ℝ) (hf : f = ∑ i, w i * v i)
    (he : |y - ∑ i, w i * t i| ≤ 20)
    (hn : ∀ i, lo * v i + 20 ≤ t i ∧ t i ≤ hi * v i - 20) :
    lo*f ≤ y ∧ y ≤ hi*f := by
  have h₁ : lo*f + 20 ≤ ∑ i, w i * t i := by
    calc
      _ = ∑ i, w i * (lo*v i + 20) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
        rw [hf, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i).1 (hw i)
  have h₂ : ∑ i, w i * t i ≤ hi*f - 20 := by
    calc
      _ ≤ ∑ i, w i * (hi*v i - 20) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i).2 (hw i)
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
        rw [hf, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
  rcases abs_le.mp he with ⟨ha,hb⟩
  constructor <;> linarith only [ha,hb,h₁,h₂]

def scale (c : ℝ) (f : α → ℝ) : α → ℝ := fun x => c * f x

theorem powers (T : (α → ℝ) → (α → ℝ)) (f : α → ℝ)
    (P : (α → ℝ) → Prop) (hf0 : P f) (hP : ∀ x, P x → P (T x))
    (hscale : ∀ c : ℝ, 0 ≤ c → P (scale c f))
    (hm : ∀ x y, P x → P y → x ≤ y → T x ≤ T y) (hh : ∀ c : ℝ, 0 ≤ c → T (scale c f) = scale c (T f))
    (h : ∀ x, lo*f x ≤ T f x ∧ T f x ≤ hi*f x) (n : ℕ) :
    scale (lo^n) f ≤ T^[n] f ∧ T^[n] f ≤ scale (hi^n) f := by
  have hiter : ∀ k : ℕ, P (T^[k] f) := by
    intro k
    induction k with
    | zero => exact hf0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hP _ ih
  induction n with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id_eq]
    exact ⟨fun x => by simp [scale],fun x => by simp [scale]⟩
  | succ n ih =>
    have hp := pow_nonneg (show 0 ≤ lo by norm_num [lo]) n
    have hq := pow_nonneg (show 0 ≤ hi by norm_num [hi]) n
    have a := hm _ _ (hscale _ hp) (hiter n) ih.1
    have b := hm _ _ (hiter n) (hscale _ hq) ih.2
    rw [hh _ hp] at a
    rw [hh _ hq] at b
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    constructor
    · refine le_trans ?_ a
      intro x
      unfold scale
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h x).1 hp
    · refine le_trans b ?_
      intro x
      unfold scale
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h x).2 hq

theorem enclosure (T : (α → ℝ) → (α → ℝ)) (f : α → ℝ)
    (P : (α → ℝ) → Prop) (hf0 : P f) (hP : ∀ x, P x → P (T x))
    (hscale : ∀ c : ℝ, 0 ≤ c → P (scale c f))
    (hm : ∀ x y, P x → P y → x ≤ y → T x ≤ T y) (hh : ∀ c : ℝ, 0 ≤ c → T (scale c f) = scale c (T f))
    (w : α → ι → ℝ) (corner : α → ι → α)
    (hw : ∀ x i, 0 ≤ w x i) (hs : ∀ x, ∑ i, w x i = 1)
    (hf : ∀ x, f x = ∑ i, w x i * f (corner x i))
    (he : ∀ x, |T f x - ∑ i, w x i * T f (corner x i)| ≤ 20)
    (hn : ∀ x i, lo * f (corner x i) + 20 ≤ T f (corner x i) ∧
      T f (corner x i) ≤ hi * f (corner x i) - 20)
    (n : ℕ) : scale (lo^n) f ≤ T^[n] f ∧ T^[n] f ≤ scale (hi^n) f := by
  apply powers T f P hf0 hP hscale hm hh _ n
  intro x
  exact interpolate (w x) (hw x) (hs x) (fun i => f (corner x i))
    (fun i => T f (corner x i)) _ _ (hf x) (he x) (hn x)

#print axioms enclosure
#print axioms coefficient
#print axioms interpolate
#print axioms powers
end TwoState
