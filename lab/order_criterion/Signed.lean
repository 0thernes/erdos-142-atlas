import Order
import Product
import Smooth
import Oscillation

open Filter Topology
noncomputable section
namespace Order142
open Defect142

/-- A fixed power of the length increases log loss by at most a linear factor plus a constant. -/
theorem log_product (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hn : 2 ≤ n)
    (p : ℕ) (hp : 1 ≤ p) :
    G k (n^p) ≤ (p : ℝ) * G k n + (p : ℝ) * Real.log 2 := by
  have hn' : 0 < n := by omega
  have h : 0 < (n : ℝ) := by exact_mod_cast hn'
  have h1 : 0 < (rk k n : ℝ) := by exact_mod_cast rk_pos k hk _ hn'
  have h2 : 0 < (rk k (n^p) : ℝ) := by exact_mod_cast rk_pos k hk _ (pow_pos hn' p)
  have le : (rk k n : ℝ)^p ≤ (2:ℝ)^p * (rk k (n^p) : ℝ) := by
    exact_mod_cast padded_bound k hk n hn p hp
  have bound := Real.log_le_log (by positivity) le
  rw [Real.log_mul (by positivity) h2.ne',Real.log_pow,Real.log_pow] at bound
  unfold G
  rw [Nat.cast_pow,Real.log_div (by positivity) h2.ne',Real.log_div h.ne' h1.ne',
    Real.log_pow]
  linarith

theorem ratio_bound (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d)
    (p : ℕ) (hp : 2 ≤ p) (hf : Tendsto (loss k d B) atTop atTop) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, loss k d B (n^p) ≤ M * loss k d B n := by
  have pp : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let b : ℝ := p * Real.log 2 + d * Real.log p + (p-1 : ℝ)*B
  refine ⟨(p:ℝ)+1,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 2,hl.eventually_gt_atTop 1,
    hf.eventually_gt_atTop b] with n hn hm hb
  have e := mul_nonneg (sub_nonneg.mpr pp.le)
    (mul_nonneg hd (Real.log_pos hm).le)
  have h := log_product k hk n hn p (by omega)
  unfold loss shifted at hb ⊢
  rw [Nat.cast_pow,Real.log_pow,Real.log_mul (by linarith : (p:ℝ) ≠ 0)
    (by linarith : Real.log (n : ℝ) ≠ 0)]
  dsimp only [b] at hb
  linarith

def SignedTest (f : ℕ → ℝ) : Prop :=
  Tendsto f atTop atTop ∧
  (∃ c : ℝ, 1 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * f n ≤ f (n^2)) ∧
  Tendsto (means (curvature f 2)) atTop (𝓝 0) ∧
  Tendsto (means (curvature f 3)) atTop (𝓝 0)

/-- A test with signed Cesàro means and no prescribed logarithmic exponent. -/
theorem signed_criterion (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d) :
    SignedTest (loss k d B) ↔
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧
      Tendsto (fun n => (rk k n : ℝ) / model d B C t n) atTop (𝓝 1) := by
  have hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |loss k d B n - loss k d B m| ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := slow_shift k hk d hd ε hε
    refine ⟨δ,hδ,fun m n hm hmn hl => ?_⟩
    simpa only [loss, sub_sub_sub_cancel_right] using h m n hm hmn hl
  rw [← order_criterion k hk d B hd]
  constructor
  · rintro ⟨hf,hg,h2,h3⟩
    exact ⟨hf,hg,
      (smooth _ 2 (by decide) hf (ratio_bound k hk d B hd 2 (by decide) hf) hs).mp h2,
      (smooth _ 3 (by decide) hf (ratio_bound k hk d B hd 3 (by decide) hf) hs).mp h3⟩
  · rintro ⟨hf,hg,h2,h3⟩
    exact ⟨hf,hg,means_of_tendsto _ _ h2,means_of_tendsto _ _ h3⟩

#print axioms log_product
#print axioms ratio_bound
#print axioms signed_criterion
end Order142
