import Identify
import Sparse

open Filter Topology
noncomputable section
namespace Order142

def loss (k : ℕ) (d B : ℝ) (n : ℕ) :=
  Defect142.shifted k d n - B

def model (d B C t : ℝ) (n : ℕ) :=
  (n : ℝ) * Real.exp (d * Real.log (Real.log (n : ℝ)) - C * Real.log (n : ℝ) ^ t - B)

def Test (f : ℕ → ℝ) : Prop :=
  Tendsto f atTop atTop ∧
  (∃ c : ℝ, 1 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * f n ≤ f (n^2)) ∧
  Tendsto (curvature f 2) atTop (𝓝 0) ∧
  Tendsto (curvature f 3) atTop (𝓝 0)

theorem relative (k : ℕ) (hk : 3 ≤ k) (d B C t : ℝ) :
    Tendsto (fun n => (Defect142.rk k n : ℝ) / model d B C t n) atTop (𝓝 1) ↔
    Tendsto (fun n => loss k d B n - C * Real.log (n : ℝ) ^ t) atTop (𝓝 0) := by
  have key (n : ℕ) (hn : 1 ≤ n) :
      (Defect142.rk k n : ℝ) / model d B C t n =
        Real.exp (-(loss k d B n - C * Real.log (n : ℝ) ^ t)) := by
    have a : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have b : 0 < (Defect142.rk k n : ℝ) := by exact_mod_cast Defect142.rk_pos k hk n hn
    unfold model loss Defect142.shifted Defect142.G
    rw [show ∀ x y z w : ℝ, -(x + y - w - z) = -x - (y - z - w) by
      intros; ring, Real.exp_sub (-Real.log ((n : ℝ) / (Defect142.rk k n : ℝ))),
      Real.exp_neg, Real.exp_log (div_pos a b), inv_div]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  constructor
  · intro h
    have g := (h.log (by norm_num : (1:ℝ) ≠ 0)).neg
    rw [Real.log_one, neg_zero] at g
    apply g.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [key n hn, Real.log_exp, neg_neg]
  · intro h
    have g := h.neg.rexp
    rw [neg_zero, Real.exp_zero] at g
    apply g.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (key n hn).symm

theorem test_iff (f : ℕ → ℝ)
    (ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b) :
    Test f ↔ ∃ C t : ℝ, 0 < C ∧ 0 < t ∧
      Tendsto (fun n => f n - C * Real.log (n : ℝ) ^ t) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hf,hg,h2,h3⟩
    exact identify f hf ha (sparse_growth f 2 (by decide) hf ha hg h2) h2 h3
  · rintro ⟨C,t,hc,ht,h⟩
    obtain ⟨⟨c,cp,hg⟩,h2⟩ := converse f C t hc ht h 2 (by decide)
    refine ⟨escape f C t hc ht h, ⟨c,cp,?_⟩,h2,(converse f C t hc ht h 3 (by decide)).2⟩
    intro N
    exact ((eventually_ge_atTop N).and hg).exists

/-- A relative asymptotic with no prescribed positive logarithmic exponent or coefficient. -/
theorem order_criterion (k : ℕ) (hk : 3 ≤ k) (d B : ℝ) (hd : 0 ≤ d) :
    Test (loss k d B) ↔
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧
      Tendsto (fun n => (Defect142.rk k n : ℝ) / model d B C t n) atTop (𝓝 1) := by
  obtain ⟨b,hb⟩ := Defect142.shifted_almost k hk d hd
  have ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → loss k d B m ≤ loss k d B n + b :=
    ⟨b, fun m n hm hmn => by unfold loss; linarith [hb m n hm hmn]⟩
  rw [test_iff _ ha]
  constructor
  · rintro ⟨C,t,hc,ht,h⟩
    exact ⟨C,t,hc,ht,(relative k hk d B C t).mpr h⟩
  · rintro ⟨C,t,hc,ht,h⟩
    exact ⟨C,t,hc,ht,(relative k hk d B C t).mp h⟩

#print axioms relative
#print axioms test_iff
#print axioms order_criterion
end Order142
