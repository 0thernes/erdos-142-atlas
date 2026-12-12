import Train
import Ceiling

/-! An instance of the Atlas P8 construction with a=b=1/100 and γ=1/2. -/
noncomputable section
open Real
namespace P8

def phi (t : ℝ) := (√(1+t) - 1 + train t) / 100
def U := count phi
def deficit (n : ℕ) : ℝ := log n - log (U n)
def loss (n : ℕ) : ℝ := deficit (2*n) - deficit n

theorem root_step {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    0 ≤ √(1+t) - √(1+s) ∧
    (√(1+t) + √(1+s)) * (√(1+t) - √(1+s)) = t-s := by
  refine ⟨sub_nonneg.mpr (sqrt_le_sqrt (by linarith)), ?_⟩
  nlinarith [sq_sqrt (by linarith : 0 ≤ 1+t), sq_sqrt (by linarith : 0 ≤ 1+s)]

theorem phi_inc {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    0 ≤ phi t - phi s ∧ phi t - phi s ≤ (t-s)/50 := by
  obtain ⟨a,b⟩ := root_step hs h
  have c : 1 ≤ √(1+s) := by
    simpa using (sqrt_le_sqrt (show (1:ℝ) ≤ 1+s by linarith))
  have d : 1 ≤ √(1+t) + √(1+s) := by linarith
  have e := mul_le_mul_of_nonneg_right d a
  have f := train_inc h
  unfold phi
  constructor <;> linarith [f.1, f.2]

theorem phi_profile : Profile phi := by
  refine ⟨by simp [phi, train_zero], ?_⟩
  intro s t hs h
  exact ⟨(phi_inc hs h).1, by linarith [(phi_inc hs h).2]⟩

theorem root_subadd {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    √(1+(s+t)) - 1 ≤ (√(1+s)-1) + (√(1+t)-1) := by
  have a : 1 ≤ √(1+s) := by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ 1+s by linarith)
  have b : 1 ≤ √(1+t) := by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ 1+t by linarith)
  have c : √(1+(s+t)) ≤ √(1+s) + √(1+t) - 1 := by
    apply sqrt_le_iff.mpr
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_sqrt (by linarith : 0 ≤ 1+s), sq_sqrt (by linarith : 0 ≤ 1+t),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  linarith

theorem train_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ train s := by
  simpa [train_zero] using (train_inc hs).1

theorem phi_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    phi (s+t) ≤ phi s + phi t + 1/50 := by
  have h : train (s+t) ≤ train s + train t + 2 := by
    rcases le_total s t with h|h
    · linarith [(train_inc (show s+t ≤ 2*t by linarith)).1, train_double ht, train_nn hs]
    · linarith [(train_inc (show s+t ≤ 2*s by linarith)).1, train_double hs, train_nn ht]
  unfold phi
  linarith [root_subadd hs ht]

theorem U_laws (m n : ℕ) :
    U n ≤ U (n+1) ∧ U (n+1) ≤ U n + 1 ∧ U (m+n) ≤ U m + U n ∧ U (2*n) ≤ 2 * U n := by
  obtain ⟨a,b⟩ := count_step phi_profile n
  exact ⟨a,b,count_subadd phi_profile _ _,by simpa [two_mul, U] using count_subadd phi_profile n n⟩

theorem U_product {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (U m : ℝ) * U n ≤ 4 * exp (1/50) * U (m*n) :=
  count_product phi_profile _ phi_add hm hn

theorem raw_lower {n : ℕ} (hn : 0 < n) : log (n : ℝ) / 2 ≤ raw phi n := by
  have h := (phi_inc (le_refl _) (log_nn hn)).2
  rw [phi_profile.zero] at h
  rw [raw_exp _ hn]
  linarith [log_nn hn, add_one_le_exp (log n - phi (log n))]

theorem rounding {n : ℕ} {e : ℝ} (hn : 0 < n) (_he : 0 ≤ e)
    (hb : 1 ≤ e * raw phi n) :
    0 ≤ phi (log n) - deficit n ∧ phi (log n) - deficit n ≤ e := by
  obtain ⟨l,u⟩ := count_bounds phi_profile hn
  have a : 0 < raw phi n := by linarith [raw_ge_one phi_profile hn]
  have b : 0 < (U n : ℝ) := a.trans_le l
  have low := log_le_log a l
  rw [raw_exp _ hn, log_exp] at low
  have high : log (U n) ≤ log n - phi (log n) + e := by
    apply (log_le_iff_le_exp b).mpr
    rw [exp_add, ← raw_exp _ hn]
    have m := mul_le_mul_of_nonneg_left (add_one_le_exp e) a.le
    unfold U
    linarith
  unfold deficit U at *
  constructor <;> linarith

theorem log_two_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 9/10 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans (by norm_num)
  · rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2),
        show (9:ℝ)/10 = 9/20 + 9/20 by norm_num, exp_add]
    nlinarith [add_one_le_exp (9/20)]

theorem train_log_bound {t : ℝ} (ht : 0 ≤ t) :
    train t ≤ 2 * log (1+t) + 1 := by
  have h : 0 ≤ log (1+t) := log_nonneg (by linarith)
  let i := ⌈2 * log (1+t)⌉₊
  have hi : 2 * log (1+t) ≤ (i:ℝ) := Nat.le_ceil _
  have hpow : t ≤ (2:ℝ)^(i+1) := by
    have hle : log (1+t) ≤ ((i+1 : ℕ):ℝ) * log 2 := by
      push_cast
      nlinarith [log_two_bounds.1, show 0 ≤ (i:ℝ) by positivity]
    have hh := exp_le_exp.mpr hle
    rw [exp_log (by linarith : 0 < 1+t), exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2)] at hh
    linarith
  exact (train_bound i hpow).trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * log (1+t))).le

theorem leading {n : ℕ} (hn : 0 < n) :
    √(1+log n) / 100 - 101/100 ≤ deficit n ∧
    deficit n ≤ √(1+log n) / 100 + log (1+log n) / 50 := by
  have h := rounding hn (show (0:ℝ) ≤ 1 by norm_num) (by simpa using raw_ge_one phi_profile hn)
  unfold phi at h
  constructor <;> linarith [h.1,h.2,train_log_bound (log_nn hn),train_nn (log_nn hn)]

end P8
