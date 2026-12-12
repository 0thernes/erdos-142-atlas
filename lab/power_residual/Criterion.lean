import Envelope
import Interval

noncomputable section
open Filter Topology
namespace Defect142

def scale (n : ℕ) := Real.sqrt (Real.log (n : ℝ))

theorem scale4 (n : ℕ) : scale (n^4) = 2 * scale n := by
  unfold scale
  rw [Nat.cast_pow, Real.log_pow, Real.sqrt_mul (by positivity)]
  norm_num
  left
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem scale9 (n : ℕ) : scale (n^9) = 3 * scale n := by
  unfold scale
  rw [Nat.cast_pow, Real.log_pow, Real.sqrt_mul (by positivity)]
  norm_num
  left
  rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]

def UniformError (f : ℕ → ℝ) (L C : ℝ) : Prop :=
  ∀ (e : ℝ) (N : ℕ), (∀ n, N ≤ n → |defectOp f n - L| ≤ e) →
    ∀ n, N ≤ n → 2 ≤ n → |f n - C * scale n - L/7| ≤ e/7

theorem stability (rig : ∀ v : ℕ → ℝ, Monotone v → (∀ n, v n = step v n) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → v n = C * scale n)
    (f : ℕ → ℝ) (L : ℝ)
    (hm : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b)
    (hd : Tendsto (defectOp f) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ UniformError f L C ∧
      Tendsto (fun n => f n - C * scale n - L/7) atTop (𝓝 0) := by
  let u (n : ℕ) := f n - L/7
  have idu (n : ℕ) : defectOp u n = defectOp f n - L := by
    unfold defectOp u
    ring
  obtain ⟨b,hb⟩ := hm
  have hu : Tendsto (defectOp u) atTop (𝓝 0) := by
    rw [funext idu]
    simpa using hd.sub_const L
  obtain ⟨v,hv,hfix,estimate⟩ := envelope u
    ⟨b,fun m n h2 hmn => by dsimp [u]; linarith [hb m n h2 hmn]⟩ hu
  obtain ⟨C,hC,hc⟩ := rig v hv hfix
  have hh : UniformError f L C := by
    intro e N h n hn h2
    have a := estimate e N (fun i hi => by rw [idu]; exact h i hi) n hn
    rw [hc n h2, abs_sub_comm] at a
    dsimp only [u] at a
    rwa [show f n - C * scale n - L/7 = f n - L/7 - C * scale n by ring]
  refine ⟨C,hC,hh,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hd ε hε
  refine ⟨max N 2, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (hh ε N (fun i hi => by
    simpa only [Real.dist_eq] using (hN i hi).le) n (by omega) (by omega)) (by linarith)

theorem converse {f : ℕ → ℝ} {L C : ℝ}
    (h : Tendsto (fun n => f n - C * scale n - L/7) atTop (𝓝 0)) :
    Tendsto (defectOp f) atTop (𝓝 L) := by
  have h4 := h.comp (tendsto_pow_atTop (α := ℕ) (by decide : 4 ≠ 0))
  have h9 := h.comp (tendsto_pow_atTop (α := ℕ) (by decide : 9 ≠ 0))
  have lim := (((h.const_mul 12).sub (h4.const_mul 3)).sub (h9.const_mul 2)).add_const L
  rw [show (12:ℝ)*0 - 3*0 - 2*0 + L = L by ring] at lim
  apply lim.congr'
  filter_upwards with n
  simp only [Function.comp_apply, defectOp, scale4, scale9]
  ring

def shifted (k : ℕ) (d : ℝ) (n : ℕ) := G k n + d * Real.log (Real.log (n : ℝ))

theorem shifted_almost (k : ℕ) (hk : 3 ≤ k) (d : ℝ) (hd : 0 ≤ d) :
    ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → shifted k d m ≤ shifted k d n + b := by
  obtain ⟨b, hb⟩ := almost k hk
  refine ⟨b, fun m n hm hmn => ?_⟩
  have mc : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have h := Real.log_le_log (Real.log_pos mc)
    (Real.log_le_log (by linarith : (0 : ℝ) < m) (by exact_mod_cast hmn : (m : ℝ) ≤ n))
  unfold shifted
  linarith [hb m n hm hmn, mul_le_mul_of_nonneg_left h hd]

def prediction (d L C : ℝ) (n : ℕ) :=
  (n : ℝ) * Real.exp (d * Real.log (Real.log (n : ℝ)) - C * scale n - L/7)

theorem relative_iff (k : ℕ) (hk : 3 ≤ k) (d L C : ℝ) :
    Tendsto (fun n => (rk k n : ℝ) / prediction d L C n) atTop (𝓝 1) ↔
    Tendsto (fun n => shifted k d n - C * scale n - L/7) atTop (𝓝 0) := by
  have key (n : ℕ) (hn : 1 ≤ n) :
      (rk k n : ℝ) / prediction d L C n =
        Real.exp (-(shifted k d n - C * scale n - L/7)) := by
    have a : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have b : 0 < (rk k n : ℝ) := by exact_mod_cast rk_pos k hk n hn
    unfold prediction shifted G
    rw [show ∀ x y z w : ℝ, -(x + y - z - w) = -x - (y - z - w) by
      intros; ring, Real.exp_sub (-Real.log ((n : ℝ) / (rk k n : ℝ))),
      Real.exp_neg, Real.exp_log (div_pos a b)]
    rw [inv_div]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  constructor
  · intro h
    have g := (h.log (by norm_num : (1:ℝ) ≠ 0)).neg
    rw [Real.log_one, neg_zero] at g
    apply g.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [key n hn,Real.log_exp,neg_neg]
  · intro h
    have g := h.neg.rexp
    rw [neg_zero,Real.exp_zero] at g
    apply g.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (key n hn).symm

#print axioms stability
#print axioms converse
#print axioms relative_iff
end Defect142
