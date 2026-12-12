import Profile

/-! The two cluster points are witnessed at unbounded integer lengths.
The log loss is the difference of two *rounded* deficits. -/
noncomputable section
open Real Filter Topology
namespace P8

theorem log_double {n : ℕ} (hn : 0 < n) :
    log ((2*n : ℕ) : ℝ) = log 2 + log (n : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]

theorem loss_approx {e : ℝ} (he : 0 < e) {n : ℕ} (hn : 0 < n)
    (big : (2/e + 1)^2 ≤ log (n : ℝ)) :
    |loss n - (train (log ↑(2*n : ℕ)) - train (log n))/100| < 2*e := by
  let s := log (n : ℝ)
  let t := log ((2*n : ℕ) : ℝ)
  have eq : t = log 2 + s := log_double hn
  have l := log_two_bounds
  have st : s ≤ t := by linarith [l.1]
  have s0 : 0 ≤ s := log_nn hn
  have z : 1 ≤ e * (s / 2) := by
    have p : 2/e ≤ s := by
      change (2/e + 1)^2 ≤ s at big
      nlinarith [sq_nonneg (2/e),show 0 ≤ 2/e by positivity]
    linarith [(div_le_iff₀ he).mp p]
  have r := rounding hn he.le (z.trans (mul_le_mul_of_nonneg_left (raw_lower hn) he.le))
  have hn' : 0 < 2*n := by omega
  have r' := rounding hn' he.le (z.trans (mul_le_mul_of_nonneg_left
    ((show s/2 ≤ t/2 by linarith).trans (raw_lower hn')) he.le))
  have q : 2/e + 1 ≤ √(1+s) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2/e + 1 by positivity)]
    exact sqrt_le_sqrt (big.trans (by unfold s; linarith))
  obtain ⟨a,b⟩ := root_step s0 st
  have w : 1 ≤ e * (√(1+t) + √(1+s)) := by
    have h : 2/e ≤ √(1+t) + √(1+s) := by linarith [sqrt_nonneg (1+t)]
    linarith [(div_le_iff₀ he).mp h]
  have diff : √(1+t) - √(1+s) ≤ e := by
    have y := mul_le_mul_of_nonneg_right w a
    rw [mul_assoc, b] at y
    linarith [mul_le_mul_of_nonneg_left (show t-s ≤ 1 by linarith [l.2]) he.le]
  change 0 ≤ phi s - deficit n ∧ phi s - deficit n ≤ e at r
  change 0 ≤ phi t - deficit (2*n) ∧ phi t - deficit (2*n) ≤ e at r'
  change |loss n - (train t - train s)/100| < 2*e
  unfold loss
  unfold phi at r r'
  rw [abs_lt]
  constructor <;> linarith [r.1,r.2,r'.1,r'.2]

def Cluster (x : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ |loss n - x| < e

private theorem far (e : ℝ) (N : ℕ) :
    ∃ i : ℕ, 10 ≤ (2:ℝ)^(i+1) ∧ (N:ℝ) ≤ (2:ℝ)^(i+1) ∧
      (2/e + 1)^2 ≤ (2:ℝ)^(i+1) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  obtain ⟨i,hi⟩ := (h.eventually (eventually_ge_atTop ((2/e+1)^2 + N + 10))).exists
  refine ⟨i, ?_⟩
  rw [pow_succ]
  have hN : 0 ≤ (N:ℝ) := by positivity
  have hq := sq_nonneg (2/e+1)
  change (2/e+1)^2 + N + 10 ≤ (2:ℝ)^i at hi
  constructor
  · linarith
  constructor <;> linarith

private theorem choose_length {z δ : ℝ} (h : (2/δ + 1)^2 ≤ z) (hd : 0 < δ) :
    ∃ n : ℕ, z ≤ (n:ℝ) ∧ 0 < n ∧ z ≤ log (n:ℝ) ∧ log (n:ℝ) ≤ z + δ := by
  let n := ⌈exp z⌉₊
  have a : exp z ≤ (n:ℝ) := Nat.le_ceil _
  have b : (n:ℝ) < exp z + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hn : 0 < (n:ℝ) := (exp_pos z).trans_le a
  have u := add_one_le_exp z
  have v : 2/δ ≤ exp z := by nlinarith [sq_nonneg (2/δ),show 0 ≤ 2/δ by positivity]
  refine ⟨n,by linarith,by exact_mod_cast hn,(Real.le_log_iff_exp_le hn).mpr a,?_⟩
  rw [Real.log_le_iff_le_exp hn, exp_add]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp δ) (exp_pos z).le, (div_le_iff₀ hd).mp v]

theorem realizes (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ log 2 / 100) : Cluster x := by
  intro e he N
  let δ := min (e/4) 1
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have de : δ ≤ e/4 := min_le_left _ _
  have do' : δ ≤ 1 := min_le_right _ _
  obtain ⟨i,a,b,c⟩ := far δ N
  let z := (2:ℝ)^(i+1)+1-100*x
  have l := log_two_bounds
  have z0 : (2:ℝ)^(i+1) ≤ z := by unfold z; linarith [l.2]
  have z1 : z ≤ (2:ℝ)^(i+1)+1 := by unfold z; linarith
  obtain ⟨n,h,hn,u,v⟩ := choose_length (c.trans z0) hd
  refine ⟨n,Nat.cast_le.mp (b.trans (z0.trans h)),?_⟩
  have endpt := train_hit i z0 z1 (le_refl _)
  have d := log_double hn
  have hi : (2:ℝ)^(i+1)+1 ≤ log ↑(2*n : ℕ) := by
    unfold z at u
    linarith
  have lo : log ↑(2*n : ℕ) ≤ (2:ℝ)^(i+2) := by
    rw [pow_succ (2:ℝ) (i+1)]
    linarith [l.2]
  have flat := train_quiet i (le_refl _) hi lo
  have err := train_inc u
  have w := abs_lt.mp (loss_approx hd hn (c.trans (z0.trans u)))
  have offset : (2:ℝ)^(i+1)+1 - z = 100*x := by unfold z; ring
  apply abs_lt.mpr
  constructor <;> linarith [err.1,err.2,w.1,w.2]

theorem cluster_iff (x : ℝ) : Cluster x ↔ 0 ≤ x ∧ x ≤ log 2 / 100 := by
  refine ⟨fun hx => ?_, fun h => realizes x h.1 h.2⟩
  have approx : ∀ e : ℝ, 0 < e → -3*e < x ∧ x < log 2/100 + 3*e := by
    intro e he
    obtain ⟨N,hN⟩ := exists_nat_gt (exp ((2/e+1)^2))
    obtain ⟨n,hn,near⟩ := hx e he N
    have bound := hN.trans_le (Nat.cast_le.mpr hn)
    have hn' : 0 < (n:ℝ) := (exp_pos _).trans bound
    have hp : 0 < n := by exact_mod_cast hn'
    have w := abs_lt.mp (loss_approx he hp ((Real.le_log_iff_exp_le hn').mpr bound.le))
    have d := log_double hp
    have h := train_inc (show log (n:ℝ) ≤ log ↑(2*n : ℕ) by linarith [log_two_bounds.1])
    rw [abs_lt] at near
    constructor <;> linarith [near.1,near.2,w.1,w.2,h.1,h.2]
  constructor
  · by_contra! h
    linarith [(approx (-x/4) (by linarith)).1]
  · by_contra! h
    linarith [(approx ((x-log 2/100)/4) (by linarith)).2]

theorem hit : Cluster (log 2 / 100) :=
  realizes _ (by linarith [log_two_bounds.1]) le_rfl

theorem quiet : Cluster 0 :=
  realizes _ le_rfl (by linarith [log_two_bounds.1])

theorem no_limit (x : ℝ) : ¬ Tendsto loss atTop (𝓝 x) := by
  intro h
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (1/1000) (by norm_num)
  obtain ⟨m,hm,am⟩ := hit (1/1000) (by norm_num) N
  obtain ⟨n,hn,an⟩ := quiet (1/1000) (by norm_num) N
  have bm := hN m hm
  have bn := hN n hn
  rw [Real.dist_eq] at bm bn
  rw [abs_lt] at am an bm bn
  linarith [am.1,an.2,bm.2,bn.1,log_two_bounds.1]

/-- A candidate with convergent log loss cannot approximate U to relative error o(1).
We state the approximation in the equivalent additive log gauge. -/
theorem no_regular_formula (g : ℕ → ℝ) (c : ℝ)
    (step : Tendsto (fun n => g (2*n) - g n) atTop (𝓝 c)) :
    ¬ Tendsto (fun n => deficit n - g n) atTop (𝓝 0) := by
  intro h
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop b).mono (fun n hn => by omega)
  have lim := step.add ((h.comp ht).sub h)
  rw [sub_zero, add_zero] at lim
  apply no_limit c
  refine lim.congr' (Eventually.of_forall ?_)
  intro n
  simp only [Function.comp_apply, loss]
  ring

theorem no_relative (f : ℕ → ℝ) (pos : ∀ᶠ n in atTop, 0 < f n)
    (reg : Tendsto (fun n => (log (↑(2*n : ℕ)) - log (f (2*n))) -
      (log (n:ℝ) - log (f n))) atTop (𝓝 0)) :
    ¬ Tendsto (fun n => (U n : ℝ) / f n) atTop (𝓝 1) := by
  intro rel
  apply no_regular_formula (fun n => log (n:ℝ) - log (f n)) 0 reg
  have hh := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp rel
  have hneg := hh.neg
  rw [Real.log_one, neg_zero] at hneg
  refine hneg.congr' ?_
  filter_upwards [pos, eventually_gt_atTop 0] with n hf hn
  have up : 0 < (U n : ℝ) :=
    lt_of_lt_of_le (show 0 < raw phi n by linarith [raw_ge_one phi_profile hn])
      (count_bounds phi_profile hn).1
  simp only [Function.comp_apply, Real.log_div up.ne' hf.ne', deficit]
  ring

end P8

#print axioms P8.U_laws
#print axioms P8.U_product
#print axioms P8.leading
#print axioms P8.hit
#print axioms P8.quiet
#print axioms P8.no_limit
#print axioms P8.cluster_iff
#print axioms P8.no_regular_formula
#print axioms P8.no_relative
