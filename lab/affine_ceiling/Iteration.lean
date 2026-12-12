import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformity in the number of stages and the choice of cuts

Profiles are functions, extended by zero outside the active interval when
necessary. The class of admissible profiles and the operator are parameters.
The single-step analytic obligations are collected in `System`. The proof
below eliminates dependence on schedules and finite seed sizes.
-/

noncomputable section
namespace AffineCap.Iteration
open Filter Topology MeasureTheory

abbrev Profile := ℝ → ℝ
def scale (t : ℝ) (x : Profile) : Profile := fun w => t * x w
def area : ℝ := 47/3840

structure Parameters where
  rate : ℝ
  cap : ℝ
  budget : ℝ
  limit : ℝ
  rate_pos : 0 < rate
  rate_le : rate ≤ 1
  cap_nn : 0 ≤ cap
  budget_le : budget ≤ 1
  ordinary : budget/2 + cap/16 * limit ≤ rate * budget
  slack : rate * budget + cap * area < rate * rate

def coarse : Parameters :=
  ⟨29/50, 25/29, 1113/2000, 4/5, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, by norm_num [area]⟩

def tight : Parameters :=
  ⟨1151/2000, 1000/1151, 557/1000, 387/500, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, by norm_num [area]⟩

theorem mass_from_score (p : Parameters) (M G : ℝ) (hg : G ≤ p.limit)
    (h : p.rate * M ≤ p.budget/2 + p.cap/16 * G) : M ≤ p.budget := by
  apply le_of_mul_le_mul_left _ p.rate_pos
  exact h.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hg (div_nonneg p.cap_nn (by norm_num)))).trans p.ordinary)

/-- An admissible affine cut. The notch reward is chosen separately. -/
structure Cut where
  β : ℝ
  slope : ℝ
  β_nonneg : 0 ≤ β
  slope_nonneg : 0 ≤ slope
  end_le : β + slope/4 ≤ 1/2

/-- Valid profile inputs are bounded. Step laws are needed only on positive
scales of profiles in the invariant class, with comparison from below. -/
structure System (p : Parameters) where
  good : Profile → Prop
  K : Profile → Prop
  mass : Profile → ℝ
  step : Cut → Profile → ℝ → Profile
  bounded : ∀ x, good x → ∃ L : ℝ, ∀ w, x w ≤ L
  start : K (fun _ => 1/2)
  low : ∀ b, K b → ∀ w : ℝ, 0 ≤ w → w < 1/4 → b w ≤ p.cap
  mass_nn : ∀ x, good x → 0 ≤ mass x
  mass_dom : ∀ x b t, good x → K b → 0 < t → x ≤ scale t b → mass x ≤ t * p.budget
  good_step : ∀ u x f, good x → 0 ≤ f → good (step u x f)
  mono : ∀ u x b f t, good x → K b → 0 ≤ f → 0 < t →
    x ≤ scale t b → f ≤ t → step u x f ≤ step u (scale t b) t
  homogeneous : ∀ u b t, K b → 0 < t → step u (scale t b) t = scale t (step u b 1)
  invariant : ∀ u b, K b → ∃ y, K y ∧ step u b 1 = scale p.rate y

/-- Rewards need not be homogeneous or specified by one fixed rule. -/
def Allowed (x : Profile) (z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ L : ℝ, 0 ≤ L → (∀ w : ℝ, 0 ≤ w → w < 1/4 → x w ≤ L) → z ≤ L * area

def width (w : ℝ) : ℝ := (1/4 - 2*w)/(1 + 8*w)

private def major (w : ℝ) : ℝ :=
  1/4 + (-4)*w + 32*w^2 + (-192)*w^3 + 512*w^4

private theorem width_major (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) (1/8)) :
    width w ≤ major w := by
  unfold width
  apply (div_le_iff₀ (by linarith only [hw.1] : (0 : ℝ) < 1+8*w)).mpr
  have h : 0 ≤ 64*w^3 * (1-8*w)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hw.1 3)) (sq_nonneg _)
  unfold major
  linarith only [h]

private theorem major_integral : (∫ w in (0:ℝ)..(1/8), major w) = area := by
  have h₀ : IntervalIntegrable (fun _ : ℝ => (1/4:ℝ)) volume 0 (1/8) :=
    continuous_const.intervalIntegrable _ _
  have h₁ : IntervalIntegrable (fun w : ℝ => -4*w) volume 0 (1/8) :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have h (c : ℝ) (m : ℕ) : IntervalIntegrable (fun w : ℝ => c*w^m) volume 0 (1/8) :=
    (continuous_const.mul (continuous_id'.pow m)).intervalIntegrable _ _
  unfold major
  rw [intervalIntegral.integral_add (((h₀.add h₁).add (h 32 2)).add (h (-192) 3)) (h 512 4),
      intervalIntegral.integral_add ((h₀.add h₁).add (h 32 2)) (h (-192) 3),
      intervalIntegral.integral_add (h₀.add h₁) (h 32 2),
      intervalIntegral.integral_add h₀ h₁,
      intervalIntegral.integral_const_mul (-4:ℝ) (fun w : ℝ => w)]
  norm_num [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, area]

theorem notch_area : (∫ w in (0:ℝ)..(1/8), width w) ≤ area := by
  have hw : ContinuousOn width (Set.uIcc (0:ℝ) (1/8)) := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/8)]
    exact (continuous_const.sub (continuous_const.mul continuous_id')).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id')).continuousOn
      (fun w hw => by dsimp; linarith only [hw.1])
  have hp : Continuous major := by unfold major; fun_prop
  rw [← major_integral]
  exact intervalIntegral.integral_mono_on (by norm_num) hw.intervalIntegrable
    (hp.intervalIntegrable _ _) width_major

theorem allowed_of_width {x : Profile} {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ L : ℝ, 0 ≤ L → (∀ w : ℝ, 0 ≤ w → w < 1/4 → x w ≤ L) →
      z ≤ ∫ w in (0:ℝ)..(1/8), L * width w) : Allowed x z := by
  refine ⟨hz, fun L hl hb => (h L hl hb).trans ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left notch_area hl

variable {p : Parameters}

inductive Node where
  | profile (x : Profile)
  | free (f : ℝ)

def Valid (A : System p) : Node → Prop
  | .profile x => A.good x
  | .free f => 0 ≤ f

def Mass (A : System p) : Node → ℝ
  | .profile x => A.mass x
  | .free f => f

variable {σ : Type*}

/-- Each node in a finite acyclic computation has a finite derivation.
Shared children may be used repeatedly. Only the ordinary constructor
produces a reusable profile. A terminal step consumes a profile and a
scalar of dimensions e+1 and e and yields a scalar of dimension e+2. -/
inductive Built (A : System p) (seed : σ → ℕ × Node) : ℕ → Node → Prop where
  | init (i : σ) : Built A seed (seed i).1 (seed i).2
  | ordinary {e x f} (u : Cut) :
      Built A seed (e+1) (.profile x) → Built A seed e (.free f) →
      Built A seed (e+2) (.profile (A.step u x f))
  | terminal {e x f z} (u : Cut) :
      Built A seed (e+1) (.profile x) → Built A seed e (.free f) → Allowed x z →
      Built A seed (e+2) (.free (A.mass (A.step u x f) + z))

def Controlled (A : System p) (C : ℝ) (e : ℕ) : Node → Prop
  | .profile x => A.good x ∧ ∃ b, A.K b ∧ x ≤ scale (C * p.rate^e) b
  | .free f => 0 ≤ f ∧ f ≤ C * p.rate^(e+1)

variable {A : System p} {seed : σ → ℕ × Node} {C : ℝ}

private theorem one_seed (e : ℕ) (x : Node) (hv : Valid A x) :
    ∃ c : ℝ, ∀ C : ℝ, c ≤ C → Controlled A C e x := by
  have hr := p.rate_pos
  cases x with
  | profile x =>
    obtain ⟨L,hL⟩ := A.bounded x hv
    refine ⟨2*L / p.rate^e, fun C h => ⟨hv, _, A.start, ?_⟩⟩
    have ht := (div_le_iff₀ (by positivity : 0 < p.rate^e)).mp h
    intro w
    change x w ≤ C * p.rate^e * (1/2)
    linarith only [ht, hL w]
  | free f =>
    refine ⟨f / p.rate^(e+1), fun C h => ⟨hv, ?_⟩⟩
    exact (div_le_iff₀ (by positivity : 0 < p.rate^(e+1))).mp h

theorem finite_seeds [Finite σ] (hv : ∀ i, Valid A (seed i).2) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, Controlled A C (seed i).1 (seed i).2 := by
  let c (i : σ) := (one_seed (seed i).1 (seed i).2 (hv i)).choose
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 d, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun i => ?_⟩
  apply (one_seed (seed i).1 (seed i).2 (hv i)).choose_spec
  exact le_trans (hd (Set.mem_range_self i)) (le_max_right _ _)

private theorem advance {e : ℕ} {x : Profile} {f : ℝ} (hc : 0 < C) (u : Cut)
    (hx : Controlled A C (e+1) (.profile x)) (hf : Controlled A C e (.free f)) :
    Controlled A C (e+2) (.profile (A.step u x f)) := by
  have hr := p.rate_pos
  have ht : 0 < C * p.rate^(e+1) := by positivity
  obtain ⟨gx,b,hb,xb⟩ := hx
  obtain ⟨h0,h1⟩ := hf
  obtain ⟨y,hy,ey⟩ := A.invariant u b hb
  refine ⟨A.good_step u x f gx h0,y,hy,?_⟩
  have h := A.mono u x b f _ gx hb h0 ht xb h1
  rw [A.homogeneous u b _ hb ht, ey] at h
  refine le_trans h ?_
  intro w
  simp only [scale, pow_succ p.rate (e+1), mul_assoc, le_refl]

theorem all_stages (hc : 0 < C) (hseed : ∀ i, Controlled A C (seed i).1 (seed i).2)
    {e : ℕ} {x : Node} (h : Built A seed e x) : Controlled A C e x := by
  induction h with
  | init i => exact hseed i
  | ordinary u _ _ hx hf => exact advance hc u hx hf
  | @terminal e x f z u _ _ hz hx hf =>
    have hr := p.rate_pos
    obtain ⟨gy,y,hy,ay⟩ := advance hc u hx hf
    have hM := A.mass_dom _ y _ gy hy (by positivity) ay
    obtain ⟨_,b,hb,xb⟩ := hx
    have hZ := hz.2 (C * p.rate^(e+1) * p.cap)
      (mul_nonneg (by positivity) p.cap_nn) (fun w hw hw' =>
        (xb w).trans (mul_le_mul_of_nonneg_left (A.low _ hb w hw hw') (by positivity)))
    refine ⟨add_nonneg (A.mass_nn _ gy) hz.1, (add_le_add hM hZ).trans ?_⟩
    calc
      C * p.rate^(e+2) * p.budget + C * p.rate^(e+1) * p.cap * area =
          C * p.rate^(e+1) * (p.rate * p.budget + p.cap * area) := by rw [pow_succ p.rate (e+1)]; ring
      _ ≤ C * p.rate^(e+1) * (p.rate * p.rate) :=
        mul_le_mul_of_nonneg_left p.slack.le (by positivity)
      _ = C * p.rate^(e+2+1) := by rw [pow_succ p.rate (e+2), pow_succ p.rate (e+1)]; ring

/-- One constant for all dimensions, all schedules and both sorts of output. -/
theorem uniform_mass [Finite σ] (hv : ∀ i, Valid A (seed i).2) :
    ∃ C : ℝ, 0 < C ∧ ∀ e x, Built A seed e x →
      0 ≤ Mass A x ∧ Mass A x ≤ C * p.rate^e := by
  obtain ⟨C,hc,hs⟩ := finite_seeds hv
  refine ⟨C,hc,fun e x h => ?_⟩
  have hbound := all_stages hc hs h
  have hr := p.rate_pos
  cases x with
  | profile x =>
    obtain ⟨gx,b,hb,xb⟩ := hbound
    have hM := A.mass_dom x b _ gx hb (by positivity) xb
    exact ⟨A.mass_nn _ gx,hM.trans
      (mul_le_of_le_one_right (by positivity) p.budget_le)⟩
  | free f =>
    obtain ⟨h0,h1⟩ := hbound
    rw [pow_succ, ← mul_assoc] at h1
    exact ⟨h0,h1.trans (mul_le_of_le_one_right (by positivity) p.rate_le)⟩

/-- The result holds along arbitrary unbounded-in-the-limit dimension
sequences. Dimensions need not be consecutive or strictly increasing. -/
theorem rate_ceiling [Finite σ] (hv : ∀ i, Valid A (seed i).2)
    (d : ℕ → ℕ) (x : ℕ → Node) (hd : Tendsto d atTop atTop)
    (hx : ∀ i, Built A seed (d i) (x i)) :
    limsup (fun i => Mass A (x i) ^ ((d i : ℝ)⁻¹)) atTop ≤ p.rate := by
  obtain ⟨C,_,hc⟩ := uniform_mass hv
  have hm (i : ℕ) := hc _ _ (hx i)
  by_contra h
  obtain ⟨R,hr,hR⟩ := exists_between (lt_of_not_ge h)
  have hr0 := p.rate_pos
  have hr1 := hr0.trans hr
  have ht := (tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hr0).mpr hr)).comp hd
  apply hR.not_ge
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop
    (fun i => Real.rpow_nonneg (hm i).1 _)) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop C),
    hd.eventually (eventually_gt_atTop 0)] with i hC hi
  change C ≤ (R / p.rate) ^ d i at hC
  rw [div_pow] at hC
  have hs := (le_div_iff₀ (pow_pos hr0 (d i))).mp hC
  exact (Real.rpow_le_rpow (hm i).1 ((hm i).2.trans hs)
    (show 0 ≤ (d i : ℝ)⁻¹ by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast hr1.le hi.ne')

#print axioms mass_from_score
#print axioms notch_area
#print axioms allowed_of_width
#print axioms finite_seeds
#print axioms all_stages
#print axioms uniform_mass
#print axioms rate_ceiling

end AffineCap.Iteration
