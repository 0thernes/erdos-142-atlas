-- Area.lean
-- SPDX-License-Identifier: MIT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integral comparison for a moving affine cut. The two branches are measured
in coordinates [0,1] and [-1,1]. -/
namespace Tower
open MeasureTheory
noncomputable section

def loss (d t : ℝ) := ∫ x in (0:ℝ)..1, |d - t*x|
def gain (d t : ℝ) := ∫ x in (-1:ℝ)..1, max (d - t*x) 0

theorem line (d t a b : ℝ) :
    (∫ x in a..b, d - t*x) = (b-a)*d-t*((b^2-a^2)/2) := by
  rw [intervalIntegral.integral_sub (f := fun _ => d) (g := fun x => t*x)
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]

theorem same {a b : ℝ} {f g : ℝ → ℝ} (h : a ≤ b)
    (e : ∀ x ∈ Set.Icc a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr
  rwa [Set.uIcc_of_le h]

theorem crossing {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (h : d ≤ t) :
    loss d t = (d^2+(t-d)^2)/(2*t) ∧ gain d t = (d+t)^2/(2*t) := by
  have h0 : 0 ≤ d/t := div_nonneg hd ht.le
  have h1 : d/t ≤ 1 := (div_le_iff₀ ht).2 (by linarith)
  have hn : -1 ≤ d/t := by linarith
  have l : ∀ x : ℝ, x ≤ d/t → 0 ≤ d - t*x :=
    fun x hx => by linarith [(le_div_iff₀ ht).1 hx]
  have r : ∀ x : ℝ, d/t ≤ x → d - t*x ≤ 0 :=
    fun x hx => by linarith [(div_le_iff₀ ht).1 hx]
  have c : Continuous fun x : ℝ => d - t*x := continuous_const.sub (continuous_const.mul continuous_id')
  constructor
  · unfold loss
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (c.abs.intervalIntegrable 0 (d/t)) (c.abs.intervalIntegrable (d/t) 1),
      same (f := fun x => |d - t*x|) (g := fun x => d - t*x) h0
        (fun x hx => abs_of_nonneg (l x hx.2)),
      same (f := fun x => |d - t*x|) (g := fun x => -(d - t*x)) h1
        (fun x hx => abs_of_nonpos (r x hx.1)),
      intervalIntegral.integral_neg, line, line]
    field_simp
    ring
  · unfold gain
    have m := c.max (continuous_const (y := (0:ℝ)))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (m.intervalIntegrable (-1) (d/t)) (m.intervalIntegrable (d/t) 1),
      same (f := fun x => max (d - t*x) 0) (g := fun x => d - t*x) hn
        (fun x hx => max_eq_left (l x hx.2)),
      same (f := fun x => max (d - t*x) 0) (g := fun _ => 0) h1
        (fun x hx => max_eq_right (r x hx.1)),
      line, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring

theorem area {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    gain d t ≤ 5 * loss d t := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    unfold gain loss
    simp only [zero_mul, sub_zero, abs_of_nonneg hd, max_eq_left hd,
      intervalIntegral.integral_const, smul_eq_mul]
    linarith
  rcases le_total d t with h | h
  · obtain ⟨u,v⟩ := crossing hd ht h
    rw [u,v]
    field_simp
    nlinarith [sq_nonneg (3*d-2*t)]
  · unfold gain loss
    have aux : ∀ x : ℝ, x ≤ 1 → 0 ≤ d-t*x := fun x hx => by nlinarith
    rw [same (f := fun x => |d - t*x|) (g := fun x => d - t*x) (by norm_num : (0:ℝ) ≤ 1)
          (fun x hx => abs_of_nonneg (aux x hx.2)),
        same (f := fun x => max (d - t*x) 0) (g := fun x => d - t*x) (by norm_num : (-1:ℝ) ≤ 1)
          (fun x hx => max_eq_left (aux x hx.2)), line, line]
    linarith
end
end Tower

-- Rows.lean
-- SPDX-License-Identifier: MIT
namespace Tower
open MeasureTheory
noncomputable section

structure Profile where
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  L : ℝ
  cl : Continuous lo
  ch : Continuous hi
  hl : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ lo x ∧ lo x ≤ L
  hh : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ hi x
  peak : ∃ x ∈ Set.Icc (0:ℝ) 1, lo x = L

def Profile.A (p : Profile) := ∫ x in (0:ℝ)..1, p.lo x
def Profile.G (p : Profile) := (∫ x in (-1:ℝ)..1, p.hi x)/2
def Profile.W (p : Profile) (c : ℝ) := p.G + c*(p.L + p.A)
def Profile.P (p : Profile) := p.W (5/4)

structure Cut where
  d : ℝ
  t : ℝ
  d0 : 0 ≤ d
  d1 : d ≤ 1/4
  t0 : 0 ≤ t
  t1 : t ≤ d + 1/4

def low (p : Profile) (r : ℝ) :=
  ∫ x in (max 0 (-4*r))..(min 1 (1-4*r)), p.lo x
def high (p : Profile) (r : ℝ) :=
  ((∫ x in (min 1 (max 0 (1-4*r)))..1, p.lo x) +
   (∫ x in (max (-1) (-1-4*r))..1, p.hi x))/2

/-- Exact rows for the doubled homogeneous kernel on nonnegative profiles. -/
structure Step (p q : Profile) (c : Cut) : Prop where
  lo : ∀ x ∈ Set.Icc (0:ℝ) 1, q.lo x = low p (c.d-c.t*x)
  hi : ∀ x ∈ Set.Icc (-1:ℝ) 1, q.hi x = high p (c.d-c.t*x)

theorem cap (p : Profile) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, p.lo x) ≤ (b-a)*p.L := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    (p.cl.intervalIntegrable _ _) (continuous_const (y := p.L) |>.intervalIntegrable _ _)
    (fun x hx => (p.hl x ⟨ha.trans hx.1,hx.2.trans hb⟩).2)
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

theorem apos (p : Profile) : 0 ≤ p.A :=
  intervalIntegral.integral_nonneg (by norm_num) (fun x hx => (p.hl x hx).1)

theorem lpos (p : Profile) : 0 ≤ p.L :=
  (p.hl 0 ⟨le_rfl, by norm_num⟩).1.trans (p.hl 0 ⟨le_rfl, by norm_num⟩).2

theorem restrictRow {f : ℝ → ℝ} {a b u v : ℝ} (hf : Continuous f)
    (h : ∀ x ∈ Set.Icc u v, 0 ≤ f x) (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
    (∫ x in a..b, f x) ≤ ∫ x in u..v, f x := by
  apply intervalIntegral.integral_mono_interval ha hab hb _ (hf.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact h x ⟨hx.1.le,hx.2⟩

theorem lowBound (p : Profile) {r : ℝ} (h : -(1/4) ≤ r) (k : r ≤ 1/4) :
    low p r ≤ p.A ∧ low p r ≤ p.L - (4*p.L)*|r| := by
  have hu : max 0 (-4*r) ≤ min 1 (1-4*r) := by
    exact max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
  have ha := le_max_left (0:ℝ) (-4*r)
  have hb := min_le_left (1:ℝ) (1-4*r)
  constructor
  · exact restrictRow p.cl (fun x hx => (p.hl x hx).1) ha hu hb
  · unfold low
    refine (cap p ha hu hb).trans ?_
    rcases le_total 0 r with hr|hr
    · rw [max_eq_left (by linarith : -4*r ≤ 0), min_eq_right (by linarith : 1-4*r ≤ 1),
          abs_of_nonneg hr]
      exact le_of_eq (by ring)
    · rw [max_eq_right (by linarith : 0 ≤ -4*r), min_eq_left (by linarith : 1 ≤ 1-4*r),
          abs_of_nonpos hr]
      exact le_of_eq (by ring)

theorem highBound (p : Profile) {r : ℝ} (h : -(1/4) ≤ r) :
    high p r ≤ p.G + (2*p.L)*max r 0 := by
  have e := restrictRow p.ch p.hh (le_max_left (-1:ℝ) (-1-4*r))
    (max_le (by norm_num) (by linarith) : max (-1:ℝ) (-1-4*r) ≤ 1) le_rfl
  have a := cap p (le_min (by norm_num) (le_max_left 0 (1-4*r)) : 0 ≤ min 1 (max 0 (1-4*r)))
    (min_le_left _ _) le_rfl
  have b : 1 - min 1 (max 0 (1-4*r)) ≤ 4*max r 0 := by
    have u := le_max_right (0:ℝ) (1-4*r)
    have v := le_max_left r (0:ℝ)
    have w := le_max_right r (0:ℝ)
    exact sub_le_iff_le_add.mpr (by
      have : 1-4*max r 0 ≤ min 1 (max 0 (1-4*r)) := le_min (by linarith) (by linarith)
      linarith)
  unfold high Profile.G
  linarith [mul_le_mul_of_nonneg_right b (lpos p)]

theorem Cut.range (c : Cut) {x : ℝ} (hx : x ≤ 1) : -(1/4) ≤ c.d - c.t*x := by
  nlinarith [c.t0, c.t1]
end
end Tower

-- Contraction.lean
-- SPDX-License-Identifier: MIT
namespace Tower
open MeasureTheory
noncomputable section

theorem Step.lowCaps {p q : Profile} {c : Cut} (s : Step p q c) :
    q.L ≤ p.A ∧ q.A ≤ p.L - 4*p.L*loss c.d c.t := by
  have b : ∀ x ∈ Set.Icc (0:ℝ) 1, q.lo x ≤ p.A ∧
      q.lo x ≤ p.L - (4*p.L)*|c.d-c.t*x| := by
    intro x hx
    rw [s.lo x hx]
    exact lowBound p (c.range hx.2) (by nlinarith [c.t0,c.d1,hx.1])
  obtain ⟨z,hz,he⟩ := q.peak
  refine ⟨he ▸ (b z hz).1, ?_⟩
  have hl : Continuous fun x : ℝ => 4*p.L*|c.d-c.t*x| :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id')).abs
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x => p.L - (4*p.L)*|c.d-c.t*x|) (by norm_num : (0:ℝ) ≤ 1)
    (q.cl.intervalIntegrable _ _) ((continuous_const.sub hl).intervalIntegrable _ _)
    (fun x hx => (b x hx).2)
  rw [intervalIntegral.integral_sub (f := fun _ => p.L)
      (continuous_const.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul] at h
  exact h

theorem Step.highCap {p q : Profile} {c : Cut} (s : Step p q c) :
    q.G ≤ p.G + p.L*gain c.d c.t := by
  have hl : Continuous fun x : ℝ => 2*p.L*max (c.d-c.t*x) 0 :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id')).max continuous_const)
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x => p.G + 2*p.L*max (c.d-c.t*x) 0) (by norm_num : (-1:ℝ) ≤ 1)
    (q.ch.intervalIntegrable _ _) ((continuous_const.add hl).intervalIntegrable _ _)
    (fun x hx => by rw [s.hi x hx]; exact highBound p (c.range hx.2))
  rw [intervalIntegral.integral_add (f := fun _ => p.G)
      (continuous_const.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at h
  unfold gain
  change (∫ x in (-1:ℝ)..1, q.hi x)/2 ≤ _
  linarith

theorem Step.budget {p q : Profile} {c : Cut} (s : Step p q c) :
    q.G + 5/4 * q.A ≤ p.G + 5/4 * p.L := by
  linarith [s.highCap,s.lowCaps.2,mul_le_mul_of_nonneg_left (area c.d0 c.t0) (lpos p)]

theorem Step.contract {p q : Profile} {c : Cut} (s : Step p q c) :
    q.P ≤ p.P := by
  unfold Profile.P Profile.W
  linarith [s.lowCaps.1,s.budget]

theorem Step.terminal {p q : Profile} {c : Cut} (s : Step p q c)
    {n : ℝ} (hn : n ≤ p.A/32) :
    q.A/4 + q.G/2 + 2*n ≤ p.P/2 := by
  unfold Profile.P Profile.W
  linarith [s.budget,apos p,apos q]

inductive Word : ℕ → Profile → Profile → Prop where
  | nil (p : Profile) : Word 0 p p
  | snoc {k : ℕ} {p q r : Profile} {c : Cut} :
    Word k p q → Step q r c → Word (k+1) p r

theorem Word.contract {k : ℕ} {p q : Profile} (h : Word k p q) :
    q.P ≤ p.P := by
  induction h with
  | nil => exact le_rfl
  | snoc _ s ih => exact s.contract.trans ih

theorem suffix {k : ℕ} {p q r : Profile} {c : Cut} (w : Word k p q) (s : Step q r c)
    {n u : ℝ} (hn : n ≤ q.A/32) (hu : 0 ≤ u) (hu' : u ≤ 25/28)
    (hL : p.L ≤ u) (hG : p.G ≤ 625/168) :
    u^(k+1)*(r.A/4 + r.G/2 + 2*n) ≤ (125/42)*(25/28:ℝ)^(k+1) := by
  have a : p.A ≤ p.L := by
    simpa [Profile.A] using cap p (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
  have hp : p.P/2 ≤ 125/42 := by
    unfold Profile.P Profile.W
    linarith
  have loss' : r.A/4 + r.G/2 + 2*n ≤ 125/42 :=
    (s.terminal hn).trans ((div_le_div_of_nonneg_right w.contract (by norm_num : (0:ℝ) ≤ 2)).trans hp)
  rw [mul_comm (125/42:ℝ)]
  exact (mul_le_mul_of_nonneg_left loss' (pow_nonneg hu _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' _) (by norm_num))

/-- A bracket for the crossing obtained from a decreasing rescaled score. -/
theorem crossingError {a b E : ℝ} (ha : 0 < a) (h : b*b ≤ a*(a+E)) :
    b-a ≤ E/2 := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith [sq_nonneg (b-a)]
end
end Tower

-- Sharp.lean
-- SPDX-License-Identifier: MIT
namespace Tower
open MeasureTheory
noncomputable section

/-- Low indicator and its exact image for β = 1/6 and slope 1/2. -/
def source : Profile where
  lo := fun _ => 1
  hi := fun _ => 0
  L := 1
  cl := continuous_const
  ch := continuous_const
  hl := by intros; norm_num
  hh := by intros; exact le_rfl
  peak := ⟨0, ⟨le_rfl,by norm_num⟩,rfl⟩

def witnessCut : Cut := ⟨1/12,1/8,by norm_num,by norm_num,by norm_num,by norm_num⟩

def imageLow : Profile where
  lo := fun x => 1 - 4*|1/12-1/8*x|
  hi := fun x => 2*max (1/12-1/8*x) 0
  L := 1
  cl := continuous_const.sub
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id')).abs)
  ch := continuous_const.mul
    ((continuous_const.sub (continuous_const.mul continuous_id')).max continuous_const)
  hl := by
    intro x hx
    have : |1/12-1/8*x| ≤ 1/4 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
    constructor
    · linarith
    · linarith [abs_nonneg (1/12-1/8*x)]
  hh := fun x _ => mul_nonneg (by norm_num) (le_max_right _ _)
  peak := ⟨2/3, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem witnessStep : Step source imageLow witnessCut := by
  have lo : ∀ r : ℝ, 1 - 4*|r| = low source r := by
    intro r
    unfold low
    simp only [source, intervalIntegral.integral_const, smul_eq_mul]
    rcases le_total 0 r with hr|hr
    · rw [max_eq_left (by linarith : -4*r ≤ 0), min_eq_right (by linarith : 1-4*r ≤ 1),
          abs_of_nonneg hr]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ -4*r), min_eq_left (by linarith : 1 ≤ 1-4*r),
          abs_of_nonpos hr]
      ring
  have hi : ∀ r : ℝ, r ≤ 1/4 → 2*max r 0 = high source r := by
    intro r hr
    unfold high
    simp only [source, intervalIntegral.integral_const, smul_eq_mul,
               max_eq_right (by linarith : 0 ≤ 1-4*r)]
    rcases le_total 0 r with h|h
    · rw [max_eq_left h, min_eq_right (by linarith : 1-4*r ≤ 1)]
      ring
    · rw [max_eq_right h, min_eq_left (by linarith : 1 ≤ 1-4*r)]
      ring
  exact ⟨fun x _ => lo (1/12-1/8*x), fun x hx => hi (1/12-1/8*x) (by linarith [hx.1])⟩

theorem witnessAverage : imageLow.A = 31/36 ∧ imageLow.G = 25/144 := by
  obtain ⟨u,v⟩ := crossing (d := 1/12) (t := 1/8) (by norm_num) (by norm_num) (by norm_num)
  unfold loss at u
  unfold gain at v
  constructor
  · change (∫ x in (0:ℝ)..1, (1:ℝ) - 4*|1/12-1/8*x|) = _
    have hl : Continuous fun x : ℝ => 4*|1/12-1/8*x| :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id')).abs
    rw [intervalIntegral.integral_sub (f := fun _ => (1:ℝ))
          (continuous_const.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, u]
    norm_num
  · change (∫ x in (-1:ℝ)..1, (2:ℝ) * max (1/12-1/8*x) 0)/2 = _
    rw [intervalIntegral.integral_const_mul, v]
    norm_num

theorem excess (c : ℝ) :
    imageLow.W c - source.W c = 5/36*(5/4-c) := by
  unfold Profile.W
  rw [witnessAverage.1,witnessAverage.2]
  simp only [source, Profile.A, Profile.G, imageLow, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Optimal common coefficient, quantified over all actual kernel steps. -/
theorem sharp (c : ℝ) :
    (∀ (p q : Profile) (d : Cut), Step p q d → q.W c ≤ p.W c) ↔ 5/4 ≤ c := by
  constructor
  · intro h
    linarith [h source imageLow witnessCut witnessStep, excess c]
  · intro h p q d s
    have aq : q.A ≤ q.L := by
      simpa [Profile.A] using cap q (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
    have ap : p.A ≤ p.L := by
      simpa [Profile.A] using cap p (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
    have z : q.L + q.A ≤ p.L + p.A := by linarith [s.lowCaps.1]
    have w := mul_le_mul_of_nonneg_left z (sub_nonneg.mpr h)
    have l := s.contract
    unfold Profile.P Profile.W at l
    unfold Profile.W
    linarith
end
end Tower

-- Upper.lean
-- SPDX-License-Identifier: MIT
namespace Tower
open MeasureTheory
noncomputable section

/-! Supremum estimates for the doubled homogeneous kernels. A nonnegative
input of supremum at most one has P at most 7/2. The final step converts P
back into bounds on every output value, including the high branch. -/

theorem unitBudget (p : Profile) (hl : p.L ≤ 1)
    (hh : ∀ x ∈ Set.Icc (-1:ℝ) 1, p.hi x ≤ 1) : p.P ≤ 7/2 := by
  have ha : p.A ≤ p.L := by
    simpa [Profile.A] using cap p (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (-1:ℝ) ≤ 1) (p.ch.intervalIntegrable _ _)
    ((continuous_const (y := (1:ℝ))).intervalIntegrable _ _) hh
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold Profile.P Profile.W Profile.G
  linarith

theorem Step.supBound {p q : Profile} {c : Cut} (s : Step p q c) :
    q.L ≤ p.P ∧ ∀ x ∈ Set.Icc (-1:ℝ) 1, q.hi x ≤ p.P := by
  have hg : 0 ≤ p.G := by
    unfold Profile.G
    exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num) p.hh) (by norm_num)
  constructor
  · unfold Profile.P Profile.W
    linarith [s.lowCaps.1, apos p, lpos p]
  · intro x hx
    let r := c.d - c.t*x
    have hr : -(1/4) ≤ r := c.range hx.2
    have hlow := restrictRow p.cl (fun u hu => (p.hl u hu).1)
      (le_min (by norm_num) (le_max_left 0 (1-4*r)) : 0 ≤ min 1 (max 0 (1-4*r)))
      (min_le_left _ _) le_rfl
    have hhigh := restrictRow p.ch p.hh (le_max_left (-1:ℝ) (-1-4*r))
      (max_le (by norm_num) (by linarith) : max (-1:ℝ) (-1-4*r) ≤ 1) le_rfl
    rw [s.hi x hx]
    calc
      high p r ≤ p.G + p.A/2 := by
        unfold high Profile.G Profile.A
        linarith
      _ ≤ p.P := by
        unfold Profile.P Profile.W
        linarith [apos p, lpos p]

theorem Word.supBound {k : ℕ} {p q r : Profile} {c : Cut}
    (w : Word k p q) (s : Step q r c) (hl : p.L ≤ 1)
    (hh : ∀ x ∈ Set.Icc (-1:ℝ) 1, p.hi x ≤ 1) :
    r.L ≤ 7/2 ∧ ∀ x ∈ Set.Icc (-1:ℝ) 1, r.hi x ≤ 7/2 := by
  have h := w.contract.trans (unitBudget p hl hh)
  exact ⟨s.supBound.1.trans h, fun x hx => (s.supBound.2 x hx).trans h⟩

/-- Indicator of the entire high branch. -/
def highOnly : Profile where
  lo := fun _ => 0
  hi := fun _ => 1
  L := 0
  cl := continuous_const
  ch := continuous_const
  hl := fun _ _ => ⟨le_rfl, le_rfl⟩
  hh := fun _ _ => by norm_num
  peak := ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩

def invariantCut : Cut where
  d := 1/8
  t := 1/8
  d0 := by norm_num
  d1 := by norm_num
  t0 := by norm_num
  t1 := by norm_num

theorem fixedHigh : Step highOnly highOnly invariantCut := by
  constructor
  · intro x _
    simp [low, highOnly]
  · intro x hx
    have h : -1 - 4*((1:ℝ)/8-1/8*x) ≤ -1 := by linarith [hx.2]
    change (1:ℝ) = high highOnly (1/8-1/8*x)
    unfold high
    rw [max_eq_left h]
    norm_num [highOnly, intervalIntegral.integral_const, smul_eq_mul]

theorem fixedWord (k : ℕ) : Word k highOnly highOnly := by
  induction k with
  | zero => exact Word.nil _
  | succ _ ih => exact Word.snoc ih fixedHigh

/-- For every length there is a unit input whose output attains one. -/
theorem productLower (k : ℕ) :
    ∃ p : Profile, p.L ≤ 1 ∧ (∀ x ∈ Set.Icc (-1:ℝ) 1, p.hi x ≤ 1) ∧
      Word k p p ∧ p.hi 0 = 1 :=
  ⟨highOnly, by norm_num [highOnly], fun _ _ => le_rfl, fixedWord k, rfl⟩

end
end Tower

-- Total.lean
-- SPDX-License-Identifier: MIT

/-! Every prescribed sequence of admissible cuts has an actual trajectory.
The branch extensions outside their physical intervals are immaterial. -/
namespace Tower
open MeasureTheory
noncomputable section

theorem movingIntegral {f a b : ℝ → ℝ} (hf : Continuous f)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => ∫ y in a x..b x, f y := by
  have hp := intervalIntegral.continuous_primitive (μ := volume) hf.intervalIntegrable 0
  have e : (fun x => ∫ y in a x..b x, f y) =
      fun x => (∫ y in (0:ℝ)..b x, f y) - ∫ y in (0:ℝ)..a x, f y := by
    funext x
    exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  rw [e]
  exact (hp.comp hb).sub (hp.comp ha)

theorem lowPos (p : Profile) {r : ℝ} (h : -(1/4) ≤ r) (k : r ≤ 1/4) :
    0 ≤ low p r := by
  have hu : max 0 (-4*r) ≤ min 1 (1-4*r) :=
    max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
  exact intervalIntegral.integral_nonneg hu fun x hx =>
    (p.hl x ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩).1

theorem highPos (p : Profile) {r : ℝ} (h : -(1/4) ≤ r) :
    0 ≤ high p r := by
  unfold high
  refine div_nonneg (add_nonneg ?_ ?_) (by norm_num)
  · apply intervalIntegral.integral_nonneg (min_le_left _ _)
    intro x hx
    exact (p.hl x ⟨(le_min (by norm_num) (le_max_left _ _)).trans hx.1,hx.2⟩).1
  · apply intervalIntegral.integral_nonneg (max_le (by norm_num) (by linarith))
    intro x hx
    exact p.hh x ⟨(le_max_left _ _).trans hx.1, hx.2⟩

theorem stepExists (p : Profile) (c : Cut) : ∃ q : Profile, Step p q c := by
  let r := fun x : ℝ => c.d-c.t*x
  have cr : Continuous r := continuous_const.sub (continuous_const.mul continuous_id')
  have s : Continuous fun x => 1-4*r x :=
    continuous_const.sub (continuous_const.mul cr)
  have cl : Continuous fun x => low p (r x) := by
    unfold low
    apply movingIntegral p.cl
    · exact continuous_const.max (continuous_const.mul cr)
    · exact continuous_const.min s
  have ch : Continuous fun x => high p (r x) := by
    unfold high
    apply Continuous.div_const
    apply Continuous.add
    · apply movingIntegral p.cl
      · exact continuous_const.min (continuous_const.max s)
      · exact continuous_const
    · apply movingIntegral p.ch
      · exact continuous_const.max (continuous_const.sub (continuous_const.mul cr))
      · exact continuous_const
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) cl.continuousOn
  refine ⟨⟨fun x => low p (r x), fun x => high p (r x), low p (r a), cl, ch,
    ?_, ?_, ⟨a,ha,rfl⟩⟩, ⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
  · intro x hx
    exact ⟨lowPos p (c.range hx.2) (by nlinarith [c.t0,c.d1,hx.1]), hm hx⟩
  · intro x hx
    exact highPos p (c.range hx.2)

/-- A single infinite sequence realizes every finite prefix and its bound. -/
theorem trajectory (p : Profile) (c : ℕ → Cut) :
    ∃ f : ℕ → Profile, f 0 = p ∧ (∀ n, Step (f n) (f (n+1)) (c n)) ∧
      (∀ n, Word n p (f n)) ∧ (∀ n, (f n).P ≤ p.P) := by
  let f : ℕ → Profile := Nat.rec p (fun n q => Classical.choose (stepExists q (c n)))
  have hs : ∀ n, Step (f n) (f (n+1)) (c n) :=
    fun n => Classical.choose_spec (stepExists (f n) (c n))
  have hw : ∀ n, Word n p (f n) := by
    intro n
    induction n with
    | zero => exact Word.nil p
    | succ n ih => exact Word.snoc ih (hs n)
  exact ⟨f,rfl,hs,hw,fun n => (hw n).contract⟩
end
end Tower

-- Limit.lean
-- SPDX-License-Identifier: MIT

/-! From finite score estimates to the all-depth optimum. This reduction does
not assume the existence of an optimizing profile, a limiting score or its
crossing. Its input is a family of finite zero-start maxima and a family of
feasible-rate sets, subject to the hypotheses below. -/
namespace Tower.Depth
open Filter Topology
noncomputable section

def rangeRates := Set.Icc (14/25 : ℝ) (7/10)
def tail (n : ℕ) : ℝ := (125/42)*(25/28 : ℝ)^n
def optimum (s : Set ℝ) : ℝ := sSup (insert (14/25 : ℝ) s)
def allDepths (D : ℕ → Set ℝ) : ℝ := sSup {y | ∃ m : ℕ, 1 ≤ m ∧ y = optimum (D m)}

/-- F n is the maximum score from zero and D n is the set of feasible rates.
The two explicit tail hypotheses correspond to removing a main start and
to truncating a longer zero-start schedule, respectively. -/
structure Estimates (F : ℕ → ℝ → ℝ) (D : ℕ → Set ℝ) : Prop where
  ceiling : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ D n, x ≤ 7/10
  padding : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → D m ⊆ D n
  cont : ∀ {n : ℕ}, 1 ≤ n → ContinuousOn (F n) rangeRates
  top : ∀ {n : ℕ}, 1 ≤ n → F n (7/10) ≤ 7/10
  lift : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ rangeRates, x ≤ F n x → x ∈ D n
  restart : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ rangeRates, x ∈ D n → x ≤ F n x + tail n
  truncate : ∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ∀ x ∈ rangeRates, F n x ≤ F k x + tail k
  scale : ∀ {n : ℕ}, 1 ≤ n → ∀ r ∈ rangeRates, ∀ x ∈ rangeRates,
    r ≤ x → x * F n x ≤ r * F n r

theorem tail_nonneg (k : ℕ) : 0 ≤ tail k :=
  mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)

theorem tail_zero : Tendsto tail atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (25/28 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold tail
  simpa using h.const_mul (125/42 : ℝ)

variable {F : ℕ → ℝ → ℝ} {D : ℕ → Set ℝ}

/-- A crossing clipped at the floor. -/
def Cross (f : ℝ → ℝ) (r : ℝ) : Prop :=
  r ∈ rangeRates ∧ f r ≤ r ∧ (r = 14/25 ∨ f r = r)

theorem Estimates.crossing (h : Estimates F D) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r, Cross (F k) r := by
  by_cases hb : F k (14/25) ≤ 14/25
  · exact ⟨14/25, ⟨le_rfl, by norm_num⟩, hb, Or.inl rfl⟩
  have hc : ContinuousOn (fun x => x - F k x) (Set.Icc (14/25 : ℝ) (7/10)) :=
    continuousOn_id.sub (h.cont hk)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (14/25 : ℝ) ≤ 7/10) hc
    (show (0:ℝ) ∈ Set.Icc (14/25 - F k (14/25)) (7/10 - F k (7/10))
     from ⟨by linarith, sub_nonneg.mpr (h.top hk)⟩)
  have eq : F k r = r := (sub_eq_zero.mp he).symm
  exact ⟨r, hr, eq.le, Or.inr eq⟩

theorem Estimates.bounded (h : Estimates F D) {m : ℕ} (hm : 1 ≤ m) :
    BddAbove (insert (14/25 : ℝ) (D m)) := by
  refine ⟨7/10, ?_⟩
  rintro x (rfl|hx)
  · norm_num
  · exact h.ceiling hm x hx

theorem Estimates.monotone (h : Estimates F D) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    optimum (D k) ≤ optimum (D n) := by
  apply csSup_le_csSup (h.bounded (hk.trans hkn)) (Set.insert_nonempty _ _)
  exact Set.insert_subset_insert (h.padding hk hkn)

theorem Estimates.boundRate (h : Estimates F D) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {r x : ℝ} (hr : Cross (F k) r) (hx : x ∈ D m) :
    x ≤ r + tail k/2 := by
  rcases le_total x r with hx' | hx'
  · linarith [tail_nonneg k]
  have hr0 : 0 < r := by linarith [hr.1.1]
  have hx0 := hr0.trans_le hx'
  have hxr : x ∈ rangeRates := ⟨hr.1.1.trans hx', h.ceiling hm x hx⟩
  let B := r * (r + tail k)
  have ht : Tendsto (fun n => B + x * tail n) atTop (𝓝 B) := by
    simpa using (tail_zero.const_mul x).const_add B
  have hh : x*x ≤ B := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop k] with n hn hnk
    have hn1 := hm.trans hn
    have a := h.restart hn1 x hxr (h.padding hm hn hx)
    have b := h.scale hn1 r hr.1 x hxr hx'
    have c := (h.truncate hk hnk r hr.1).trans (add_le_add_left hr.2.1 (tail k))
    unfold B
    linarith [mul_le_mul_of_nonneg_left a hx0.le, mul_le_mul_of_nonneg_left c hr0.le]
  linarith [crossingError (E := tail k) hr0 hh]

theorem Estimates.bracket (h : Estimates F D) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : Cross (F k) r) :
    r ≤ optimum (D k) ∧ optimum (D k) ≤ allDepths D ∧ allDepths D ≤ r + tail k/2 := by
  have hb : ∀ y ∈ {z | ∃ m : ℕ, 1 ≤ m ∧ z = optimum (D m)}, y ≤ r + tail k/2 := by
    rintro _ ⟨m,hm,rfl⟩
    apply csSup_le (Set.insert_nonempty _ _)
    rintro x (rfl|hx)
    · linarith [hr.1.1, tail_nonneg k]
    · exact h.boundRate hm hk hr hx
  have hmem : optimum (D k) ∈ {z | ∃ m : ℕ, 1 ≤ m ∧ z = optimum (D m)} := ⟨k,hk,rfl⟩
  refine ⟨le_csSup (h.bounded hk) ?_, le_csSup ⟨_, hb⟩ hmem, csSup_le ⟨_, hmem⟩ hb⟩
  rcases hr.2.2 with hf|he
  · exact Or.inl hf
  · exact Or.inr (h.lift hk r hr.1 he.ge)

theorem Estimates.depthError (h : Estimates F D) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ allDepths D - optimum (D k) ∧
    allDepths D - optimum (D k) ≤ (125/84)*(25/28 : ℝ)^k := by
  obtain ⟨r, hr⟩ := h.crossing hk
  obtain ⟨a,b,c⟩ := h.bracket hk hr
  unfold tail at c
  exact ⟨sub_nonneg.mpr b, by linarith⟩

theorem Estimates.converges (h : Estimates F D) :
    Tendsto (fun k => optimum (D k)) atTop (𝓝 (allDepths D)) := by
  have lower : Tendsto (fun k => allDepths D - tail k/2) atTop (𝓝 (allDepths D)) := by
    simpa using (tendsto_const_nhds (x := allDepths D)).sub (tail_zero.div_const 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk
    unfold tail
    linarith [(h.depthError hk).2]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact sub_nonneg.mp (h.depthError hk).1

theorem Estimates.eightDigits (h : Estimates F D) :
    allDepths D - optimum (D 167) < 1/10^8 := by
  exact lt_of_le_of_lt (h.depthError (by decide : 1 ≤ 167)).2 (by norm_num)

theorem Estimates.twelveDigits (h : Estimates F D) :
    allDepths D - optimum (D 248) < 1/10^12 := by
  exact lt_of_le_of_lt (h.depthError (by decide : 1 ≤ 248)).2 (by norm_num)

end
end Tower.Depth

-- Mesh.lean
-- SPDX-License-Identifier: MIT

/-! Error propagation for mesh rounding. D is the maximum displacement of
a cut in the sum metric. The input hypotheses are the one-step error bounds
from the moving integration limits in the manuscript. -/
namespace Tower
noncomputable section

def stepCost : ℝ := (25/28)*(625/168+25/28+10)
def lastCost : ℝ := (25/28)*(1+(625/168+25/28)/2)+(25/28)^2/4

theorem roundBudget (e : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (init : e 0 = 0) (k : ℕ)
    (step : ∀ i < k, e (i+1) ≤ 25/28*e i + stepCost*D) :
    e k ≤ 122*D := by
  induction k with
  | zero => rw [init]; linarith
  | succ k ih =>
    have a := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have b := step k (Nat.lt_succ_self k)
    unfold stepCost at b
    linarith

theorem meshError (e : ℕ → ℝ) {D S T : ℝ} (hD : 0 ≤ D)
    (init : e 0 = 0) (k : ℕ)
    (step : ∀ i < k, e (i+1) ≤ 25/28*e i + stepCost*D)
    (last : |S - T| ≤ 25/56 * e k + lastCost*D) :
    |S - T| ≤ 58*D := by
  unfold lastCost at last
  linarith [roundBudget e hD init k step]

/-- A sampled crossing bounds the all-depth rate using both error sources. -/
theorem gridBracket {r y E D : ℝ} (hr : 0 < r)
    (h : y*y ≤ r*(r + 58*D + E)) :
    y-r ≤ E/2 + 29*D := by
  have h' : y*y ≤ r*(r+(58*D+E)) := by rwa [← add_assoc]
  linarith [crossingError hr h']
end
end Tower

#print axioms Tower.line
#print axioms Tower.same
#print axioms Tower.crossing
#print axioms Tower.area
#print axioms Tower.cap
#print axioms Tower.apos
#print axioms Tower.lpos
#print axioms Tower.restrictRow
#print axioms Tower.lowBound
#print axioms Tower.highBound
#print axioms Tower.Cut.range
#print axioms Tower.Step.lowCaps
#print axioms Tower.Step.highCap
#print axioms Tower.Step.budget
#print axioms Tower.Step.contract
#print axioms Tower.Step.terminal
#print axioms Tower.Word.contract
#print axioms Tower.suffix
#print axioms Tower.crossingError
#print axioms Tower.witnessStep
#print axioms Tower.witnessAverage
#print axioms Tower.excess
#print axioms Tower.sharp
#print axioms Tower.unitBudget
#print axioms Tower.Step.supBound
#print axioms Tower.Word.supBound
#print axioms Tower.fixedHigh
#print axioms Tower.fixedWord
#print axioms Tower.productLower
#print axioms Tower.movingIntegral
#print axioms Tower.lowPos
#print axioms Tower.highPos
#print axioms Tower.stepExists
#print axioms Tower.trajectory
#print axioms Tower.Depth.tail_nonneg
#print axioms Tower.Depth.tail_zero
#print axioms Tower.Depth.Estimates.crossing
#print axioms Tower.Depth.Estimates.bounded
#print axioms Tower.Depth.Estimates.monotone
#print axioms Tower.Depth.Estimates.boundRate
#print axioms Tower.Depth.Estimates.bracket
#print axioms Tower.Depth.Estimates.depthError
#print axioms Tower.Depth.Estimates.converges
#print axioms Tower.Depth.Estimates.eightDigits
#print axioms Tower.Depth.Estimates.twelveDigits
#print axioms Tower.roundBudget
#print axioms Tower.meshError
#print axioms Tower.gridBracket
