-- SPDX-License-Identifier: MIT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Standalone verification of Theorem 2.1 of the preprint at
https://doi.org/10.5281/zenodo.25120437 in branch coordinates.
See signedSharp, productSandwich and jointRadius at the end. -/

-- Area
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

-- Rows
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

-- Contraction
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

-- Sharp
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

-- Upper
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

-- Total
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

-- Signed
/-! Signed data, arbitrary schedules, and the original (undoubled) kernels.
The unit ball is measured almost everywhere on the two physical intervals.
No continuity or sign condition is imposed at time zero. -/
namespace Tower
open MeasureTheory
noncomputable section

structure Data where
  lo : ℝ → ℝ
  hi : ℝ → ℝ

def LocalInt (f : ℝ → ℝ) := ∀ a b, IntervalIntegrable f volume a b

def Data.Regular (f : Data) : Prop := LocalInt f.lo ∧ LocalInt f.hi

def Data.UnitInput (f : Data) : Prop :=
  f.Regular ∧ (∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), |f.lo x| ≤ 1) ∧
    (∀ᵐ x ∂volume.restrict (Set.Icc (-1:ℝ) 1), |f.hi x| ≤ 1)

def Data.B (f : Data) (c : Cut) : Data where
  lo := fun x =>
    let r := c.d - c.t*x
    (∫ y in (max 0 (-4*r))..(min 1 (1-4*r)), f.lo y)/2
  hi := fun x =>
    let r := c.d - c.t*x
    ((∫ y in (min 1 (max 0 (1-4*r)))..1, f.lo y) +
     (∫ y in (max (-1) (-1-4*r))..1, f.hi y))/4

def runB (f : Data) (c : ℕ → Cut) : ℕ → Data
  | 0 => f
  | n+1 => (runB f c n).B (c n)

theorem LocalInt.moving {f a b : ℝ → ℝ} (hf : LocalInt f)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => ∫ y in a x..b x, f y := by
  have hp := intervalIntegral.continuous_primitive (μ := volume) hf 0
  have e : (fun x => ∫ y in a x..b x, f y) =
      fun x => (∫ y in (0:ℝ)..b x, f y) - ∫ y in (0:ℝ)..a x, f y := by
    funext x
    exact (intervalIntegral.integral_interval_sub_left (hf _ _) (hf _ _)).symm
  rw [e]
  exact (hp.comp hb).sub (hp.comp ha)

theorem Data.Regular.smooth {f : Data} (hf : f.Regular) (c : Cut) :
    Continuous (f.B c).lo ∧ Continuous (f.B c).hi := by
  have cr : Continuous fun x : ℝ => c.d - c.t*x :=
    continuous_const.sub (continuous_const.mul continuous_id')
  have cs : Continuous fun x : ℝ => 1-4*(c.d-c.t*x) :=
    continuous_const.sub (continuous_const.mul cr)
  constructor
  · exact (hf.1.moving (continuous_const.max (continuous_const.mul cr))
      (continuous_const.min cs)).div_const _
  · exact ((hf.1.moving (continuous_const.min (continuous_const.max cs)) continuous_const).add
      (hf.2.moving (continuous_const.max (continuous_const.sub (continuous_const.mul cr)))
        continuous_const)).div_const _

theorem runRegular {f : Data} (hf : f.Regular) (c : ℕ → Cut) (n : ℕ) :
    (runB f c n).Regular := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    obtain ⟨a,b⟩ := ih.smooth (c n)
    exact ⟨a.intervalIntegrable,b.intervalIntegrable⟩

theorem dominatedIntegral {f g : ℝ → ℝ} {u v a b s : ℝ} (hf : LocalInt f) (hg : Continuous g)
    (h : ∀ᵐ x ∂volume.restrict (Set.Icc u v), |f x| ≤ s*g x)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
    |∫ x in a..b, f x| ≤ s * ∫ x in a..b, g x := by
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  exact intervalIntegral.integral_mono_ae_restrict hab (hf a b).abs
    ((continuous_const.mul hg).intervalIntegrable _ _)
    (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ha hb) h)

def Major (f : Data) (p : Profile) (s : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), |f.lo x| ≤ s*p.lo x) ∧
  (∀ᵐ x ∂volume.restrict (Set.Icc (-1:ℝ) 1), |f.hi x| ≤ s*p.hi x)

def PointMajor (f : Data) (p : Profile) (s : ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0:ℝ) 1, |f.lo x| ≤ s*p.lo x) ∧
  (∀ x ∈ Set.Icc (-1:ℝ) 1, |f.hi x| ≤ s*p.hi x)

theorem PointMajor.ae {f : Data} {p : Profile} {s : ℝ} (h : PointMajor f p s) :
    Major f p s := by
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using h.1 x hx
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using h.2 x hx

theorem Major.step {f : Data} {p q : Profile} {s : ℝ} {c : Cut}
    (h : Major f p s) (hf : f.Regular) (hs : Step p q c) :
    PointMajor (f.B c) q (s*(1/2)) := by
  constructor
  · intro x hx
    let r := c.d - c.t*x
    have hr : -(1/4) ≤ r := c.range hx.2
    have ht : r ≤ 1/4 := by unfold r; nlinarith [c.d1,c.t0,hx.1]
    have ab : max 0 (-4*r) ≤ min 1 (1-4*r) :=
      max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
    have t := dominatedIntegral hf.1 p.cl h.1 (le_max_left _ _) ab (min_le_left _ _)
    rw [hs.lo x hx]
    change |(∫ y in (max 0 (-4*r))..(min 1 (1-4*r)), f.lo y)/2| ≤ s*(1/2)*low p r
    unfold low
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · intro x hx
    let r := c.d - c.t*x
    have hr : -(1/4) ≤ r := c.range hx.2
    let a := min 1 (max 0 (1-4*r))
    let b := max (-1) (-1-4*r)
    have tl := dominatedIntegral hf.1 p.cl h.1
      (le_min (by norm_num) (le_max_left _ _) : 0 ≤ a) (min_le_left _ _) le_rfl
    have th := dominatedIntegral hf.2 p.ch h.2
      (le_max_left _ _ : -1 ≤ b) (max_le (by norm_num) (by linarith)) le_rfl
    rw [hs.hi x hx]
    change |((∫ y in a..1, f.lo y) + (∫ y in b..1, f.hi y))/4| ≤
      s*(1/2)*(((∫ y in a..1, p.lo y) + (∫ y in b..1, p.hi y))/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith [abs_add_le (∫ y in a..1, f.lo y) (∫ y in b..1, f.hi y)]
end
end Tower

-- Necessary
namespace Tower
open MeasureTheory
noncomputable section

def Data.A (f : Data) := ∫ x in (0:ℝ)..1, |f.lo x|
def Data.G (f : Data) := (∫ x in (-1:ℝ)..1, |f.hi x|)/2

def SignedBudget (w : ℝ) : Prop := ∀ (f : Data) (L : ℝ) (c : Cut), f.Regular → 0 ≤ L →
    (∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), |f.lo x| ≤ L) →
    ∀ y ∈ Set.Icc (0:ℝ) 1, 2*((f.B c).G + w*(|(f.B c).lo y| + (f.B c).A)) ≤
      f.G + w*(L + f.A)

/-- The low indicator forces the same sharp weight on signed inputs. -/
theorem signedNecessary (w : ℝ) (h : SignedBudget w) : 5/4 ≤ w := by
  let f : Data := ⟨source.lo, source.hi⟩
  let g := f.B witnessCut
  have lo : ∀ x ∈ Set.Icc (0:ℝ) 1, |g.lo x| = (1/2)*imageLow.lo x := by
    intro x hx
    have e : g.lo x = (1/2)*imageLow.lo x := by
      rw [witnessStep.lo x hx]
      change low source (witnessCut.d - witnessCut.t*x)/2 = _
      ring
    rw [e, abs_of_nonneg (mul_nonneg (by norm_num) (imageLow.hl x hx).1)]
  have hi : ∀ x ∈ Set.Icc (-1:ℝ) 1, |g.hi x| = (1/2)*imageLow.hi x := by
    intro x hx
    have e : g.hi x = (1/2)*imageLow.hi x := by
      rw [witnessStep.hi x hx]
      simp only [g, Data.B, f, high]
      ring
    rw [e, abs_of_nonneg (mul_nonneg (by norm_num) (imageLow.hh x hx))]
  have ha : g.A = (1/2)*imageLow.A := by
    unfold Data.A Profile.A
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact fun x hx => lo x hx
  have hg : g.G = (1/2)*imageLow.G := by
    unfold Data.G Profile.G
    rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact fun x hx => hi x hx
  obtain ⟨y,hy,peak⟩ := imageLow.peak
  have t := h f 1 witnessCut ⟨source.cl.intervalIntegrable,source.ch.intervalIntegrable⟩
    (by norm_num) (Filter.Eventually.of_forall (fun _ => by norm_num [f,source])) y hy
  rw [lo y hy,peak,ha,hg] at t
  have q : imageLow.W w ≤ source.W w := by
    have fa : f.A = source.A := by simp [f,Data.A,Profile.A,source]
    have fg : f.G = source.G := by simp [f,Data.G,Profile.G,source]
    rw [fa,fg] at t
    unfold Profile.W
    rw [show source.L = 1 from rfl]
    linarith
  linarith [excess w]
end
end Tower

-- Budget
namespace Tower
open MeasureTheory
noncomputable section

theorem localCap {f : ℝ → ℝ} {a b u v L : ℝ} (hf : LocalInt f)
    (h : ∀ᵐ x ∂volume.restrict (Set.Icc u v), |f x| ≤ L)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
    |∫ x in a..b, f x| ≤ (b-a)*L := by
  have t := dominatedIntegral hf (continuous_const (y := (1:ℝ))) (s := L) (u := u) (v := v)
    (by simpa only [mul_one] using h) ha hab hb
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_comm] at t

theorem localMass {f : ℝ → ℝ} {a b u v : ℝ} (hf : LocalInt f)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
    |∫ x in a..b, f x| ≤ ∫ x in u..v, |f x| := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  apply intervalIntegral.integral_mono_interval ha hab hb _ (hf u v).abs
  exact Filter.Eventually.of_forall fun x => abs_nonneg (f x)

theorem signedLow {f : Data} {L : ℝ} (hf : f.Regular)
    (h : ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), |f.lo x| ≤ L)
    (c : Cut) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    2*|(f.B c).lo x| ≤ f.A ∧ 2*|(f.B c).lo x| ≤ L - (4*L)*|c.d-c.t*x| := by
  let r := c.d-c.t*x
  have hr : -(1/4) ≤ r := c.range hx.2
  have ht : r ≤ 1/4 := by unfold r; nlinarith [c.d1,c.t0,hx.1]
  have ab : max 0 (-4*r) ≤ min 1 (1-4*r) :=
    max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
  have e : 2*|(f.B c).lo x| = |∫ y in (max 0 (-4*r))..(min 1 (1-4*r)), f.lo y| := by
    change 2*|(∫ y in (max 0 (-4*r))..(min 1 (1-4*r)), f.lo y)/2| = _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  rw [e]
  refine ⟨localMass hf.1 (le_max_left _ _) ab (min_le_left _ _),
    (localCap hf.1 h (le_max_left _ _) ab (min_le_left _ _)).trans_eq ?_⟩
  change _ = L - 4*L*|r|
  rcases le_total 0 r with k|k
  · rw [max_eq_left (by linarith : -4*r ≤ 0), min_eq_right (by linarith : 1-4*r ≤ 1),
        abs_of_nonneg k]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ -4*r), min_eq_left (by linarith : 1 ≤ 1-4*r),
        abs_of_nonpos k]
    ring

theorem signedHigh {f : Data} {L : ℝ} (hf : f.Regular) (hL : 0 ≤ L)
    (h : ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), |f.lo x| ≤ L)
    (c : Cut) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    2*|(f.B c).hi x| ≤ f.G + 2*L*max (c.d-c.t*x) 0 := by
  let r := c.d-c.t*x
  have hr : -(1/4) ≤ r := c.range hx.2
  let a := min 1 (max 0 (1-4*r))
  let b := max (-1) (-1-4*r)
  have tl := localCap hf.1 h
    (le_min (by norm_num) (le_max_left _ _) : 0 ≤ a) (min_le_left _ _) le_rfl
  have th := localMass hf.2 (v := 1)
    (le_max_left _ _ : -1 ≤ b) (max_le (by norm_num) (by linarith)) le_rfl
  have t : 1-4*max r 0 ≤ a := le_min (by linarith [le_max_right r 0])
    ((show 1-4*max r 0 ≤ 1-4*r by linarith [le_max_left r 0]).trans (le_max_right _ _))
  change 2*|((∫ y in a..1, f.lo y) + (∫ y in b..1, f.hi y))/4| ≤ f.G + 2*L*max r 0
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  unfold Data.G
  linarith [abs_add_le (∫ y in a..1, f.lo y) (∫ y in b..1, f.hi y),
    mul_le_mul_of_nonneg_right t hL]

theorem signedAverages {f : Data} {L : ℝ} (hf : f.Regular) (hL : 0 ≤ L)
    (h : ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), |f.lo x| ≤ L) (c : Cut) :
    2*(f.B c).A ≤ L-4*L*loss c.d c.t ∧ 2*(f.B c).G ≤ f.G+L*gain c.d c.t := by
  obtain ⟨hl,hh⟩ := hf.smooth c
  have cr : Continuous fun x : ℝ => c.d-c.t*x :=
    continuous_const.sub (continuous_const.mul continuous_id')
  constructor
  · have cl : Continuous fun x => 4*L*|c.d-c.t*x| := continuous_const.mul cr.abs
    have t := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun x => 2*|(f.B c).lo x|) (g := fun x => L-4*L*|c.d-c.t*x|)
      (by norm_num : (0:ℝ) ≤ 1) ((continuous_const.mul hl.abs).intervalIntegrable _ _)
      ((continuous_const.sub cl).intervalIntegrable _ _) (fun _ hx => (signedLow hf h c hx).2)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun _ => L)
        (continuous_const.intervalIntegrable _ _) (cl.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul] at t
    exact t
  · have ch : Continuous fun x => 2*L*max (c.d-c.t*x) 0 :=
      continuous_const.mul (cr.max continuous_const)
    have t := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun x => 2*|(f.B c).hi x|) (g := fun x => f.G+2*L*max (c.d-c.t*x) 0)
      (by norm_num : (-1:ℝ) ≤ 1) ((continuous_const.mul hh.abs).intervalIntegrable _ _)
      ((continuous_const.add ch).intervalIntegrable _ _) (fun _ hx => signedHigh hf hL h c hx)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (f := fun _ => f.G)
        (continuous_const.intervalIntegrable _ _) (ch.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at t
    unfold gain
    change 2*((∫ x in (-1:ℝ)..1, |(f.B c).hi x|)/2) ≤ _
    linarith

/-- Sharp weight on locally integrable signed data. L can be any almost
everywhere bound on the low branch. The high branch only needs finite mass. -/
theorem signedSharp (w : ℝ) : SignedBudget w ↔ 5/4 ≤ w := by
  refine ⟨signedNecessary w, ?_⟩
  intro hw f L c hf hL h y hy
  have a := (signedLow hf h c hy).1
  obtain ⟨b,d⟩ := signedAverages hf hL h c
  have pos : 0 ≤ loss c.d c.t :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
  have u : 2*(|(f.B c).lo y| + (f.B c).A) ≤ L + f.A := by
    linarith [mul_nonneg hL pos]
  linarith [mul_le_mul_of_nonneg_left (area c.d0 c.t0) hL,
    mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hw)]
end
end Tower

-- Products
namespace Tower
open MeasureTheory
noncomputable section

def unitMajorant : Profile where
  lo := fun _ => 1
  hi := fun _ => 1
  L := 1
  cl := continuous_const
  ch := continuous_const
  hl := fun _ _ => ⟨zero_le_one, le_rfl⟩
  hh := fun _ _ => zero_le_one
  peak := ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩

theorem signedMajorant {f : Data} (hf : f.UnitInput) (c : ℕ → Cut)
    (n : ℕ) : ∃ p : Profile, Word n unitMajorant p ∧ Major (runB f c n) p ((1/2)^n) := by
  induction n with
  | zero =>
    refine ⟨unitMajorant, Word.nil _, ?_⟩
    simpa only [runB, pow_zero, Major, unitMajorant, one_mul] using hf.2
  | succ n ih =>
    obtain ⟨p,hp,hm⟩ := ih
    obtain ⟨q,hq⟩ := stepExists p (c n)
    refine ⟨q,Word.snoc hp hq,?_⟩
    rw [pow_succ,runB]
    exact (hm.step (runRegular hf.1 c n) hq).ae

theorem signedUpper {f : Data} (hf : f.UnitInput) (c : ℕ → Cut) (n : ℕ) :
    (∀ x ∈ Set.Icc (0:ℝ) 1, |(runB f c (n+1)).lo x| ≤ (7/2)*(1/2 : ℝ)^(n+1)) ∧
    (∀ x ∈ Set.Icc (-1:ℝ) 1, |(runB f c (n+1)).hi x| ≤ (7/2)*(1/2 : ℝ)^(n+1)) := by
  obtain ⟨p,hp,hm⟩ := signedMajorant hf c n
  obtain ⟨q,hq⟩ := stepExists p (c n)
  have h := hm.step (runRegular hf.1 c n) hq
  have t := hp.supBound hq le_rfl (fun _ _ => le_rfl)
  rw [runB,pow_succ,mul_comm (7/2:ℝ)]
  have hs : 0 ≤ (1/2 : ℝ)^n*(1/2) :=
    mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
  constructor
  · intro x hx
    exact (h.1 x hx).trans (mul_le_mul_of_nonneg_left ((q.hl x hx).2.trans t.1) hs)
  · intro x hx
    exact (h.2 x hx).trans (mul_le_mul_of_nonneg_left (t.2 x hx) hs)

/-- At every positive length the output is continuous on each closed branch.
The set contains all absolute outputs on the two physical intervals. -/
def outputs (n : ℕ) : Set ℝ :=
  {v | ∃ (f : Data) (c : ℕ → Cut), f.UnitInput ∧
    ((∃ x ∈ Set.Icc (0:ℝ) 1, v = |(runB f c n).lo x|) ∨
     (∃ x ∈ Set.Icc (-1:ℝ) 1, v = |(runB f c n).hi x|))}

/-- Length zero gives the identity's norm. For a positive length take the
supremum over schedules, the signed unit ball and the output points. -/
def productNorm : ℕ → ℝ
  | 0 => 1
  | n+1 => sSup (outputs (n+1))

theorem productsBounded (n : ℕ) :
    (7/2)*(1/2 : ℝ)^(n+1) ∈ upperBounds (outputs (n+1)) := by
  rintro _ ⟨f,c,hf,(⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)⟩
  · exact (signedUpper hf c n).1 x hx
  · exact (signedUpper hf c n).2 x hx
end
end Tower

-- High
namespace Tower
open MeasureTheory
noncomputable section

/-- Repeating a single cut preserves the high indicator up to a factor of
one half per step. Only values on the physical high interval are used. -/
theorem signedLower (n : ℕ) :
    ∃ f : Data, f.UnitInput ∧ |(runB f (fun _ => invariantCut) n).hi 0| = (1/2 : ℝ)^n := by
  let f : Data := ⟨fun _ => 0, fun _ => 1⟩
  let c : ℕ → Cut := fun _ => invariantCut
  have unit : f.UnitInput := by
    refine ⟨⟨continuous_const.intervalIntegrable, continuous_const.intervalIntegrable⟩,
      Filter.Eventually.of_forall ?_, Filter.Eventually.of_forall ?_⟩
    · intro x
      norm_num [f]
    · intro x
      norm_num [f]
  have step : ∀ k : ℕ, (∀ x, (runB f c k).lo x = 0) ∧
      ∀ x ∈ Set.Icc (-1:ℝ) 1, (runB f c k).hi x = (1/2:ℝ)^k := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => rfl, fun _ _ => (pow_zero _).symm⟩
    | succ k ih =>
      have hl : (runB f c k).lo = fun _ => 0 := funext ih.1
      constructor
      · intro x
        simp [runB, Data.B, hl]
      · intro x hx
        have h : -1 - 4*((c k).d - (c k).t*x) ≤ -1 := by
          change -1 - 4*((1:ℝ)/8-1/8*x) ≤ -1
          linarith [hx.2]
        have hi : (∫ y in (-1:ℝ)..1, (runB f c k).hi y) =
            ∫ _ in (-1:ℝ)..1, (1/2:ℝ)^k := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
          exact fun {y} hy => ih.2 y hy
        rw [runB]
        simp only [Data.B, hl, max_eq_left h, intervalIntegral.integral_zero]
        rw [hi, intervalIntegral.integral_const, smul_eq_mul, pow_succ]
        ring
  refine ⟨f,unit,?_⟩
  change |(runB f c n).hi 0| = _
  rw [(step n).2 0 (by constructor <;> norm_num),abs_of_nonneg (by positivity)]

end
end Tower

-- Rate
namespace Tower
open Filter Topology

/-- A bounded prefactor does not affect the exponential rate. -/
theorem rate_squeeze (a : ℕ → ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → (1/2 : ℝ)^n ≤ a n ∧ a n ≤ (7/2)*(1/2 : ℝ)^n) :
    Tendsto (fun n : ℕ => (a n) ^ (1/(n:ℝ) : ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
  have upper : Tendsto (fun n : ℕ => (7/2 : ℝ) ^ (1/(n:ℝ) : ℝ) * (1/2 : ℝ))
      atTop (𝓝 (1/2 : ℝ)) := by
    have f := (Real.continuous_const_rpow (a := (7/2 : ℝ)) (by norm_num)).tendsto 0
    simpa [Function.comp_def] using
      (f.comp tendsto_one_div_atTop_nhds_zero_nat).mul_const (1/2 : ℝ)
  have half : (0 : ℝ) ≤ 1/2 := by norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have lo := Real.rpow_le_rpow (pow_nonneg half n) (h n hn).1
      (by positivity : (0 : ℝ) ≤ 1/(n:ℝ))
    rw [one_div (n:ℝ), Real.pow_rpow_inv_natCast half (Nat.ne_of_gt hn)] at lo
    simpa only [one_div (n:ℝ)] using lo
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨lo, hi⟩ := h n hn
    refine (Real.rpow_le_rpow ((pow_nonneg half n).trans lo) hi
      (by positivity : (0 : ℝ) ≤ 1/(n:ℝ))).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7/2) (pow_nonneg half n),
        one_div (n:ℝ), Real.pow_rpow_inv_natCast half (Nat.ne_of_gt hn)]

end Tower

-- Radius
namespace Tower
open Filter Topology
noncomputable section

theorem productSandwich (n : ℕ) (hn : 1 ≤ n) :
    (1/2 : ℝ)^n ≤ productNorm n ∧ productNorm n ≤ (7/2)*(1/2 : ℝ)^n := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ n =>
    obtain ⟨f,hf,h⟩ := signedLower (n+1)
    have attained : (1/2 : ℝ)^(n+1) ∈ outputs (n+1) :=
      ⟨f,fun _ => invariantCut,hf,Or.inr ⟨0,by constructor <;> norm_num,h.symm⟩⟩
    exact ⟨le_csSup ⟨_,productsBounded n⟩ attained,
      csSup_le ⟨_,attained⟩ (fun _ hv => productsBounded n hv)⟩

/-- The supremum over all length-n products of the original homogeneous
kernels, on signed unit inputs, has exponential growth rate exactly 1/2. -/
theorem jointRadius :
    Tendsto (fun n : ℕ => (productNorm n) ^ (1/(n:ℝ) : ℝ)) atTop (𝓝 (1/2 : ℝ)) :=
  rate_squeeze productNorm productSandwich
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
#print axioms Tower.LocalInt.moving
#print axioms Tower.Data.Regular.smooth
#print axioms Tower.runRegular
#print axioms Tower.dominatedIntegral
#print axioms Tower.PointMajor.ae
#print axioms Tower.Major.step
#print axioms Tower.signedNecessary
#print axioms Tower.localCap
#print axioms Tower.localMass
#print axioms Tower.signedLow
#print axioms Tower.signedHigh
#print axioms Tower.signedAverages
#print axioms Tower.signedSharp
#print axioms Tower.signedMajorant
#print axioms Tower.signedUpper
#print axioms Tower.productsBounded
#print axioms Tower.signedLower
#print axioms Tower.rate_squeeze
#print axioms Tower.productSandwich
#print axioms Tower.jointRadius
