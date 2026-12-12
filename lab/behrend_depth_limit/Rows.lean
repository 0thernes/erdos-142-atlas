-- SPDX-License-Identifier: MIT
import Area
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
