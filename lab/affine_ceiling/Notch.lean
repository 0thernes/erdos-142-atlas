import Iteration
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# The active-apex terminal notch

The integral reads the low profile once. Values at the right endpoint
of its quarter interval play no role in either comparison.
-/

noncomputable section
namespace AffineCap.Iteration
open MeasureTheory

def Terminal (β t : ℝ) : Prop :=
  0 ≤ β ∧ β ≤ 1/4 ∧ 0 ≤ t ∧ β+t ≤ 1/2 ∧ 0 ≤ β-t/2 ∧ 1/4 ≤ β+t/2

def notchBottom (β t w : ℝ) : ℝ := max (β+4*t*w-1/4) 0

def notchTop (β t w : ℝ) : ℝ :=
  let a := β+t/2-1/4
  a + (1-8*w)/(1+8*w)*(β-a-4*t*w)

def notch (β t : ℝ) (x : Profile) : ℝ :=
  ∫ w in (0:ℝ)..(1/8), ∫ y in notchBottom β t w..notchTop β t w, x y

theorem notchTop_eq (β t w : ℝ) (hw : 0 ≤ w) :
    notchTop β t w = β+4*t*w-1/4 + width w := by
  have hd : (0:ℝ) < 1+8*w := by linarith
  unfold notchTop width
  dsimp
  field_simp
  ring

theorem notch_bounds (β t w : ℝ) (hc : Terminal β t) (hw : w ∈ Set.Icc (0:ℝ) (1/8)) :
    0 ≤ notchBottom β t w ∧ notchBottom β t w ≤ notchTop β t w ∧
      notchTop β t w ≤ 1/4 ∧ notchTop β t w - notchBottom β t w ≤ width w := by
  obtain ⟨_, hb, ht, he, hl, hr⟩ := hc
  have hd : (0:ℝ) < 1+8*w := by linarith only [hw.1]
  have hn : (0:ℝ) ≤ 1-8*w := by linarith only [hw.2]
  let a := β+t/2-1/4
  let q := (1-8*w)/(1+8*w)
  have hq : 0 ≤ q := div_nonneg hn hd.le
  have hq' : q ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hw.1])
  have ha : 0 ≤ a := by unfold a; linarith
  have ha' : a ≤ 1/4 := by unfold a; linarith
  have hk : 0 ≤ β-4*t*w := by linarith only [hl, mul_le_mul_of_nonneg_left hw.2 ht]
  have hk' : β-4*t*w ≤ 1/4 := by linarith only [hb, mul_nonneg ht hw.1]
  have hmix : notchTop β t w = (1-q)*a + q*(β-4*t*w) := by
    change a + q*(β-a-4*t*w) = _
    ring
  have hg : 0 ≤ notchTop β t w := by
    rw [hmix]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq') ha) (mul_nonneg hq hk)
  have hg' : notchTop β t w ≤ 1/4 := by
    rw [hmix]
    linarith only [mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hq'),
      mul_le_mul_of_nonneg_left hk' hq]
  have hwidth : 0 ≤ width w :=
    div_nonneg (by linarith only [hw.2]) hd.le
  have htop := notchTop_eq β t w hw.1
  unfold notchBottom
  refine ⟨le_max_right _ _, max_le ?_ hg, hg', ?_⟩
  · linarith only [htop, hwidth]
  · linarith only [htop, le_max_left (β+4*t*w-1/4) 0]

private theorem notch_restrict (x : Profile) (hx : IntervalIntegrable x volume 0 (1/4))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/4) :
    IntervalIntegrable x volume a b := by
  apply hx.mono_set
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)]
  exact Set.Icc_subset_Icc ha hb

private theorem width_continuous :
    ContinuousOn width (Set.Icc (0:ℝ) (1/8)) := by
  exact (continuous_const.sub (continuous_const.mul continuous_id')).continuousOn.div
    (continuous_const.add (continuous_const.mul continuous_id')).continuousOn
    (fun w hw => by dsimp; linarith only [hw.1])

theorem notch_continuous (β t : ℝ) (x : Profile) (hc : Terminal β t)
    (hx : IntervalIntegrable x volume 0 (1/4)) :
    ContinuousOn (fun w => ∫ y in notchBottom β t w..notchTop β t w, x y)
      (Set.Icc (0:ℝ) (1/8)) := by
  have hP := intervalIntegral.continuousOn_primitive_interval' hx Set.left_mem_uIcc
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)] at hP
  have hB : Continuous (notchBottom β t) := by unfold notchBottom; fun_prop
  have hT : ContinuousOn (notchTop β t) (Set.Icc (0:ℝ) (1/8)) := by
    have hu : Continuous (fun w : ℝ => β+4*t*w-1/4) := by fun_prop
    exact (hu.continuousOn.add width_continuous).congr
      (fun w hw => notchTop_eq β t w hw.1)
  have hBu : Set.MapsTo (notchBottom β t) (Set.Icc (0:ℝ) (1/8)) (Set.Icc (0:ℝ) (1/4)) := by
    intro w hw
    obtain ⟨h₀,h₁,h₂,_⟩ := notch_bounds β t w hc hw
    exact ⟨h₀, h₁.trans h₂⟩
  have hTu : Set.MapsTo (notchTop β t) (Set.Icc (0:ℝ) (1/8)) (Set.Icc (0:ℝ) (1/4)) := by
    intro w hw
    obtain ⟨h₀,h₁,h₂,_⟩ := notch_bounds β t w hc hw
    exact ⟨h₀.trans h₁, h₂⟩
  apply ((hP.comp hT hTu).sub (hP.comp hB.continuousOn hBu)).congr
  intro w hw
  exact (intervalIntegral.integral_interval_sub_left
    (notch_restrict x hx le_rfl (hTu hw).1 (hTu hw).2)
    (notch_restrict x hx le_rfl (hBu hw).1 (hBu hw).2)).symm

theorem notch_allowed (β t : ℝ) (x : Profile) (hc : Terminal β t)
    (hx : IntervalIntegrable x volume 0 (1/4))
    (hn : ∀ y : ℝ, 0 ≤ y → y < 1/4 → 0 ≤ x y) : Allowed x (notch β t x) := by
  apply allowed_of_width
  · apply intervalIntegral.integral_nonneg (by norm_num : (0:ℝ) ≤ 1/8)
    intro w hw
    obtain ⟨h₀,h₁,h₂,_⟩ := notch_bounds β t w hc hw
    have h : (∫ _ in notchBottom β t w..notchTop β t w, (0:ℝ)) ≤
        ∫ y in notchBottom β t w..notchTop β t w, x y := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo h₁ intervalIntegrable_const
        (notch_restrict x hx h₀ h₁ h₂)
      exact fun y hy => hn y (h₀.trans hy.1.le) (hy.2.trans_le h₂)
    simpa using h
  · intro L hL hbound
    have hz : (0:ℝ) ≤ 1/8 := by norm_num
    apply intervalIntegral.integral_mono_on hz
      ((notch_continuous β t x hc hx).intervalIntegrable_of_Icc hz)
      ((continuousOn_const.mul width_continuous).intervalIntegrable_of_Icc hz)
    intro w hw
    obtain ⟨h₀,h₁,h₂,h₃⟩ := notch_bounds β t w hc hw
    have h : (∫ y in notchBottom β t w..notchTop β t w, x y) ≤
        ∫ _ in notchBottom β t w..notchTop β t w, L := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo h₁
        (notch_restrict x hx h₀ h₁ h₂) intervalIntegrable_const
      exact fun y hy => hbound y (h₀.trans hy.1.le) (hy.2.trans_le h₂)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left h₃ hL)

#print axioms notchTop_eq
#print axioms notch_bounds
#print axioms notch_continuous
#print axioms notch_allowed
end AffineCap.Iteration
