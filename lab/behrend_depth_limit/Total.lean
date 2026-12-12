-- SPDX-License-Identifier: MIT
import Contraction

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
