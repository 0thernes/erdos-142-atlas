import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace ConservativeTransfer

/-- A conservative, possibly negative, margin can still imply a strict bound
at a lower target. The actual cap construction remains a hypothesis. -/
theorem bootstrap_slack (cap z w : ℝ) (L : ℝ → ℝ) (G : ℝ)
    (hc : 1 < cap) (hz : 1 < z) (_hw : 0 < w) (hwz : w ≤ z)
    (outer : ∀ lam, 1 < lam → lam < cap → lam < z →
      36 * Real.log cap ≥ L lam + G + Real.log (lam / z))
    (loss : ∀ lam, 1 < lam → lam ≤ z →
      L lam ≥ L z + 14 * Real.log (lam / z))
    (margin : 21 * (w / z - 1) < L z + G - 36 * Real.log z) :
    w < cap := by
  by_contra! hbad
  let R := L z + G - 36 * Real.log z
  let d := min (Real.log cap / 2) ((R - 21 * (w / z - 1)) / 30)
  have hc0 : 0 < cap := by linarith
  have hz0 : 0 < z := by linarith
  have hl := Real.log_pos hc
  have hd : 0 < d := lt_min (by linarith) (by dsimp [R]; linarith)
  have hd1 : d ≤ Real.log cap / 2 := min_le_left _ _
  have hd2 : d ≤ (R - 21 * (w / z - 1)) / 30 := min_le_right _ _
  let lam := Real.exp (Real.log cap - d)
  have h1 : 1 < lam := Real.one_lt_exp_iff.mpr (by linarith)
  have h2 : lam < cap := by
    dsimp [lam]
    exact (Real.exp_lt_exp.mpr (show Real.log cap - d < Real.log cap by linarith)).trans_eq
      (Real.exp_log hc0)
  have h3 : lam < z := h2.trans_le (hbad.trans hwz)
  have ho := outer lam h1 h2 h3
  have hb := loss lam h1 h3.le
  have hlog : Real.log (lam / z) = Real.log cap - d - Real.log z := by
    rw [Real.log_div (by linarith : lam ≠ 0) (by linarith : z ≠ 0)]
    dsimp [lam]
    rw [Real.log_exp]
  rw [hlog] at ho hb
  have hreal := Real.log_le_sub_one_of_pos (div_pos hc0 hz0)
  rw [Real.log_div (ne_of_gt hc0) (ne_of_gt hz0)] at hreal
  have hdiv := div_le_div_of_nonneg_right hbad hz0.le
  dsimp [R] at hd2
  linarith

noncomputable def high : ℝ := 2230432363468 / 1000000000000
noncomputable def fallback : ℝ := 2230432330000 / 1000000000000
noncomputable def merged : ℝ := 22304323250 / 10000000000

theorem fallback_beats_merged : merged < fallback := by norm_num [merged, fallback]
theorem fallback_below_high : fallback < high := by norm_num [fallback, high]
theorem exact_slack : 21 * (fallback / high - 1) < -(3 / 10000000 : ℝ) := by
  norm_num [fallback, high]

/-- The 3e-7 allowance is not an assertion about the measured margin R. -/
theorem pinned_fallback (cap : ℝ) (L : ℝ → ℝ) (G : ℝ)
    (hc : 1 < cap)
    (outer : ∀ lam, 1 < lam → lam < cap → lam < high →
      36 * Real.log cap ≥ L lam + G + Real.log (lam / high))
    (loss : ∀ lam, 1 < lam → lam ≤ high →
      L lam ≥ L high + 14 * Real.log (lam / high))
    (margin : -(3 / 10000000 : ℝ) ≤ L high + G - 36 * Real.log high) :
    fallback < cap :=
  bootstrap_slack cap high fallback L G hc (by norm_num [high])
    (by norm_num [fallback]) fallback_below_high.le outer loss
    (exact_slack.trans_le margin)

end ConservativeTransfer
#print axioms ConservativeTransfer.bootstrap_slack
#print axioms ConservativeTransfer.fallback_beats_merged
#print axioms ConservativeTransfer.fallback_below_high
#print axioms ConservativeTransfer.exact_slack
#print axioms ConservativeTransfer.pinned_fallback
