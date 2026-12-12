import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The locally finite train of unit-width ramps starting at 2,4,8,…
The cutoff used for evaluation is immaterial by 'train_eq'.
-/

noncomputable section

namespace P8

def ramp (i : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 (t - (2 : ℝ)^(i+1)))

def ramps : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i+1, t => ramps i t + ramp i t

private theorem step (i : ℕ) :
    (2:ℝ)^(i+1) + 1 ≤ (2:ℝ)^(i+2) := by
  have h : (1:ℝ) ≤ (2:ℝ)^(i+1) := one_le_pow₀ (by norm_num)
  rw [pow_succ (2:ℝ) (i+1)]
  linarith

private theorem ramp_off (i : ℕ) {t : ℝ} (h : t ≤ (2:ℝ)^(i+1)) :
    ramp i t = 0 := by
  unfold ramp
  rw [max_eq_left (sub_nonpos.mpr h), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]

private theorem ramp_full (i : ℕ) {t : ℝ} (h : (2:ℝ)^(i+1)+1 ≤ t) :
    ramp i t = 1 := by
  unfold ramp
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem ramp_on (i : ℕ) {t : ℝ} (h : (2:ℝ)^(i+1) ≤ t)
    (h' : t ≤ (2:ℝ)^(i+1)+1) :
    ramp i t = t - (2:ℝ)^(i+1) := by
  unfold ramp
  rw [max_eq_right (sub_nonneg.mpr h), min_eq_right (by linarith)]

private theorem ramps_full (i : ℕ) {t : ℝ} (h : (2:ℝ)^(i+1) ≤ t) :
    ramps i t = i := by
  induction i with
  | zero => simp [ramps]
  | succ i ih =>
    have hh := (step i).trans h
    rw [ramps, ih (by linarith), ramp_full _ hh, Nat.cast_succ]

private theorem ramps_upper (i : ℕ) (t : ℝ) : ramps i t ≤ i := by
  induction i with
  | zero => simp [ramps]
  | succ i ih =>
    rw [ramps, Nat.cast_succ]
    exact add_le_add ih (min_le_left _ _)

private theorem ramps_inc (i : ℕ) {s t : ℝ} (h : s ≤ t) :
    0 ≤ ramps i t - ramps i s ∧ ramps i t - ramps i s ≤ t-s := by
  induction i generalizing s t with
  | zero => simp [ramps, h]
  | succ i ih =>
    rw [ramps, ramps]
    rcases le_total t ((2:ℝ)^(i+1)) with ht|ht
    · rw [ramp_off _ ht, ramp_off _ (h.trans ht), add_zero, add_zero]
      exact ih h
    rw [ramps_full _ ht]
    rcases le_total s ((2:ℝ)^(i+1)) with hs|hs
    · have prev := ih hs
      rw [ramps_full _ (le_refl _)] at prev
      rw [ramp_off _ hs, add_zero]
      have lo : 0 ≤ ramp i t := le_min (by norm_num) (le_max_left _ _)
      have hi : ramp i t ≤ t-(2:ℝ)^(i+1) := by
        unfold ramp
        rw [max_eq_right (sub_nonneg.mpr ht)]
        exact min_le_right _ _
      constructor <;> linarith
    · rw [ramps_full _ hs]
      rcases le_total t ((2:ℝ)^(i+1)+1) with ht'|ht'
      · rw [ramp_on _ ht ht', ramp_on _ hs (h.trans ht')]
        constructor <;> linarith
      · rw [ramp_full _ ht']
        rcases le_total s ((2:ℝ)^(i+1)+1) with hs'|hs'
        · rw [ramp_on _ hs hs']
          constructor <;> linarith
        · rw [ramp_full _ hs']
          constructor <;> linarith

private theorem cut_stable (i j : ℕ) {t : ℝ} (ht : t ≤ (2:ℝ)^(i+1)) (h : i ≤ j) :
    ramps j t = ramps i t := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h' : t ≤ (2:ℝ)^(j+1) :=
      ht.trans (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hij))
    rw [ramps, ih, ramp_off _ h', add_zero]

private theorem cut_exists (t : ℝ) : ∃ i : ℕ, t ≤ (2:ℝ)^(i+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  refine ⟨n, hn.le.trans ?_⟩
  clear hn
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (add_le_add ih (le_refl (1:ℝ))).trans (step n)

def train (t : ℝ) : ℝ :=
  ramps (Classical.choose (cut_exists t)) t

theorem train_eq (i : ℕ) {t : ℝ} (h : t ≤ (2:ℝ)^(i+1)) :
    train t = ramps i t := by
  have h' := Classical.choose_spec (cut_exists t)
  unfold train
  rcases le_total i (Classical.choose (cut_exists t)) with hi|hi
  · exact cut_stable _ _ h hi
  · exact (cut_stable _ _ h' hi).symm

theorem train_zero : train 0 = 0 := by
  rw [train_eq 0 (by norm_num), ramps]

theorem train_bound (i : ℕ) {t : ℝ} (h : t ≤ (2:ℝ)^(i+1)) : train t ≤ i := by
  rw [train_eq _ h]
  exact ramps_upper _ _

theorem train_inc {s t : ℝ} (h : s ≤ t) :
    0 ≤ train t - train s ∧ train t - train s ≤ t-s := by
  obtain ⟨i,hi⟩ := cut_exists t
  rw [train_eq _ hi, train_eq _ (h.trans hi)]
  exact ramps_inc i h

theorem train_hit (i : ℕ) {s t : ℝ} (a : (2:ℝ)^(i+1) ≤ s)
    (b : s ≤ t) (c : t ≤ (2:ℝ)^(i+1)+1) :
    train t - train s = t-s := by
  have bound := c.trans (step i)
  rw [train_eq (i+1) bound, train_eq (i+1) (b.trans bound), ramps, ramps,
      ramps_full _ (a.trans b), ramps_full _ a,
      ramp_on _ (a.trans b) c, ramp_on _ a (b.trans c)]
  ring

theorem train_quiet (i : ℕ) {s t : ℝ} (a : (2:ℝ)^(i+1)+1 ≤ s)
    (b : s ≤ t) (c : t ≤ (2:ℝ)^(i+2)) :
    train t - train s = 0 := by
  have h : (2:ℝ)^(i+1) ≤ s := by linarith
  rw [train_eq (i+1) c, train_eq (i+1) (b.trans c), ramps, ramps,
      ramps_full _ (h.trans b), ramps_full _ h,
      ramp_full _ (a.trans b), ramp_full _ a, sub_self]

private theorem double_steps (i : ℕ) {t : ℝ} (h : t ≤ (2:ℝ)^(i+1)) :
    ramps (i+1) (2*t) ≤ ramps i t + 2 := by
  induction i with
  | zero =>
    have hh := ramps_upper 1 (2*t)
    change ramps 1 (2*t) ≤ (0:ℝ) + 2
    norm_num at hh ⊢
    linarith
  | succ i ih =>
    rcases le_total t ((2:ℝ)^(i+1)) with ht|ht
    · have hd : 2*t ≤ (2:ℝ)^(i+2) := by
        rw [pow_succ (2:ℝ) (i+1)]
        linarith
      change ramps (i+1) (2*t) + ramp (i+1) (2*t) ≤ ramps i t + ramp i t + 2
      rw [ramp_off _ hd, add_zero, ramp_off _ ht, add_zero]
      exact ih ht
    · have hh := ramps_upper (i+1+1) (2*t)
      have lo : 0 ≤ ramp i t := le_min (by norm_num) (le_max_left _ _)
      change ramps (i+1+1) (2*t) ≤ ramps i t + ramp i t + 2
      rw [ramps_full _ ht]
      simp only [Nat.cast_succ] at hh
      linarith

theorem train_double {t : ℝ} (_h : 0 ≤ t) : train (2*t) ≤ train t + 2 := by
  obtain ⟨i,hi⟩ := cut_exists t
  have hd : 2*t ≤ (2:ℝ)^(i+2) := by
    rw [pow_succ (2:ℝ) (i+1)]
    linarith
  rw [train_eq (i+1) hd, train_eq _ hi]
  exact double_steps i hi

end P8
