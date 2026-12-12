import Binary
import Maximal

/-! A single exceptional set controls every shorter length and every positive step. -/
namespace Shell
noncomputable section
open Real Backward
variable {k : ℕ} (hk : 3 ≤ k)

def cost (j : ℕ) := 8*E hk (j+1)
theorem cost_nn (j : ℕ) : 0 ≤ cost hk j := mul_nonneg (by norm_num) (E_nonneg hk _)

theorem denpos {n : ℕ} (hn : 0 < n) : 0 < density hk n :=
  div_pos (R_pos hk hn) (Nat.cast_pos.mpr hn)

theorem shell_log {j t n : ℕ} (ht : InShell (j+1) t) (hn : InShell (j+1) n) :
    log (density hk t) - log (density hk n) ≤ cost hk j := by
  have hp := denpos hk (shell_pos ht)
  have hq := denpos hk (shell_pos hn)
  rw [← log_div hp.ne' hq.ne']
  exact (log_le_sub_one_of_pos (div_pos hp hq)).trans (le_trans (le_abs_self _) (shell_ratio hk ht hn))

theorem chain {t n j : ℕ} (ht : 0 < t) (htn : t ≤ n) (hn : InShell (j+1) n) :
    ∃ i ≤ j, t ≤ 2^(i+1) ∧
      |log (density hk t) - log (density hk n)| ≤ total (cost hk) i (j+1-i) := by
  induction j generalizing n with
  | zero =>
    have h : InShell (0+1) t := ⟨htn.trans hn.1, by norm_num; omega⟩
    refine ⟨0,le_rfl,h.1,?_⟩
    simpa [total] using (abs_sub_le_iff.mpr ⟨shell_log hk h hn, shell_log hk hn h⟩)
  | succ j ih =>
    by_cases h : 2^(j+1+1) ≤ 2*t
    · refine ⟨j+1,le_rfl,htn.trans hn.1,?_⟩
      have ht' : InShell (j+1+1) t := ⟨htn.trans hn.1,h⟩
      rw [show j+1+1-(j+1) = 1 by omega]
      simp only [total, Finset.sum_range_one, add_zero]
      exact abs_sub_le_iff.mpr ⟨shell_log hk ht' hn, shell_log hk hn ht'⟩
    rw [pow_succ _ (j+1)] at h
    have hp : InShell (j+1) (2^(j+1)) := ⟨le_rfl,by omega⟩
    have hq : InShell (j+1+1) (2^(j+1)) := by
      unfold InShell
      rw [pow_succ _ (j+1)]
      constructor <;> omega
    obtain ⟨i,hi,hu,he⟩ := ih (by omega : t ≤ 2^(j+1)) hp
    refine ⟨i,by omega,hu,?_⟩
    rw [show j+1+1-i = j+1-i+1 by omega, extend, Nat.add_sub_of_le (by omega : i ≤ j+1)]
    exact (abs_sub_le _ (log (density hk (2^(j+1)))) _).trans
      (add_le_add he (abs_sub_le_iff.mpr ⟨shell_log hk hq hn, shell_log hk hn hq⟩))

theorem log_window {i j t n : ℕ} (ht : 0 < t) (hu : t ≤ 2^(i+1)) (hn : InShell (j+1) n) :
    ((j:ℝ)+1-i) * log 2 ≤ 2*log 2 + log n - log t := by
  have hl := hn.2
  rw [pow_succ] at hl
  have hb : (2:ℕ)^j ≤ n := by omega
  have h₁ := log_le_log (by positivity : (0:ℝ) < 2^j) (show (2:ℝ)^j ≤ n by exact_mod_cast hb)
  have h₂ := log_le_log (Nat.cast_pos.mpr ht : (0:ℝ) < t)
    (show (t:ℝ) ≤ 2^(i+1) by exact_mod_cast hu)
  rw [Real.log_pow] at h₁ h₂
  rw [Nat.cast_succ] at h₂
  linarith

def Good (s : ℝ) (j : ℕ) := debt (cost hk) (s*log 2) (j+1) = 0

theorem power_log {s : ℝ} (hs : 0 ≤ s) {j n t : ℕ} (good : Good hk s j)
    (hn : InShell (j+1) n) (ht : 0 < t) (htn : t ≤ n) :
    |log (density hk t) - log (density hk n)| ≤ s*(2*log 2 + log n - log t) := by
  obtain ⟨i,hij,hu,he⟩ := chain hk ht htn hn
  have hd := dominates (cost hk) (s*log 2) i (j+1-i)
  unfold Good at good
  rw [Nat.add_sub_of_le (by omega : i ≤ j+1), good, Nat.cast_sub (by omega), Nat.cast_succ] at hd
  linarith [mul_le_mul_of_nonneg_left (log_window ht hu hn) hs]

theorem power_AP {s : ℝ} (hs : 0 ≤ s) {j n t : ℕ} (good : Good hk s j)
    (hn : InShell (j+1) n) (ht : 0 < t) (htn : t ≤ n)
    {f : ℕ → ℕ} (hf : Free k f) (a d : ℕ) (hd : 0 < d) :
    (count (fun i => f (a+i*d)) t:ℝ)*n ≤
      t*R hk n * exp (s*(2*log 2 + log n - log t)) := by
  have hp := denpos hk ht
  have hq := denpos hk (shell_pos hn)
  have hw := (le_abs_self _).trans (power_log hk hs good hn ht htn)
  rw [← log_div hp.ne' hq.ne'] at hw
  have hb := Real.exp_le_exp.mpr hw
  rw [Real.exp_log (div_pos hp hq)] at hb
  have hu : (count (fun i => f (a+i*d)) t:ℝ) ≤ R hk t :=
    Nat.cast_le.mpr (maximal hk t (freeAP hf a d hd))
  have hR := R_pos hk (shell_pos hn)
  have hn' := shell_pos hn
  unfold density at hb
  field_simp at hb
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) n)]

end
end Shell
#print axioms Shell.power_log
#print axioms Shell.power_AP
