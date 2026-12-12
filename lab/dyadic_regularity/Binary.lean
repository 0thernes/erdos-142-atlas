import Budget

namespace Shell
noncomputable section
open Real
variable {k : ℕ} (hk : 3 ≤ k)

theorem binary_upper (j : ℕ) {n : ℕ} (hn : n ≤ 2^j) :
    (2:ℝ)^j * R hk n ≤ n*A hk j + 2^j*B hk j := by
  induction j generalizing n with
  | zero =>
    have hn' : n = 0 ∨ n = 1 := by norm_num at hn; omega
    rcases hn' with rfl|rfl <;> simp [B_zero,A,R,r_zero]
  | succ j ih =>
    rw [pow_succ] at hn
    have hp : (0:ℝ) ≤ 2^j := by positivity
    have h' : (2:ℝ)^j * R hk n ≤ n*A hk j + 2^j*B hk j := by
      by_cases hn' : n ≤ 2^j
      · exact ih hn'
      let t := n - 2^j
      have ht : t ≤ 2^j := by unfold t; omega
      have he : n = 2^j+t := by unfold t; omega
      have hu := R_subadd hk (2^j) t
      rw [← he] at hu
      change R hk n ≤ A hk j + R hk t at hu
      have he' : (n:ℝ) = 2^j+t := by exact_mod_cast he
      rw [he']
      linarith [ih ht, mul_le_mul_of_nonneg_left hu hp]
    have hc : (n:ℝ) ≤ 2^j*2 := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_right hc (g_nonneg hk j)
    rw [pow_succ, B_step]
    unfold g at *
    linarith

theorem binary_lower (j : ℕ) {n : ℕ} (hn : n ≤ 2^j) :
    (n:ℝ)*A hk j ≤ 2^j*R hk n + 2^j*B hk j := by
  let t := 2^j - n
  have ht : t ≤ 2^j := Nat.sub_le _ _
  have he : n+t = 2^j := Nat.add_sub_of_le hn
  have he' : (n:ℝ) + t = 2^j := by exact_mod_cast he
  have hu := R_subadd hk n t
  rw [he] at hu
  change A hk j ≤ R hk n + R hk t at hu
  have hp : (0:ℝ) ≤ 2^j := by positivity
  linarith [binary_upper hk j ht, mul_le_mul_of_nonneg_left hu hp,
    congrArg (fun x : ℝ => x*A hk j) he']

theorem segment_upper {f : ℕ → ℕ} (hf : Free k f) (a d : ℕ) (hd : 0 < d)
    (j : ℕ) {n : ℕ} (hn : n ≤ 2^j) :
    (2:ℝ)^j * count (fun i => f (a+i*d)) n ≤ n*A hk j + 2^j*B hk j := by
  have hu : (count (fun i => f (a+i*d)) n : ℝ) ≤ R hk n :=
    Nat.cast_le.mpr (maximal hk n (freeAP hf a d hd))
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (binary_upper hk j hn)

def InShell (j n : ℕ) : Prop := n ≤ 2^j ∧ 2^j ≤ 2*n

theorem shell_pos {j n : ℕ} (h : InShell j n) : 0 < n := by
  have hp : (0:ℕ) < 2^j := by positivity
  unfold InShell at h
  omega

theorem shell_mass {j n : ℕ} (h : InShell j n) : A hk j ≤ 2*R hk n := by
  have hm := R_mono hk h.2
  rw [two_mul] at hm
  unfold A
  linarith [R_subadd hk n n]

theorem shell_estimate {j n m : ℕ} (hn : InShell j n) (hm : InShell j m) :
    (m:ℝ)*R hk n - n*R hk m ≤ 8*E hk j * (n*R hk m) := by
  have hp : (0:ℝ) < 2^j := by positivity
  have h₁ : (m:ℝ) ≤ 2^j := by exact_mod_cast hm.1
  have h₂ : (n:ℝ) ≤ 2^j := by exact_mod_cast hn.1
  have h₃ : (2:ℝ)^j ≤ 2*n := by exact_mod_cast hn.2
  have hc : (m:ℝ)*R hk n - n*R hk m ≤ (m+n)*B hk j := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left (binary_upper hk j hn.1) (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left (binary_lower hk j hm.1) (Nat.cast_nonneg (α:=ℝ) n)]
  have ha := A_pos hk j
  have hd := mul_le_mul h₃ (shell_mass hk hm) ha.le (by positivity)
  have he : ((m:ℝ)+n)*A hk j ≤ 8*(n*R hk m) := by
    linarith [mul_le_mul_of_nonneg_right h₁ ha.le, mul_le_mul_of_nonneg_right h₂ ha.le]
  apply hc.trans
  unfold E
  field_simp
  linarith [mul_le_mul_of_nonneg_right he (B_nonneg hk j)]

theorem shell_ratio {j n m : ℕ} (hn : InShell j n) (hm : InShell j m) :
    |density hk n / density hk m - 1| ≤ 8*E hk j := by
  have hp := shell_pos hn
  have hq := shell_pos hm
  have hR := R_pos hk hq
  have hu := shell_estimate hk hn hm
  have hl := shell_estimate hk hm hn
  have hb : (n:ℝ)*R hk m - m*R hk n ≤ 8*E hk j*(n*R hk m) := by
    have he := E_nonneg hk j
    by_cases h : (m:ℝ)*R hk n ≤ n*R hk m
    · exact hl.trans (mul_le_mul_of_nonneg_left h (by positivity))
    linarith [show 0 ≤ 8*E hk j*((n:ℝ)*R hk m) by positivity]
  rw [abs_le]
  unfold density
  constructor <;> field_simp <;> linarith
