import Dyadic

namespace Shell
noncomputable section
open Real
variable {k : ℕ} (hk : 3 ≤ k)

def R (n : ℕ) : ℝ := r hk n
def A (j : ℕ) := R hk (2^j)
def g (j : ℕ) := 2*A hk j - A hk (j+1)
def B (j : ℕ) := ∑ i ∈ Finset.range j, g hk i
def E (j : ℕ) := B hk j / A hk j
def F (j : ℕ) := (j:ℝ)*log 2 - log (A hk j)
def density (n : ℕ) := R hk n / n

theorem R_mono {m n : ℕ} (h : m ≤ n) : R hk m ≤ R hk n :=
  Nat.cast_le.mpr (mono hk h)

theorem R_pos {n : ℕ} (h : 0 < n) : 0 < R hk n :=
  Nat.cast_pos.mpr (r_pos hk h)

theorem R_subadd (m n : ℕ) : R hk (m+n) ≤ R hk m + R hk n := by
  unfold R
  exact_mod_cast subadd hk m n

theorem A_pos (j : ℕ) : 0 < A hk j := R_pos hk (by positivity)

theorem A_mono (j : ℕ) : A hk j ≤ A hk (j+1) := by
  apply R_mono
  rw [pow_succ]
  omega

theorem A_upper (j : ℕ) : A hk (j+1) ≤ 2*A hk j := by
  simpa only [A,pow_succ,mul_two,two_mul] using R_subadd hk (2^j) (2^j)

theorem A_lower (j : ℕ) : 2*A hk j ≤ A hk (j+2) := by
  unfold A R
  rw [pow_add, show (2:ℕ)^2=4 by decide, mul_comm ((2:ℕ)^j)]
  exact_mod_cast growth hk (2^j)

theorem g_nonneg (j : ℕ) : 0 ≤ g hk j := sub_nonneg.mpr (A_upper hk j)

theorem B_nonneg (j : ℕ) : 0 ≤ B hk j :=
  Finset.sum_nonneg (fun i _ => g_nonneg hk i)

theorem B_zero : B hk 0 = 0 := by simp [B]

theorem B_step (j : ℕ) : B hk (j+1) = B hk j + g hk j := Finset.sum_range_succ _ _

theorem B_upper (j : ℕ) : B hk j ≤ 2*A hk j := by
  have h0 := A_pos hk 0
  have h1 := A_mono hk 0
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => rw [B_zero]; positivity
    | 1 => rw [B_step, B_zero, g]; linarith
    | t+2 =>
      rw [B_step, B_step, g, g]
      linarith [ih t (by omega), A_lower hk t, A_upper hk t]

theorem E_nonneg (j : ℕ) : 0 ≤ E hk j :=
  div_nonneg (B_nonneg hk j) (A_pos hk j).le

theorem E_upper (j : ℕ) : E hk j ≤ 2 :=
  (div_le_iff₀ (A_pos hk j)).mpr (B_upper hk j)

theorem E_identity (j : ℕ) :
    2*E hk (j+1) = E hk j + (g hk j / A hk j)*(1 + E hk (j+1)) := by
  have ha := A_pos hk j
  have hb := A_pos hk (j+1)
  unfold E
  rw [B_step, g]
  field_simp
  ring

theorem log_step (j : ℕ) :
    g hk j / A hk j ≤ 2*(F hk (j+1) - F hk j) ∧
    F hk (j+1) - F hk j ≤ g hk j / A hk j := by
  have ha := A_pos hk j
  have hb := A_pos hk (j+1)
  have hp : 0 < (2:ℝ) := by norm_num
  have ht := mul_pos hp ha
  have hu := Real.log_le_sub_one_of_pos (div_pos hb ht)
  have hv := Real.log_le_sub_one_of_pos (div_pos ht hb)
  rw [Real.log_div hb.ne' ht.ne', Real.log_mul hp.ne' ha.ne'] at hu
  rw [Real.log_div ht.ne' hb.ne', Real.log_mul hp.ne' ha.ne'] at hv
  have he : g hk j / A hk j = 2 - 2*(A hk (j+1)/(2*A hk j)) := by
    unfold g
    field_simp
  have hf : g hk j / A hk (j+1) = 2*A hk j/A hk (j+1)-1 := by
    unfold g
    field_simp
  have hm := div_le_div_of_nonneg_left (g_nonneg hk j) ha (A_mono hk j)
  unfold F
  rw [Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

theorem local_budget (j : ℕ) :
    E hk j ≤ 2*(E hk j - E hk (j+1)) + 6*(F hk (j+1) - F hk j) := by
  have ht := mul_le_mul_of_nonneg_left (E_upper hk (j+1))
    (div_nonneg (g_nonneg hk j) (A_pos hk j).le)
  linarith [E_identity hk j, (log_step hk j).1]

theorem budget_exact (J H : ℕ) :
    (∑ i ∈ Finset.range H, E hk (J+i)) ≤
      2*(E hk J - E hk (J+H)) + 6*(F hk (J+H) - F hk J) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    linarith [local_budget hk (J+H)]

theorem budget (J H : ℕ) :
    (∑ i ∈ Finset.range H, E hk (J+i)) ≤ 4 + 6*(F hk (J+H) - F hk J) := by
  linarith [budget_exact hk J H, E_upper hk J, E_nonneg hk (J+H)]
