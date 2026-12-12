import Binary

namespace Shell
noncomputable section
open Real
variable {k : ℕ} (hk : 3 ≤ k)

theorem shell_sum (J H : ℕ) (m n : ℕ → ℕ)
    (hm : ∀ i < H, InShell (J+i) (m i)) (hn : ∀ i < H, InShell (J+i) (n i)) :
    (∑ i ∈ Finset.range H, |density hk (n i) / density hk (m i) - 1|) ≤
      32 + 48*(F hk (J+H) - F hk J) := by
  calc
    _ ≤ ∑ i ∈ Finset.range H, 8 * E hk (J+i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact shell_ratio hk (hn i (Finset.mem_range.mp hi)) (hm i (Finset.mem_range.mp hi))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith [budget hk J H]

theorem endpoints (j : ℕ) :
    F hk (j+1) - F hk j ≤
      |density hk (2^j) / density hk (2^(j+1)) - 1| := by
  have ha := A_pos hk j
  have hb := A_pos hk (j+1)
  have hp : 0 < (2:ℝ) := by norm_num
  have ht := mul_pos hp ha
  have hv := Real.log_le_sub_one_of_pos (div_pos ht hb)
  rw [Real.log_div ht.ne' hb.ne', Real.log_mul hp.ne' ha.ne'] at hv
  apply le_trans _ (le_abs_self _)
  have he : density hk (2^j) / density hk (2^(j+1)) = 2*A hk j/A hk (j+1) := by
    unfold density
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    change (A hk j / 2^j) / (A hk (j+1) / 2^(j+1)) = _
    rw [pow_succ]
    field_simp
  rw [he]
  unfold F
  rw [Nat.cast_add, Nat.cast_one]
  linarith

theorem endpoint_sum (J H : ℕ) :
    F hk (J+H) - F hk J ≤
      ∑ i ∈ Finset.range H, |density hk (2^(J+i)) / density hk (2^(J+i+1)) - 1| := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    linarith [endpoints hk (J+H)]

theorem shifted_budget (J H : ℕ) :
    (∑ i ∈ Finset.range H, E hk (J+i+1)) ≤
      E hk J - E hk (J+H) + 6*(F hk (J+H) - F hk J) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    linarith [local_budget hk (J+H)]

def changes (j : ℕ) : Set ℝ :=
  {x | ∃ n m, InShell (j+1) n ∧ InShell (j+1) m ∧
    x = |density hk n / density hk m - 1|}

def oscillation (j : ℕ) := sSup (changes hk j)

theorem in_changes (j : ℕ) :
    |density hk (2^j) / density hk (2^(j+1)) - 1| ∈ changes hk j := by
  refine ⟨2^j,2^(j+1),?_,?_,rfl⟩ <;> unfold InShell <;> rw [pow_succ] <;> omega

theorem change_le (j : ℕ) : 8*E hk (j+1) ∈ upperBounds (changes hk j) := by
  rintro _ ⟨n,m,hn,hm,rfl⟩
  exact shell_ratio hk hn hm

theorem oscillation_bounds (j : ℕ) :
    F hk (j+1) - F hk j ≤ oscillation hk j ∧ oscillation hk j ≤ 8*E hk (j+1) := by
  have hc := in_changes hk j
  have hu := change_le hk j
  exact ⟨(endpoints hk j).trans (le_csSup ⟨_,hu⟩ hc), csSup_le ⟨_,hc⟩ hu⟩

theorem oscillation_sum (J H : ℕ) :
    F hk (J+H) - F hk J ≤ (∑ i ∈ Finset.range H, oscillation hk (J+i)) ∧
    (∑ i ∈ Finset.range H, oscillation hk (J+i)) ≤
      16 + 48*(F hk (J+H) - F hk J) := by
  constructor
  · apply (endpoint_sum hk J H).trans
    apply Finset.sum_le_sum
    intro i _
    exact le_csSup ⟨_,change_le hk (J+i)⟩ (in_changes hk (J+i))
  · calc
      _ ≤ ∑ i ∈ Finset.range H, 8*E hk (J+i+1) :=
        Finset.sum_le_sum (fun i _ => (oscillation_bounds hk (J+i)).2)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        linarith [shifted_budget hk J H, E_upper hk J, E_nonneg hk (J+H)]

#print axioms oscillation_sum

theorem count_range (f : ℕ → ℕ) (n : ℕ) :
    count f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count, ih, Finset.sum_range_succ]

theorem strips (f : ℕ → ℕ) (a d m : ℕ) (hd : 0 < d) :
    count f (a+m*d+1) =
      count f a + count (fun i => f (a+i*d)) (m+1) +
      ∑ t ∈ Finset.range (d-1), count (fun i => f (a+1+t+i*d)) m := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [count, show a+(m+1)*d = (a+m*d+1)+(d-1) by rw [Nat.add_mul]; omega,
      count_add, ih, count_range (fun i => f (a+m*d+1+i))]
    simp only [count, Finset.sum_add_distrib]
    have h : (∑ t ∈ Finset.range (d-1), f (a+m*d+1+t)) =
        ∑ t ∈ Finset.range (d-1), f (a+1+t+m*d) := by
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      omega
    rw [h]
    rw [show a+m*d+1+(d-1) = a+(m+1)*d by rw [Nat.add_mul]; omega]
    omega

theorem complement_bound {j N : ℕ} (hN : N ≤ 2^j)
    {f : ℕ → ℕ} (hf : Free k f) {a d m : ℕ} (hd : 0 < d) (hend : a+m*d < N) :
    (2:ℝ)^j * ((count f N:ℝ) - count (fun i => f (a+i*d)) (m+1)) ≤
      ((N:ℝ) - (m+1:ℕ))*A hk j + 2^j*((d:ℝ)+1)*B hk j := by
  let b := N - (a+m*d+1)
  have hn : a+m*d+1+b = N := by unfold b; omega
  have hm : m ≤ m*d := by simpa using Nat.mul_le_mul_left m hd
  have hr : count f N = count f a + count (fun i => f (a+i*d)) (m+1) +
        (∑ t ∈ Finset.range (d-1), count (fun i => f (a+1+t+i*d)) m) +
        count (fun i => f (a+m*d+1+i)) b := by
    conv => lhs; rw [← hn, count_add, strips f a d m hd]
  have hseg (x n : ℕ) (hn : n ≤ 2^j) :
      (2:ℝ)^j * count (fun i => f (x+i)) n ≤ n*A hk j + 2^j*B hk j := by
    simpa using segment_upper hk hf x 1 (by decide) j hn
  have h₁ : (2:ℝ)^j * count f a ≤ a*A hk j + 2^j*B hk j :=
    by simpa using hseg 0 a (by omega)
  have h₂ := hseg (a+m*d+1) b (by omega)
  have h₃ : (2:ℝ)^j * (∑ t ∈ Finset.range (d-1),
        (count (fun i => f (a+1+t+i*d)) m:ℝ)) ≤
        ((d:ℝ)-1) * (m*A hk j + 2^j*B hk j) := by
    rw [Finset.mul_sum]
    have hu := Finset.sum_le_sum (s:=Finset.range (d-1))
      (fun t _ => segment_upper hk hf (a+1+t) d hd j (show m ≤ 2^j by omega))
    simpa [Finset.sum_const, Nat.cast_sub hd, mul_add] using hu
  have hc : (a:ℝ)+(m:ℝ)*d+1+b = N := by exact_mod_cast hn
  rw [hr]
  push_cast
  linarith [congrArg (fun x : ℝ => x*A hk j) hc]

theorem rescale {j N : ℕ} (hN : InShell j N)
    {x y t : ℝ} (hx : 0 ≤ x) (hxN : x ≤ N) (ht : 0 ≤ t)
    (hu : (2:ℝ)^j*y ≤ x*A hk j + 2^j*t*B hk j) :
    y/R hk N - x/N ≤ 2*(t+1)*E hk j := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (shell_pos hN)
  have hR := R_pos hk (shell_pos hN)
  have hB := B_nonneg hk j
  have hE := E_nonneg hk j
  have h₁ : (N:ℝ)*y ≤ x*R hk N + N*(t+1)*B hk j := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^j by positivity)
    linarith [mul_le_mul_of_nonneg_left hu hN'.le,
      mul_le_mul_of_nonneg_left (binary_lower hk j hN.1) hx,
      mul_le_mul_of_nonneg_right hxN (show 0 ≤ 2^j*B hk j by positivity)]
  have h₂ : B hk j ≤ 2*E hk j*R hk N := by
    have heq : E hk j*A hk j = B hk j := div_mul_cancel₀ _ (A_pos hk j).ne'
    linarith [mul_le_mul_of_nonneg_left (shell_mass hk hN) hE]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (N:ℝ)*(t+1) by positivity)]

theorem ap_discrepancy {j N : ℕ} (hN : InShell j N)
    {f : ℕ → ℕ} (hf : Free k f) {a d m : ℕ} (hd : 0 < d) (hend : a+m*d < N)
    {z : ℝ} (hz : 0 ≤ z) (near : (1-z)*R hk N ≤ count f N) :
    |(count (fun i => f (a+i*d)) (m+1):ℝ)/R hk N - ((m+1:ℕ):ℝ)/N| ≤
      z + 2*((d:ℝ)+2)*E hk j := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (shell_pos hN)
  have hR := R_pos hk (shell_pos hN)
  have hm : m ≤ m*d := by simpa using Nat.mul_le_mul_left m hd
  have hlen : ((m+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr (by omega)
  have h₁ := rescale hk hN (Nat.cast_nonneg _) hlen (le_of_lt zero_lt_one)
    (by simpa using segment_upper hk hf a d hd j (show m+1 ≤ 2^j by have := hN.1; omega) :
      (2:ℝ)^j*(count (fun i => f (a+i*d)) (m+1):ℝ) ≤
        ((m+1:ℕ):ℝ)*A hk j + 2^j*1*B hk j)
  have h₂ := rescale hk hN (sub_nonneg.mpr hlen)
    (sub_le_self _ (Nat.cast_nonneg _)) (by positivity) (complement_bound hk hN.1 hf hd hend)
  have hx := (le_div_iff₀ hR).mpr near
  rw [sub_div, sub_div, div_self hN'.ne'] at h₂
  rw [abs_le]
  constructor
  · linarith
  · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (E_nonneg hk j)]

#print axioms ap_discrepancy
