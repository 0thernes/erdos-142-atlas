import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One-sided curvature and logarithmic windows

For a sequence of losses D, a positive bend is a decrease D j - D (j+1).
All results here are implications for real sequences. The curvature
hypothesis is an input, including for sequences built from extremal counts.
-/

noncomputable section
namespace Scale142.Curvature

open Real Finset Filter

/-- Total loss over m consecutive steps starting at j. -/
def window (D : ℕ → ℝ) (j m : ℕ) : ℝ :=
  ∑ i ∈ range m, D (j+i)

private theorem forward (D : ℕ → ℝ) (j i : ℕ) {η : ℝ}
    (step : ∀ t < i, D (j+t) - D (j+t+1) ≤ η) :
    D j ≤ D (j+i) + (i:ℝ)*η := by
  induction i with
  | zero => simp
  | succ i ih =>
    have prev := ih (fun t ht => step t (by omega))
    have last := step i (by omega)
    rw [← Nat.add_assoc j i 1, Nat.cast_succ]
    linarith

/-- Exact triangular penalty for h-1 one-sided tests, including h=1. -/
theorem triangular (D : ℕ → ℝ) (j h : ℕ) {η : ℝ}
    (step : ∀ i, i+1 < h → D (j+i) - D (j+i+1) ≤ η) :
    (h:ℝ)*D j ≤ window D j h + (h:ℝ)*(h-1:ℝ)*η/2 := by
  unfold window
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (fun i hi => step i (by omega))
    have last := forward D j h (fun i hi => step i (by omega))
    rw [sum_range_succ, Nat.cast_succ]
    linarith

/-- A sublinear block budget bounds the initial loss. -/
theorem point (D : ℕ → ℝ) (j h : ℕ) {α C η : ℝ} (hh : 0 < h) (hη : 0 ≤ η)
    (budget : window D j h ≤ C * (h:ℝ)^α)
    (step : ∀ i, i+1 < h → D (j+i) - D (j+i+1) ≤ η) :
    D j ≤ C / (h:ℝ)^(1-α) + (h:ℝ)*η/2 := by
  have p : 0 < (h:ℝ) := by positivity
  have product : (h:ℝ)^α * (h:ℝ)^(1-α) = h := by
    rw [← Real.rpow_add p, show α + (1-α) = 1 by ring, Real.rpow_one]
  have cancel : C * (h:ℝ)^α = (h:ℝ) * (C / (h:ℝ)^(1-α)) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (by positivity : (h:ℝ)^(1-α) ≠ 0)).mpr
    rw [mul_assoc, product, mul_comm]
  apply (mul_le_mul_iff_right₀ p).mp
  calc
    _ ≤ C * (h:ℝ)^α + (h:ℝ)*h*η/2 := by
      linarith [triangular D j h step, mul_nonneg p.le hη]
    _ = _ := by rw [cancel]; ring

/-- Evaluate an arbitrary window of m terms using a common block length h. -/
theorem finite_window (D : ℕ → ℝ) (j m h : ℕ) {α C η : ℝ} (hh : 0 < h) (hη : 0 ≤ η)
    (budget : ∀ i < m, window D (j+i) h ≤ C * (h:ℝ)^α)
    (step : ∀ t, j ≤ t → t+1 < j+m+h → D t - D (t+1) ≤ η) :
    window D j m ≤ (m:ℝ) * (C / (h:ℝ)^(1-α) + (h:ℝ)*η/2) := by
  unfold window
  calc
    _ ≤ ∑ _i ∈ range m, (C / (h:ℝ)^(1-α) + (h:ℝ)*η/2) := by
      apply sum_le_sum
      intro i hi
      have him := mem_range.mp hi
      exact point D (j+i) h hh hη (budget i him)
        (fun t ht => step (j+i+t) (by omega) (by omega))
    _ = _ := by simp [mul_add]


/-- Choose a block on the scale X^(1/(1-α)), rounded up to an integer. -/
def length (α A X : ℝ) : ℕ := ⌈(A*X)^(1/(1-α))⌉₊

/-- Exponent in the local one-sided test. -/
def exponent (α : ℝ) : ℝ := 1 + 1/(1-α)

theorem chosen_length {α A X : ℝ} (ha : α < 1) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    0 < length α A X ∧
    A*X ≤ (length α A X : ℝ)^(1-α) ∧
    (length α A X : ℝ) ≤ 2 * A^(1/(1-α)) * X^(1/(1-α)) := by
  have aa : 0 < 1-α := by linarith
  have ap : 0 < A := by linarith
  have xp : 0 < X := by linarith
  have ax : 1 ≤ A*X := by nlinarith
  have lo := Nat.le_ceil ((A*X)^(1/(1-α)))
  have large : 1 ≤ (A*X)^(1/(1-α)) := Real.one_le_rpow ax (by positivity)
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ (A*X)^(1/(1-α)))
  unfold length
  refine ⟨?_, ?_, ?_⟩
  · have hn : 0 < (⌈(A*X)^(1/(1-α))⌉₊:ℝ) := by linarith
    exact_mod_cast hn
  · have hh := Real.rpow_le_rpow (by positivity) lo aa.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ A*X),
      div_mul_cancel₀ 1 aa.ne', Real.rpow_one] at hh
    exact hh
  · rw [mul_assoc, ← Real.mul_rpow ap.le xp.le]
    linarith

private theorem scalar {α C A X ξ B : ℝ} (ha : α < 1)
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hX : 1 ≤ X) (hξ : 0 ≤ ξ) (hB : 0 ≤ B)
    {m : ℕ} (hm : (m:ℝ) ≤ B*X) :
    (m:ℝ) * (C / (length α A X:ℝ)^(1-α) +
      (length α A X:ℝ) * (ξ / X^(exponent α)) / 2) ≤
      B * (C/A + A^(1/(1-α))*ξ) := by
  have ap : 0 < A := by linarith
  have xp : 0 < X := by linarith
  obtain ⟨_,lo,hi⟩ := chosen_length ha hA hX
  have de : X^(exponent α) = X * X^(1/(1-α)) := by
    unfold exponent
    rw [Real.rpow_add xp, Real.rpow_one]
  have ep : 0 ≤ ξ / X^(exponent α) := by positivity
  calc
    _ ≤ B*X * (C / (length α A X:ℝ)^(1-α) +
        (length α A X:ℝ) * (ξ / X^(exponent α)) / 2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ B*X * (C / (A*X) +
        (2*A^(1/(1-α))*X^(1/(1-α))) * (ξ / X^(exponent α)) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (div_le_div_of_nonneg_left hC (by positivity) lo)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi ep) (by norm_num))
    _ = _ := by
      rw [de]
      have pp : 0 < X^(1/(1-α)) := by positivity
      field_simp

/-- A uniform finite estimate. It uses only the stated finite collection of
block sums and one-sided tests, so a failed conclusion locates a failed test. -/
theorem window_bound (D : ℕ → ℝ) (j m : ℕ) {α C A X ξ B : ℝ} (ha : α < 1)
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hX : 1 ≤ X) (hξ : 0 ≤ ξ) (hB : 0 ≤ B)
    (hm : (m:ℝ) ≤ B*X)
    (budget : ∀ i < m, window D (j+i) (length α A X) ≤ C * (length α A X:ℝ)^α)
    (step : ∀ t, j ≤ t → t+1 < j+m+length α A X → D t - D (t+1) ≤ ξ / X^(exponent α)) :
    window D j m ≤ B * (C/A + A^(1/(1-α))*ξ) := by
  have xp : 0 < X := by linarith
  have hh := (chosen_length ha hA hX).1
  exact (finite_window D j m _ hh (by positivity) budget step).trans
    (scalar ha hC hA hX hξ hB hm)


/-- For any fixed tolerance the two terms in the finite bound can
be made small in sequence, first by choosing A, then by choosing ξ. -/
private theorem parameters {α C B ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ A ξ : ℝ, 1 ≤ A ∧ 0 < ξ ∧ B * (C/A + A^(1/(1-α))*ξ) < ε := by
  let A := 2*(B*C)/ε + 1
  have one : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  have ap : 0 < A := by linarith
  let y := B*A^(1/(1-α))
  have yn : 0 ≤ y := by unfold y; positivity
  let ξ := ε / (2*(y+1))
  have hp : 0 < ξ := by unfold ξ; positivity
  refine ⟨A, ξ, one, hp, ?_⟩
  have low : B * (C/A) < ε/2 := by
    rw [← mul_div_assoc, div_lt_iff₀ ap]
    unfold A
    linarith [mul_div_cancel₀ (2*(B*C)) hε.ne']
  have high : B * (A^(1/(1-α))*ξ) < ε/2 := by
    rw [← mul_assoc]
    change y * ξ < ε/2
    have el : (2*(y+1))*ξ = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  rw [mul_add]
  linarith

/-- Uniform budget for each starting index and each nonempty block. -/
def Budget (D : ℕ → ℝ) (α C : ℝ) : Prop :=
  ∀ j h : ℕ, 0 < h → window D j h ≤ C * (h:ℝ)^α

/-- Equivalent on the tail to (D j - D (j+1))₊ = o((log j)^(-exponent α)). -/
def SmallBends (D : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ N : ℕ, ∀ t, N ≤ t →
    D t - D (t+1) ≤ ξ / (Real.log (t:ℝ))^(exponent α)

/-- A large loss over at most B log j steps forces a positive local bend
before the end of the window plus one block. The constants are uniform in j. -/
theorem locate_bend (D : ℕ → ℝ) {α C B ε : ℝ} (ha : α < 1) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hε : 0 < ε) (budget : Budget D α C) :
    ∃ A ξ : ℝ, 1 ≤ A ∧ 0 < ξ ∧
    ∀ (j m : ℕ) (X : ℝ), 1 ≤ X → (m:ℝ) ≤ B*X → ε ≤ window D j m →
      ∃ t : ℕ, j ≤ t ∧ t+1 < j+m+length α A X ∧
        ξ / X^(exponent α) < D t - D (t+1) := by
  obtain ⟨A,ξ,hA,hξ,small⟩ := parameters (α := α) hC hB hε
  refine ⟨A,ξ,hA,hξ,?_⟩
  intro j m X hX hm bad
  by_contra absent
  have step : ∀ t, j ≤ t → t+1 < j+m+length α A X →
      D t - D (t+1) ≤ ξ / X^(exponent α) := by
    intro t ht hi
    exact le_of_not_gt (fun gt => absent ⟨t,ht,hi,gt⟩)
  have up := window_bound D j m ha hC hA hX hξ.le hB hm
    (fun i _ => budget (j+i) _ (chosen_length ha hA hX).1) step
  exact not_lt_of_ge bad (up.trans_lt small)

/-- The logarithmic window consequence, with an explicit uniform quantifier
over the lengths m. No asymptotic series or sampling convention is needed. -/
theorem log_windows (D : ℕ → ℝ) {α C : ℝ} (ha : α < 1) (hC : 0 ≤ C)
    (nonneg : ∀ j, 0 ≤ D j) (budget : Budget D α C) (small : SmallBends D α) :
    ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j, N ≤ j →
      ∀ m : ℕ, (m:ℝ) ≤ B * Real.log (j:ℝ) →
        0 ≤ window D j m ∧ window D j m < ε := by
  intro B hB ε hε
  obtain ⟨A,ξ,_,hξ,locate⟩ := locate_bend D ha hC hB hε budget
  obtain ⟨N,hN⟩ := small ξ hξ
  have grows : Tendsto (fun j : ℕ => Real.log (j:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (grows.eventually (eventually_ge_atTop 1))
  refine ⟨N+K+1, ?_⟩
  intro j hj m hm
  refine ⟨sum_nonneg (fun i _ => nonneg (j+i)), ?_⟩
  have x : 1 ≤ Real.log (j:ℝ) := hK j (by omega)
  have xp : 0 < Real.log (j:ℝ) := by linarith
  apply lt_of_not_ge
  intro bad
  obtain ⟨t,ht,_,large⟩ := locate j m _ x hm bad
  have jp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have order := Real.log_le_log jp (show (j:ℝ) ≤ (t:ℝ) by exact_mod_cast ht)
  have pp : 0 ≤ exponent α := by
    have pos : 0 < 1-α := by linarith
    unfold exponent
    positivity
  have cmp := Real.rpow_le_rpow xp.le order pp
  exact not_lt_of_ge ((hN t (by omega)).trans
    (div_le_div_of_nonneg_left hξ.le (by positivity) cmp)) large

#print axioms Scale142.Curvature.triangular
#print axioms Scale142.Curvature.point
#print axioms Scale142.Curvature.finite_window
#print axioms Scale142.Curvature.chosen_length
#print axioms Scale142.Curvature.window_bound
#print axioms Scale142.Curvature.locate_bend
#print axioms Scale142.Curvature.log_windows

end Scale142.Curvature
