import Criterion

noncomputable section
open Filter Topology Finset

namespace Defect142

def means (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, f i) / (n : ℝ)

private theorem prefix_est {f : ℕ → ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) {L e : ℝ} :
    |means f n - L| < e ↔ |(∑ i ∈ range n, f i) - n * L| < n * e := by
  unfold means
  rw [← mul_lt_mul_iff_right₀ hn, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn,
    mul_sub, mul_div_cancel₀ _ hn.ne']

private theorem block_est (f : ℕ → ℝ) (m k : ℕ) (C e : ℝ)
    (h : ∀ i : ℕ, i < k → |f (m+i) - C| ≤ e) :
    |(∑ i ∈ range k, f (m+i)) - k * C| ≤ k * e := by
  have t := Finset.abs_sum_le_sum_abs (fun i => f (m+i) - C) (range k)
  have s : (∑ i ∈ range k, |f (m+i) - C|) ≤ ∑ _i ∈ range k, e :=
    Finset.sum_le_sum fun i hi => h i (mem_range.mp hi)
  simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using t.trans s

theorem means_of_tendsto (f : ℕ → ℝ) (L : ℝ) (h : Tendsto f atTop (𝓝 L)) :
    Tendsto (means f) atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp h (ε/2) (by positivity)
  let B := |(∑ i ∈ range m, f i) - m * L|
  obtain ⟨M,hM⟩ := exists_nat_gt (B / (ε/2))
  refine ⟨max m (M+1), fun n hn => ?_⟩
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq, prefix_est np]
  have head : B < n * (ε/2) := by
    apply (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    exact hM.trans_le (by exact_mod_cast (show M ≤ n by omega))
  let k := n - m
  have nk : n = m + k := by unfold k; omega
  have tail := block_est f m k L (ε/2) (fun i _ => by
    simpa only [Real.dist_eq] using (hm (m+i) (by omega)).le)
  have kn : (k : ℝ) * (ε/2) ≤ n * (ε/2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ n by omega)) (by positivity)
  have nk' : (n : ℝ) = m + (k : ℝ) := by exact_mod_cast nk
  have sums := sum_range_add f m k
  rw [← nk] at sums
  unfold B at head
  rw [abs_lt] at head
  rw [abs_le] at tail
  rw [sums, abs_lt]
  constructor <;> linarith only [tail,head,kn,congrArg (fun x : ℝ => x * L) nk']

theorem cesaro_iff (f : ℕ → ℝ) (L : ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |f n - f m| ≤ ε) :
    Tendsto (means f) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  refine ⟨fun h => ?_, means_of_tendsto f L⟩
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨δ,hd,osc⟩ := hs (ε/2) (by positivity)
  let α := ε * δ / (4 * (δ+2))
  have ap : 0 < α := by unfold α; positivity
  have eq : α * (4 * (δ+2)) = ε * δ := div_mul_cancel₀ _ (by positivity)
  have ap' : 0 ≤ ε / 4 - α := by
    apply nonneg_of_mul_nonneg_left _ hd
    linarith only [eq,ap]
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h α ap
  refine ⟨max N 2, fun m hm => ?_⟩
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let k : ℕ := ⌈δ * (m : ℝ)⌉₊
  have lo : δ * m ≤ (k : ℝ) := Nat.le_ceil _
  have kp : 0 < (k : ℝ) := (mul_pos hd mp).trans_le lo
  have bound : ((m : ℝ) + k) * α + m * α ≤ k * (ε/4) := by
    linarith only [mul_le_mul_of_nonneg_right lo ap',congrArg (fun x : ℝ => x * m) eq]
  have mid := block_est f m k (f m) (ε/2) (fun i hi => by
    apply osc m (m+i) (by omega) (by omega)
    have ci : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
    have ck : (k : ℝ) < δ * m + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_add]
    linarith only [ci,ck])
  have beginSum := hN m (by omega)
  have endSum := hN (m+k) (by omega)
  have mkp : 0 < ((m+k : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, prefix_est mp, abs_lt] at beginSum
  rw [Real.dist_eq, prefix_est mkp, sum_range_add, Nat.cast_add, abs_lt] at endSum
  rw [abs_le] at mid
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ kp.le
    linarith only [mid, beginSum, endSum, bound, mul_pos kp he]
  · apply lt_of_mul_lt_mul_left _ kp.le
    linarith only [mid, beginSum, endSum, bound, mul_pos kp he]

#print axioms means_of_tendsto
#print axioms cesaro_iff

end Defect142
