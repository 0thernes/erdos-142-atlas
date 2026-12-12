import BlockSeven
import Pair

/-! # Every block, including the empty block -/

namespace Triple
open Finset
variable {k : ℕ}

theorem nonneg (hk : 3 ≤ k) (a h : ℕ) : 0 ≤ Energy.delta k a h := by
  have hl : 0 ≤ ∑ i ∈ range h, Moment.d k (a+i) :=
    sum_nonneg (fun i _ => Moment.d_nonneg hk (a+i))
  have hh : ∑ i ∈ range h, Moment.d k (a+i) ≤ 2 * Energy.delta k a h :=
    LogBudget.telescope hk a h
  linarith only [hl, hh]

theorem improved (hk : 3 ≤ k) (a h : ℕ) :
    Energy.delta k a h ≤ ∑ i ∈ range h, Energy.L k (a+i) ∧
    ∑ i ∈ range h, Energy.L k (a+i) ≤ 9/5 + 7 * Energy.delta k a h := by
  refine ⟨Energy.lower hk a h, ?_⟩
  cases h with
  | zero => norm_num [Energy.delta]
  | succ h =>
    linarith only [initial hk a h, small_side_pair hk a, (b_bounds hk (a+(h+1))).1]

/-- The coefficient prescribed by Dossier issue 2. -/
theorem issue_two (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, Energy.L k (a+i) ≤
      9/5 + 14 * Energy.delta k a h := by
  linarith only [(improved hk a h).2, nonneg hk a h]

#print axioms nonneg
#print axioms improved
#print axioms issue_two
end Triple
