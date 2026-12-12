import Frontier
import Limit

set_option autoImplicit false
open Filter Topology
namespace EdgeTransfer

theorem grows (k : ℕ) (hk : 3 ≤ k) : Tendsto (size k) atTop atTop := by
  refine tendsto_atTop.2 (fun t => ?_)
  obtain ⟨Y, card, dis, sub, law⟩ :=
    context_bounded k t t hk (Nat.le_of_lt Nat.lt_two_pow_self)
  filter_upwards [eventually_ge_atTop (contextLength k t)] with n hn
  have inc : Y ⊆ Finset.range k ∪ Y := Finset.subset_union_right
  have free : Free k Y := by
    apply (law Y inc).mpr
    intro h
    have hx : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    exact Finset.disjoint_left.mp dis hx (h hx)
  rw [← card]
  exact size_le (B := Y) ⟨inc.trans (sub.trans (Finset.range_mono hn)), free⟩

theorem cutoff_upper (k n : ℕ) : cutoff k n ≤ size k n := by
  classical
  unfold cutoff
  apply Finset.sup_le
  intro t ht
  have := failure_bound (Finset.mem_filter.mp ht).2
  exact (Nat.le_add_right t _).trans this

/-- Szemerédi's density theorem is the only external mathematical input
to the limiting statement. The finite comparison is unconditional. -/
theorem cutoff_ratio (k : ℕ) (hk : 3 ≤ k)
    (density : Tendsto (fun n => (size k n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => (cutoff k n : ℝ) / size k n) atTop (𝓝 1) :=
  threshold_ratio (size k) (cutoff k) k (grows k hk) density (cutoff_upper k)
    (fun _ hn => (sandwich hk hn).2)

end EdgeTransfer

#print axioms EdgeTransfer.grows
#print axioms EdgeTransfer.cutoff_ratio
