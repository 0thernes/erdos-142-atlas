import Power
import ShellSum
import Product

/-! No conditions on smaller lengths or on the starting dyadic exponent. -/
namespace Shell
noncomputable section
open Backward Real
variable {k : ℕ} (hk : 3 ≤ k)

def allowance (H : ℕ) := 16 + 48*(log 2 + F hk (H-1))

theorem cost_bound (H : ℕ) (hH : 0 < H) (J : ℕ) :
    total (cost hk) J H ≤ allowance hk H := by
  unfold total cost allowance
  rw [← Finset.mul_sum]
  linarith [shifted_budget hk J H, E_upper hk J, E_nonneg hk (J+H), F_product hk J H hH]

theorem exceptional (J H : ℕ) (hH : 0 < H) {s : ℝ} (hs : 0 < s) :
    ((bad (cost hk) (s*log 2) J H).card:ℝ)*(s*log 2) ≤ 2 * allowance hk H :=
  weak (cost hk) (s*log 2) (cost_nn hk)
    (mul_nonneg hs.le (log_nonneg (by norm_num))) hH (cost_bound hk H hH) J

theorem all_lengths (J H : ℕ) (hH : 0 < H) {s : ℝ} (hs : 0 < s) :
    ∃ W : Finset ℕ, W ⊆ Finset.range H ∧
      (W.card:ℝ)*(s*log 2) ≤ 2 * allowance hk H ∧
      ∀ i < H, i ∉ W → ∀ n t, InShell (J+i+1) n → 0 < t → t ≤ n →
        |log (density hk t) - log (density hk n)| ≤ s*(2*log 2 + log n - log t) ∧
        ∀ f, Free k f → ∀ a d, 0 < d →
          (count (fun u => f (a+u*d)) t:ℝ)*n ≤
            t*R hk n * exp (s*(2*log 2 + log n - log t)) := by
  refine ⟨bad (cost hk) (s*log 2) J H, Finset.filter_subset _ _, exceptional hk J H hH hs, ?_⟩
  intro i hi hW n t hn ht htn
  have good : Good hk s (J+i) := by
    refine le_antisymm (le_of_not_gt ?_) (nonneg _ _ _)
    intro h
    exact hW (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩)
  exact ⟨power_log hk hs.le good hn ht htn,
    fun _ hf _ _ hd => power_AP hk hs.le good hn ht htn hf _ _ hd⟩

end
end Shell
#print axioms Shell.all_lengths
