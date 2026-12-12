import EdgeTransfer
import Squared
import Inverse

set_option autoImplicit false
open Filter Topology
namespace EdgeTransfer

/-- An additive error bound on inverse density. Szemerédi's theorem is
the only density input, with the square-root comparison internal. -/
theorem inverse_cutoff (k : ℕ) (hk : 3 ≤ k)
    (density : Tendsto (fun n => (size k n : ℝ) / n) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (n : ℝ) / cutoff k n - (n : ℝ) / size k n) atTop ≤ 2*(k : ℝ) := by
  apply inverse_density_limsup (size k) (cutoff k) k _ (cutoff_upper k)
    (fun _ hn => (sandwich hk hn).2) (cutoff_ratio k hk density) (squared k hk)
  intro n
  obtain ⟨B, h, eq⟩ := size_attained k n hk
  rw [← eq]
  simpa only [Finset.card_range] using Finset.card_le_card h.1

end EdgeTransfer

#print axioms EdgeTransfer.inverse_cutoff
