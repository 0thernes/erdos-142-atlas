import Persistence
import Endpoint

set_option autoImplicit false
namespace Adjacent
open Filter

/-- This theorem records both external growth bounds as explicit premises. -/
theorem published_inputs (K : ℕ) (hK : 4 ≤ K) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤ (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ)))
    (hl : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-C * (Real.log n) ^ (1/13 : ℝ)) ≤ (r K n : ℝ))
    (P : ℕ → Prop) (hp : ∀ X, ∃ L ≥ X, P L) :
    ∃ k, 3 ≤ k ∧ k < K ∧
      (∀ X, ∃ L ≥ X, P L ∧ ∀ N ≥ 2*L,
        r k N + r K L / (2*2^(K-3)) ≤ r (k+1) N) ∧
      (∀ b, ∃ n, ∀ N ≥ n, r k N + b ≤ r (k+1) N) := by
  apply persistent K hK P hp
  intro B
  exact eventually_atTop.1 (endpoint r K c C hc hC hu hl B)

theorem sp35 (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤ (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ)))
    (hl : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-C * (Real.log n) ^ (1/13 : ℝ)) ≤ (r 4097 n : ℝ)) :
    ∃ k, 3 ≤ k ∧ k ≤ 4096 ∧ ∀ b, ∃ n, ∀ N ≥ n, r k N + b ≤ r (k+1) N := by
  obtain ⟨k,lo,hi,_,gap⟩ := published_inputs 4097 (by decide) c C hc hC hu hl
    (fun _ => True) (fun X => ⟨X, Nat.le_refl _, trivial⟩)
  exact ⟨k,lo,Nat.le_of_lt_succ hi,gap⟩

#print axioms published_inputs
#print axioms sp35

end Adjacent
