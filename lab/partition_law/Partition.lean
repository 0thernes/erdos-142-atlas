import Energy
import Sharp

/-!
# Quadratic concentration for actual progression-free sets
Each shell can choose its own length, set, and family of progression cells.
The capacity constraint is only required at the sampled points.
-/

open Finset
noncomputable section
namespace APBudget

structure Sample (k j L : ℕ) where
  n : ℕ
  lo : 3^(j+L) ≤ n
  hi : n ≤ 3^(j+L+1)
  S : Finset ℕ
  sub : S ⊆ range n
  free : Free k S
  I : Finset ℕ
  a : ℕ → ℕ
  d : ℕ → ℕ
  m : ℕ → ℕ
  w : ℕ → ℝ
  step : ∀ i ∈ I, 0 < d i
  len : ∀ i ∈ I, 0 < m i
  weight : ∀ i ∈ I, 0 ≤ w i
  total : (∑ i ∈ I, w i) ≤ (3:ℝ)^L
  cap : ∀ t ∈ S, (∑ i ∈ I, if t ∈ block (a i) (d i) (m i) then w i else 0) ≤ 1

variable {k j L : ℕ}

def Sample.Y (s : Sample k j L) : ℝ :=
  energy s.I s.m s.w (fun i => hits s.S (s.a i) (s.d i) (s.m i))

def Sample.D (s : Sample k j L) : ℝ := charge (actual k) s.n s.Y

theorem Sample.bound (s : Sample k j L) (hk : 3 ≤ k) :
    s.D ≤ cost (actual k) j L := by
  apply charge_le (actual_profile hk) s.lo s.hi
  apply weighted (actual_profile hk) s.lo s.I s.m s.w
    (fun i => hits s.S (s.a i) (s.d i) (s.m i)) s.len s.weight _
    (mass_bound s.sub s.free s.I s.a s.d s.m s.w s.step s.cap) s.total
  intro i hi
  constructor
  · unfold hits
    positivity
  · unfold hits actual
    exact_mod_cast trace_card_le s.free (s.a i) (s.d i) (s.m i) (s.step i hi)

/-- Uniform over all choices, with no regularity hypothesis on the unknown maximum. -/
theorem partition_law (hk : 3 ≤ k) (J H L : ℕ)
    (s : ∀ i : ℕ, Sample k (J+i) L) :
    (∑ i ∈ range H, (s i).D) ≤ (2*(L:ℝ)+48) *
      Real.log (2 * (3:ℝ)^H / actual k (3^H)) :=
  (sum_le_sum fun i _ => (s i).bound hk).trans
    (budget (actual_profile hk) H _ (bound_two hk H) J L)

#print axioms Sample.bound
#print axioms partition_law
end APBudget
