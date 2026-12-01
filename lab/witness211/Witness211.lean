import IntervalMaximum

/-! Ergezer's published 43-site witness, in the paper's one-based coordinates.
The interval maximum in this atlas uses [0,N), so the proof subtracts one
from every site. Source and independent replay are recorded in README.md. -/
namespace ErgezerWitness211

open Erdos142Patched

def sites : List Nat :=
  [3,4,9,11,12,16,22,24,25,27,31,48,52,54,55,57,63,67,68,70,75,76,
   91,142,145,150,152,156,161,164,165,168,181,182,187,189,190,195,202,204,205,207,211]

def zeroBased : List Nat := sites.map (· - 1)

theorem cardinality : zeroBased.length = 43 := by decide +kernel

private theorem noThird : ∀ x ∈ zeroBased, ∀ y ∈ zeroBased,
    x < y → 2*y-x ∉ zeroBased := by decide +kernel

theorem admissible : IntervalAdmissible 3 211 zeroBased := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro a d hd hits
  have h0 : a ∈ zeroBased := by simpa using hits 0 (by decide)
  have h1 : a+d ∈ zeroBased := by simpa using hits 1 (by decide)
  have h2 : a+2*d ∈ zeroBased := hits 2 (by decide)
  apply noThird a h0 (a+d) h1 (by omega)
  simpa only [show 2*(a+d)-a = a+2*d by omega] using h2

theorem lower211 : 43 ≤ r 3 211 := cardinality ▸ interval_length_le_r _ _ _ admissible

#print axioms cardinality
#print axioms admissible
#print axioms lower211
end ErgezerWitness211
