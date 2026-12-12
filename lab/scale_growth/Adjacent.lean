import Init

/-!
A finite first-passage argument for two simultaneous adjacent gaps.

In the paper take G i n = floor(log(n/r_i(n))). Its downward drift
is at most 1 by the block inequality. Thresholds T i are integers.
The split assumption expresses the absence of any first crossing in
(left,right]. In the application this follows on the chosen subsequence
from separation of the normalized first-passage times. No asymptotic
input or analytic limiting argument is assumed to be checked by Lean.
-/
namespace AdjacentPassage

/-- Some initial true label is followed by a false one. Labels
need not be monotone. -/
theorem exitIndex (P : Nat → Prop) (a b : Nat)
    (hab : a < b) (ha : P a) (hb : ¬P b) :
    ∃ i, a ≤ i ∧ i < b ∧ P i ∧ ¬ P (i+1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : P b
    · exact ⟨b, by omega, by omega, h, hb⟩
    · have hne : a ≠ b := fun e => h (e ▸ ha)
      obtain ⟨i, hai, hib, hpi, hn⟩ := ih (by omega) h
      exact ⟨i, hai, by omega, hpi, hn⟩

/-- Passage through the threshold at i on the interval [lo,u]. -/
def reached (G : Nat → Nat → Nat) (T : Nat → Nat) (lo u i : Nat) : Prop :=
  ∃ n, lo ≤ n ∧ n ≤ u ∧ T i ≤ G i n

/-- If a threshold was reached by the left endpoint, and the next one
is still unreached at the right endpoint, the entire interval has a gap. -/
theorem passageGap (G : Nat → Nat → Nat) (T : Nat → Nat)
    (lo left right i d : Nat)
    (drift : ∀ s t, lo ≤ s → s ≤ t → t ≤ right → G i s ≤ G i t + 1)
    (spacing : T (i+1) + d ≤ T i)
    (early : reached G T lo left i)
    (late : ¬ reached G T lo right (i+1)) :
    ∀ t, left ≤ t → t ≤ right → G (i+1) t + d ≤ G i t := by
  obtain ⟨s, hs, hsl, ht⟩ := early
  intro t hlt htr
  have hmove := drift s t hs (by omega) htr
  have hlow : G (i+1) t < T (i+1) := by
    apply Nat.lt_of_not_ge
    intro h
    exact late ⟨t, by omega, htr, h⟩
  omega

/-- From two endpoint tests and first-passage separation, find one
fixed second label working at every point of the same interval. -/
theorem simultaneous (G : Nat → Nat → Nat) (T : Nat → Nat)
    (j K lo left right d : Nat) (hK : j + 1 < K)
    (hleft : lo ≤ left) (hright : left ≤ right)
    (drift : ∀ i, j < i → i < K →
      ∀ s t, lo ≤ s → s ≤ t → t ≤ right → G i s ≤ G i t + 1)
    (spacing : ∀ i, j < i → i < K → T (i+1) + d ≤ T i)
    (first : T (j+1) ≤ G (j+1) lo)
    (last : ¬ reached G T lo right K)
    (split : ∀ i, j < i → i ≤ K →
      reached G T lo right i → reached G T lo left i)
    (base : ∀ t, left ≤ t → t ≤ right → G (j+1) t + d ≤ G j t) :
    ∃ i, j < i ∧ i < K ∧
      ∀ t, left ≤ t → t ≤ right →
        G (j+1) t + d ≤ G j t ∧ G (i+1) t + d ≤ G i t := by
  have firstHit : reached G T lo left (j+1) := ⟨lo, Nat.le_refl lo, hleft, first⟩
  have lastMiss : ¬ reached G T lo left K := by
    rintro ⟨s, hs, hsl, hst⟩
    exact last ⟨s, hs, by omega, hst⟩
  obtain ⟨i, hi, hiK, yes, no⟩ :=
    exitIndex (reached G T lo left) (j+1) K hK firstHit lastMiss
  have hj : j < i := by omega
  have miss : ¬ reached G T lo right (i+1) := by
    intro h
    exact no (split (i+1) (by omega) (by omega) h)
  refine ⟨i, hj, hiK, ?_⟩
  intro t hlt htr
  exact ⟨base t hlt htr, passageGap G T lo left right i d
    (drift i hj hiK) (spacing i hj hiK) yes miss t hlt htr⟩

#print axioms exitIndex
#print axioms passageGap
#print axioms simultaneous

end AdjacentPassage
