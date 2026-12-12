import Doubling
import Envelope
import IntervalGrowth

/-!
# A common extremal function for the three interval papers

The Boolean model checks progressions only inside [0,n). The predicate
models instead restrict the support of a maximizing set to that interval.
Their conventions for one-term progressions differ. We only compare the
Boolean and predicate models for k ≥ 3, and allow n = 0 throughout.
-/

set_option autoImplicit false

namespace GrowthBridge

open Classical

/-- A Boolean vector and a predicate need agree only on the prefix being counted. -/
theorem prefix_count {A : Nat → Bool} {S : Nat → Prop} {n : Nat}
    (h : ∀ x < n, A x = true ↔ S x) :
    UniformDoubling.count A n = RationalGrowth.count S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [UniformDoubling.count, RationalGrowth.count,
        ih (fun x hx => h x (Nat.lt_succ_of_lt hx))]
    have hn := h n (Nat.lt_succ_self n)
    by_cases hs : S n
    · rw [ite_eq_left (hn.mpr hs), ite_eq_left hs]
    · rw [ite_eq_right (mt hn.mp hs), ite_eq_right hs]

/-- Truncate a Boolean maximizer, and in the other direction take the
characteristic function of a predicate maximizer. -/
theorem boolean_eq_predicate {k : Nat} (hk : 3 ≤ k) (n : Nat) :
    UniformDoubling.r k n = RationalGrowth.r k n := by
  apply Nat.le_antisymm
  · obtain ⟨A, hf, he⟩ := UniformDoubling.attains k n
    let S := fun i => i < n ∧ A i = true
    have free : RationalGrowth.Free k S := by
      intro _ a d hd hall
      exact hf (by omega) a d hd hall
    have eq : UniformDoubling.count A n = RationalGrowth.count S n :=
      prefix_count (fun _ hx => ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩)
    rw [← he, eq]
    exact RationalGrowth.upper free
  · obtain ⟨S, _, hf, he⟩ := RationalGrowth.maximizer k n
    let A := fun i => decide (S i)
    have free : UniformDoubling.FreeOn k n A := by
      intro _ a d hd hall
      exact hf (by omega) a d hd (fun i hi => of_decide_eq_true (hall i hi).2)
    have eq : UniformDoubling.count A n = RationalGrowth.count S n :=
      prefix_count (fun _ _ => ⟨of_decide_eq_true, decide_eq_true⟩)
    rw [← he, ← eq]
    exact UniformDoubling.upper free

/-- The two independently named predicate-count recursions coincide. -/
theorem predicate_count (S : Nat → Prop) (n : Nat) :
    RationalGrowth.count S n = IntervalGrowth.count S n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RationalGrowth.count, IntervalGrowth.count, ih]

theorem predicate_eq_interval (k n : Nat) :
    RationalGrowth.r k n = IntervalGrowth.r k n := by
  apply Nat.le_antisymm
  · obtain ⟨S, _, hf, he⟩ := RationalGrowth.maximizer k n
    rw [← he, predicate_count]
    exact IntervalGrowth.upper hf
  · obtain ⟨S, _, hf, he⟩ := IntervalGrowth.maximizer k n
    rw [← he, ← predicate_count]
    exact RationalGrowth.upper hf

theorem boolean_eq_interval {k : Nat} (hk : 3 ≤ k) (n : Nat) :
    UniformDoubling.r k n = IntervalGrowth.r k n :=
  (boolean_eq_predicate hk n).trans (predicate_eq_interval k n)

/-- All nine comparisons on the same extremal function.
Integer inequalities remain meaningful even at zero. -/
theorem comparisons {k : Nat} (hk : 3 ≤ k) (N X : Nat) :
    let r := UniformDoubling.r k
    (5*N ≤ 3*X → 133*r N ≤ 132*r X) ∧
    (525*N ≤ 271*X → 42*r N ≤ 41*r X) ∧
    (777*N ≤ 391*X → 15*r N ≤ 14*r X) ∧
    160*r N ≤ 137*r (2*N) ∧
    (4 ≤ k → 15*N ≤ 8*X → 6*r N ≤ 5*r X) ∧
    (5 ≤ k → 15*N ≤ 8*X → 4*r N ≤ 3*r X) ∧
    (5 ≤ k → 45*N ≤ 23*X → 10*r N ≤ 7*r X) ∧
    (7 ≤ k → 35*N ≤ 19*X → 3*r N ≤ 2*r X) ∧
    (7 ≤ k → 91*N ≤ 46*X → 18*r N ≤ 11*r X) := by
  refine ⟨?_, UniformDoubling.near hk, UniformDoubling.dilation hk, ?_,
    UniformDoubling.dilation4, UniformDoubling.dilation5, UniformDoubling.growth5,
    UniformDoubling.dilation7, UniformDoubling.growth7⟩
  · intro h
    rw [boolean_eq_predicate hk N, boolean_eq_predicate hk X]
    exact RationalGrowth.five_thirds hk h
  · rw [boolean_eq_interval hk N, boolean_eq_interval hk (2*N)]
    exact IntervalGrowth.doubling hk N

#print axioms boolean_eq_predicate
#print axioms predicate_eq_interval
#print axioms boolean_eq_interval
#print axioms comparisons

end GrowthBridge
