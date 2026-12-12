/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! Arithmetic used in the SP-42 obstruction.
The residue selection and deficit weights are explicit hypotheses.
No probability library or analytic estimate is imported. -/
set_option autoImplicit false
namespace Host

/-- If all codes are in [0,P/2), then modular midpoints are integer midpoints. -/
theorem noWrap {x y z P : Nat} (hx : 2*x < P) (hy : 2*y < P) (hz : 2*z < P)
    (h : (x+z) % P = (y+y) % P) : x + z = y + y := by
  rwa [Nat.mod_eq_of_lt (show x+z < P by omega),
    Nat.mod_eq_of_lt (show y+y < P by omega)] at h

/-- Indexing a progression by positions 0,...,k-1 permits either orientation. -/
def Chain (k : Nat) (x : Nat → Nat) : Prop :=
  ∀ i, i+2 < k → x i + x (i+2) = x (i+1) + x (i+1)

def Free (k : Nat) (X : Nat → Prop) : Prop :=
  ∀ x : Nat → Nat, (∀ i, i < k → X (x i)) → Chain k x →
    ∀ i, i < k → x i = x 0

theorem projection {k m : Nat} (x : Nat → Nat) (hx : Chain k x)
    (hr : ∀ i, i < k → x i % (2*m) < m) :
    Chain k (fun i => x i % (2*m)) := by
  intro i hi
  have a := hr i (by omega)
  have b := hr (i+1) (by omega)
  have c := hr (i+2) hi
  exact noWrap (P := 2*m) (x := x i % (2*m)) (y := x (i+1) % (2*m)) (z := x (i+2) % (2*m)) (by omega) (by omega) (by omega)
    (by rw [← Nat.add_mod, ← Nat.add_mod, hx i hi])

/-- In a union of fibres over an AP-free residue set, every AP is internal. -/
theorem sameFiber {k m : Nat} {A : Nat → Prop}
    (ha : Free k A) (small : ∀ a, A a → a < m)
    (x : Nat → Nat) (hx : Chain k x)
    (hr : ∀ i, i < k → A (x i % (2*m))) :
    ∀ i, i < k → x i % (2*m) = x 0 % (2*m) :=
  ha _ hr (projection x hx (fun i h => small _ (hr i h)))

theorem fiberUnion {k m : Nat} {A X : Nat → Prop}
    (ha : Free k A) (small : ∀ a, A a → a < m)
    (support : ∀ t, X t → A (t % (2*m)))
    (internal : ∀ a, A a → Free k (fun t => X t ∧ t % (2*m) = a)) :
    Free k X := by
  intro x hx chain i hi
  have hr := fun j hj => support _ (hx j hj)
  have h := sameFiber ha small x chain hr
  exact internal _ (hr 0 (by omega)) x (fun j hj => ⟨hx j hj, h j hj⟩) chain i hi

/-- Strict record times of a weighted deficit. Use F(t) = floor(f(t))
and W(t) = floor(b*t^(1/9)), where f(t) - b*t^(1/9) tends to infinity. -/
theorem records (F W : Nat → Nat)
    (growth : ∀ M : Nat, ∃ t, W t + M < F t) (start : Nat) :
    ∃ t, start < t ∧ ∀ s, s < t → F s + W t < F t + W s := by
  have bound : ∀ n : Nat, ∃ M, ∀ s, s ≤ n → F s ≤ M := by
    intro n
    induction n with
    | zero =>
      refine ⟨F 0, ?_⟩
      intro s hs
      have : s = 0 := by omega
      subst s
      exact Nat.le_refl _
    | succ n ih =>
      obtain ⟨M,hM⟩ := ih
      refine ⟨M + F (n+1), ?_⟩
      intro s hs
      by_cases h : s ≤ n
      · have := hM s h
        omega
      · have : s = n+1 := by omega
        subst s
        omega
  obtain ⟨M,hM⟩ := bound start
  obtain ⟨u,hu⟩ := growth M
  have step : ∀ v, W v + M < F v →
      ∃ t, start < t ∧ ∀ s, s < t → F s + W t < F t + W s := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro hv
      by_cases h : ∃ s, s < v ∧ W s + M < F s
      · obtain ⟨s,hs,hg⟩ := h
        exact ih s hs hg
      refine ⟨v, ?_, ?_⟩
      · apply Classical.byContradiction
        intro hle
        have := hM v (by omega)
        omega
      · intro s hs
        have : ¬ W s + M < F s := fun hw => h ⟨s,hs,hw⟩
        omega
  exact step u hu

#print axioms noWrap
#print axioms projection
#print axioms sameFiber
#print axioms fiberUnion
#print axioms records
end Host
