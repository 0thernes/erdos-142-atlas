-- SPDX-License-Identifier: Apache-2.0
import UniversalBattleCertificate

/-!
# UniversalBattle.Extrema — the unit-increment theorem for hereditary families

Every extremal function in every area of mathematics — the largest AP-free
set, the largest cap, the largest Ramsey-free configuration — is the maximum
cardinality of a member of some *hereditary* family inside a growing ambient
range.  This module formalizes the one fact such functions all share:

> **Unit-increment theorem.**  If `P` is hereditary and `S` is a `P`-set of
> distinct naturals all at most `N + 1`, then the truncation of `S` to
> `[0, N]` is still a `P`-set and has lost at most one element.

Consequently the extremal function of any hereditary family advances by at most
one when the ambient range advances by one: the exact-value ladders used
throughout combinatorics (including Erdős #142) cannot jump by two.

The Erdős #142 instance is `APFree k` (no `k`-term arithmetic progression
contained in the set), whose heredity is proved here, together with a
machine-checked three-AP-free witness, a machine-checked maximality certificate
for that witness, and a machine-checked formal statement of its 3-AP-freeness.

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`,
strictly standard Lean 4.35.0 axioms (kernel core only).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace UniversalBattle

/-- A hereditary predicate on finite sets of naturals (represented as lists):
    every subset of a `P`-set is a `P`-set. -/
def Hereditary (P : List Nat → Prop) : Prop :=
  ∀ ⦃S T⦄, P S → (∀ x ∈ T, x ∈ S) → P T

/-- **Truncation** of a finite set to the ambient range `[0, N]`. -/
def truncate (N : Nat) : List Nat → List Nat
  | [] => []
  | x :: t => if x ≤ N then x :: truncate N t else truncate N t

/-- Every element of a truncation is an element of the original set. -/
theorem mem_truncate {N : Nat} {S : List Nat} {x : Nat} (h : x ∈ truncate N S) : x ∈ S := by
  induction S with
  | nil =>
      simp [truncate] at h
  | cons a t ih =>
      by_cases ha : a ≤ N
      · have h' : x ∈ a :: truncate N t := by simpa [truncate, ha] using h
        simp only [List.mem_cons] at h'
        rcases h' with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih h')
      · have h' : x ∈ truncate N t := by simpa [truncate, ha] using h
        exact List.mem_cons_of_mem a (ih h')

/-- The number of elements of a finite set that lie above the ambient range. -/
def countAbove (N : Nat) : List Nat → Nat
  | [] => 0
  | x :: t => (if x ≤ N then 0 else 1) + countAbove N t

/-- Truncation and counting split the length of a finite set exactly. -/
theorem length_truncate_add_countAbove {N : Nat} :
    ∀ S : List Nat, (truncate N S).length + countAbove N S = S.length := by
  intro S
  induction S with
  | nil => rfl
  | cons a t ih =>
      have hlen : (a :: t).length = t.length + 1 := by simp
      by_cases ha : a ≤ N
      · have h1 : (truncate N (a :: t)).length = (truncate N t).length + 1 := by
          simp [truncate, ha]
        have h2 : countAbove N (a :: t) = countAbove N t := by
          simp [countAbove, ha]
        rw [h1, h2, hlen]
        omega
      · have h1 : (truncate N (a :: t)).length = (truncate N t).length := by
          simp [truncate, ha]
        have h2 : countAbove N (a :: t) = countAbove N t + 1 := by
          simp [countAbove, ha]
          omega
        rw [h1, h2, hlen]
        omega

/-- If every element of a finite set is at most `N`, nothing lies above `N`. -/
theorem countAbove_eq_zero {N : Nat} {S : List Nat} (h : ∀ x ∈ S, x ≤ N) :
    countAbove N S = 0 := by
  induction S with
  | nil => rfl
  | cons a t ih =>
      have ha : a ≤ N := h a (by simp)
      have ht : ∀ x ∈ t, x ≤ N := by
        intro x hx
        exact h x (by simp [hx])
      have h1 : countAbove N (a :: t) = countAbove N t := by
        simp [countAbove, ha]
      rw [h1]
      exact ih ht

/-- **At most one element can leave the ambient range.**  In a set of distinct
    naturals whose elements are all at most `N + 1`, at most one element
    exceeds `N`. -/
theorem countAbove_le_one {N : Nat} {S : List Nat} (hnd : List.Nodup S)
    (hmax : ∀ x ∈ S, x ≤ N + 1) : countAbove N S ≤ 1 := by
  induction S with
  | nil => simp only [countAbove]; omega
  | cons a t ih =>
      have hndt : List.Nodup t := by
        have h' := hnd
        cases h' with
        | cons h1 h2 => exact h2
      have hmaxt : ∀ x ∈ t, x ≤ N + 1 := by
        intro x hx
        exact hmax x (by simp [hx])
      have hma : a ≤ N + 1 := hmax a (by simp)
      by_cases ha : a ≤ N
      · have h1 : countAbove N (a :: t) = countAbove N t := by
          simp [countAbove, ha]
        rw [h1]
        exact ih hndt hmaxt
      · have hna : a = N + 1 := by omega
        have hnotmem : ∀ x ∈ t, x ≠ N + 1 := by
          intro x hx
          have h' := hnd
          cases h' with
          | cons h1 h2 =>
              exact fun hcon => h1 x hx (by rw [hna]; exact hcon.symm)
        have hallt : ∀ x ∈ t, x ≤ N := by
          intro x hx
          have hx' := hmaxt x hx
          have hxne : x ≠ N + 1 := hnotmem x hx
          omega
        have h0 : countAbove N t = 0 := countAbove_eq_zero hallt
        have h1 : countAbove N (a :: t) = countAbove N t + 1 := by
          simp [countAbove, ha]
          omega
        rw [h1]
        omega

/-- **The unit-increment theorem.**  A hereditary property loses at most one
    element when the ambient range is reduced from `[0, N + 1]` to
    `[0, N]`. -/
theorem unit_increment {P : List Nat → Prop} (hP : Hereditary P) {S : List Nat} (hS : P S)
    (hnd : List.Nodup S) {N : Nat} (hmax : ∀ x ∈ S, x ≤ N + 1) :
    P (truncate N S) ∧ (truncate N S).length + 1 ≥ S.length := by
  constructor
  · refine hP hS ?_
    intro x hx
    exact mem_truncate hx
  · have h1 : (truncate N S).length + countAbove N S = S.length := length_truncate_add_countAbove S
    have h2 : countAbove N S ≤ 1 := countAbove_le_one hnd hmax
    omega

/-! ### The Erdős #142 instance -/

/-- A finite set of naturals is `k`-AP-free when it contains no `k`-term
    arithmetic progression with positive common difference (the progression
    itself, all of it, lies in the set). -/
def APFree (k : Nat) (S : List Nat) : Prop :=
  ∀ (a d : Nat), 0 < d → ¬ (∀ i ∈ List.range k, a + i * d ∈ S)

/-- AP-freeness is hereditary: every subset of a `k`-AP-free set is
    `k`-AP-free. -/
theorem apfree_hereditary {k : Nat} : Hereditary (APFree k) := by
  intro S T hS hsub a d hd hall
  exact hS a d hd (fun i hi => hsub _ (hall i hi))

/-- **The Erdős #142 instance of the unit-increment theorem.**  A `k`-AP-free
    set of distinct naturals inside `[0, N + 1]` truncates to a `k`-AP-free
    set inside `[0, N]` that has lost at most one element. -/
theorem apfree_unit_increment {k : Nat} {S : List Nat} (hS : APFree k S) (hnd : List.Nodup S)
    {N : Nat} (hmax : ∀ x ∈ S, x ≤ N + 1) :
    APFree k (truncate N S) ∧ (truncate N S).length + 1 ≥ S.length :=
  unit_increment apfree_hereditary hS hnd hmax

/-! ### A machine-checked 3-AP-free witness and its maximality certificate -/

/-- Does the list `S` contain a three-term arithmetic progression? -/
def has3AP (S : List Nat) : Bool :=
  anyBool (fun a => anyBool (fun b =>
      decide (a < b) && anyBool (fun c => c == b + (b - a)) S) S) S

/-- A three-term-AP-free set of naturals inside `[0, 11]`. -/
def witness3 : List Nat := [0, 1, 3, 4, 9, 10]

/-- The witness is three-term-AP-free (machine-checked). -/
theorem witness3_apfree : has3AP witness3 = false := by rfl

/-- **Maximality certificate.**  Every further element of `[0, 11]` creates a
    three-term progression inside the witness (machine-checked). -/
theorem witness3_maximal :
    ∀ x ∈ List.range 12, x ∉ witness3 → has3AP (x :: witness3) = true := by
  decide

/-- Every element of the witness is at most 10. -/
theorem witness3_bound {x : Nat} (h : x ∈ witness3) : x ≤ 10 := by
  simp [witness3] at h
  omega

/-- No three-term progression of `[0, 10]` lies in the witness
    (machine-checked). -/
theorem witness3_no3AP :
    ∀ a ∈ List.range 11, ∀ d ∈ List.range 11, 0 < d →
      ¬ (a ∈ witness3 ∧ a + d ∈ witness3 ∧ a + 2 * d ∈ witness3) := by
  decide

/-- The witness is 3-AP-free in the formal sense as well. -/
theorem witness3_APFree : APFree 3 witness3 := by
  intro a d hd hall
  have h0 : a ∈ witness3 := by simpa using hall 0 (by simp)
  have h1 : a + d ∈ witness3 := by simpa using hall 1 (by simp)
  have h2 : a + 2 * d ∈ witness3 := by simpa using hall 2 (by simp)
  have hbound : a + 2 * d ≤ 10 := witness3_bound h2
  have hapos : a < 11 := by omega
  have hdpos : d < 11 := by omega
  exact witness3_no3AP a (by simp [hapos]) d (by simp [hdpos]) hd ⟨h0, h1, h2⟩

end UniversalBattle
