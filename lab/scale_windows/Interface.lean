-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Slices
set_option autoImplicit false
namespace SlotBound.Lift

def Row (A : List Nat) (K : Nat) (h : Int) (x : Nat) : Prop :=
  ∃ a b : Int, a + h*b = (x:Int) ∧
    ∀ i : Int, 1 ≤ i → i ≤ (K:Int) → i ≠ h → a + i*b ∈ sitesOf A 1

def Strip (A : List Nat) (L : Nat) (h : Int) (x : Nat) : Prop :=
  ∃ a b : Int, a + h*b = (x:Int) ∧ a ∈ sitesOf A 1 ∧
    ∀ i : Int, 1 ≤ i → i ≤ (L:Int) → a - i*b ∈ sitesOf A 1 ∧
      (i ≠ h → a + i*b ∈ sitesOf A 1)

def Bound (K e f C : Nat) : Prop :=
  ∀ (xs : List Nat), xs.Nodup → ∀ (A : List Nat), 0 < A.length →
    ∀ h : Int, 1 ≤ h → h ≤ (K:Int) → (∀ x ∈ xs, Row A K h x) →
      xs.length^e ≤ C*A.length^f

def StripBound (L e f C : Nat) : Prop :=
  ∀ (xs : List Nat), xs.Nodup → ∀ (A : List Nat), 0 < A.length →
    ∀ h : Int, 1 ≤ h → h ≤ (L:Int) → (∀ x ∈ xs, Strip A L h x) →
      xs.length^e ≤ C*A.length^f

end SlotBound.Lift
