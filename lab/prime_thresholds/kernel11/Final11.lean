-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, Independent Researcher, Spokane, Washington.
-- Complete p=11 threshold using the imported MRST block certificate checker.
import MaskRow0
import MaskRow1
import MaskRow2
import MaskRow3
import MaskRow4
import MaskRow5
import MaskRow6
import MaskRow7
import MaskRow8
import MaskRow9
import MaskRow10

namespace MRST.Eleven

theorem patterns (x y : Nat) (hx : x ≤ y) (hy : y < 11) :
    ∃ parts cert, validPattern 11 x y parts = true ∧
      checkCert 11 113 words parts [] cert = true := by
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0 y hx hy
  · exact row1 y hx hy
  · exact row2 y hx hy
  · exact row3 y hx hy
  · exact row4 y hx hy
  · exact row5 y hx hy
  · exact row6 y hx hy
  · exact row7 y hx hy
  · exact row8 y hx hy
  · exact row9 y hx hy
  · exact row10 y hx hy

theorem upper : ∀ H, IsAPTransversal 11 113 H → 13 ≤ countIcc 113 H :=
  exclude_small_prime_from_certs (p := 11) (by decide) words complete patterns

private theorem prime11 : IsPrimeNat 11 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 11 := Nat.le_of_dvd (by decide) hd
  have hmod : 11 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem threshold :
    (∃ H, IsAPTransversal 11 112 H ∧ countIcc 112 H = 12) ∧
    (∀ H, IsAPTransversal 11 113 H → 13 ≤ countIcc 113 H) := by
  exact ⟨⟨canonWitness 11 2, canonWitness_isTransversal (s := 2) prime11 (by decide),
    canonWitness_count (p := 11) (s := 2) (by decide) (by decide)⟩, upper⟩

#print axioms patterns
#print axioms upper
#print axioms threshold
end MRST.Eleven
