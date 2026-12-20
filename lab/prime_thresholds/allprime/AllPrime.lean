-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026.
import Coloring
import Check13
import Check17
import Check19
import Check23
namespace MRST.Middle

theorem allFour : remaining = true := by
  simp only [remaining,tested13,tested17,tested19,tested23,Bool.and_self]

theorem allPrimeUpper {p : Nat} (hp : IsPrimeNat p) (h5 : 5 ≤ p) :
    ∀ H, IsAPTransversal p (p*(p-1)+3) H → p+2 ≤ countIcc (p*(p-1)+3) H :=
  universalUpper allFour hp h5

theorem mixedThreshold {p n : Nat} (hp : IsPrimeNat p) (h5 : 5 ≤ p) :
    (∃ f, ValidColoring p (p+1) n f) ↔ n < p*(p-1)+3 :=
  mixedOfBounds (universalThreshold allFour hp h5).1 (allPrimeUpper hp h5)

theorem exactSizes {p s : Nat} (hp : IsPrimeNat p) (h5 : 5 ≤ p) (hs : s ≤ 3) :
    let n := p*(p-1)+s
    (∃ H, IsAPTransversal p n H ∧ countIcc n H = p-1+s) ∧
    (∀ H, IsAPTransversal p n H → p-1+s ≤ countIcc n H) ∧
    (∃ A, IsAPFree p n A ∧ countIcc n A = (p-1)*(p-1)) ∧
    (∀ A, IsAPFree p n A → countIcc n A ≤ (p-1)*(p-1)) :=
  universalSizes allFour hp h5 hs

theorem upper13 : ∀ H, IsAPTransversal 13 159 H → 15 ≤ countIcc 159 H :=
  upper (p:=13) (by decide) (by decide) tested13
theorem upper17 : ∀ H, IsAPTransversal 17 275 H → 19 ≤ countIcc 275 H :=
  upper (p:=17) (by decide) (by decide) tested17
theorem upper19 : ∀ H, IsAPTransversal 19 345 H → 21 ≤ countIcc 345 H :=
  upper (p:=19) (by decide) (by decide) tested19
theorem upper23 : ∀ H, IsAPTransversal 23 509 H → 25 ≤ countIcc 509 H :=
  upper (p:=23) (by decide) (by decide) tested23

#print axioms Eleven.upper
#print axioms upper13
#print axioms upper17
#print axioms upper19
#print axioms upper23
#print axioms allPrimeUpper
#print axioms mixedThreshold
#print axioms exactSizes
end MRST.Middle
