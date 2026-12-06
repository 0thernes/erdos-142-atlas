-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Negative Tamper Control (`Falsify/NegControlTamper129.lean`)

This file MUST fail Lean typechecking: adding a single element `(c = 0, v = 1)`
to the 128-element `(ℤ/4ℤ)^4` crystal creates an explicit 4-term arithmetic progression,
so `by decide` CANNOT certify `AP4Free` on the tampered 129-element set.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarZ4Hadamard

def witnessTampered129 (x : Fin (2 ^ 4 * 2 ^ 4)) : Bool :=
  if x.val = 1 then true else witnessZ4Pow4 x

theorem tampered_129_must_fail :
    ((List.finRange 256).all fun a =>
      (List.finRange 256).all fun g =>
        let t0 := a
        let t1 := (Z4Pow 4).mul a g
        let t2 := (Z4Pow 4).mul t1 g
        let t3 := (Z4Pow 4).mul t2 g
        !(witnessTampered129 t0 && witnessTampered129 t1 && witnessTampered129 t2 && witnessTampered129 t3 &&
          (t0 != t1) && (t0 != t2) && (t0 != t3) && (t1 != t2) && (t1 != t3) && (t2 != t3))) = true := by
  decide

end PalomarZ4Hadamard
