-- SPDX-License-Identifier: Apache-2.0
import Box
import MissingFibre

namespace StrictProduct

variable {F : Type*} [AddCommGroup F] [Fintype F] [Nontrivial F]
variable {a b : ℕ}

abbrev Split (F : Type*) (a b : ℕ) := (Fin a → F) × (Fin b → F)

/-- The unrestricted auxiliary alphabet can also be the original set.
This yields a recurring increase by the size of any reducible b-block. -/
theorem amplified_cube (dbl : Function.Injective (fun x : F => x + x))
    (ha : 0 < a) {S : Set (Split F a b)} (hs : Reducible S)
    (hd : S.ncard < Fintype.card F ^ a)
    {R : Set (Fin b → F)} (hr : Reducible R) :
    ∃ C : Set (Split F a b × Split F a b × Split F a b),
      Reducible C ∧ C.ncard = S.ncard ^ 3 + R.ncard := by
  let _ : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  obtain ⟨t,W,miss,fib,hw,hwc⟩ := projected_fibre hd hr
  have df (n : ℕ) : Function.Injective (fun x : Fin n → F => x + x) :=
    fun _ _ e => funext fun i => dbl (congrFun e i)
  have dg : Function.Injective (fun x : Split F a b => x + x) :=
    fun _ _ e => Prod.ext (df a (congrArg Prod.fst e)) (df b (congrArg Prod.snd e))
  obtain ⟨C,hc,eq⟩ := missing_fibre dg dg (df a) hs hw hs Prod.fst
    (fun _ _ => rfl) t miss fib
  refine ⟨C,hc,?_⟩
  rw [eq, hwc, pow_succ S.ncard 2, mul_comm]

/-- A constructive lower bound that needs no witness on the unused block. -/
theorem amplified_binary (dbl : Function.Injective (fun x : F => x + x))
    (ha : 0 < a) {S : Set (Split F a b)} (hs : Reducible S)
    (hd : S.ncard < Fintype.card F ^ a) :
    ∃ C : Set (Split F a b × Split F a b × Split F a b),
      Reducible C ∧ C.ncard = S.ncard ^ 3 + 2 ^ b := by
  obtain ⟨R,hr,eq⟩ := binary_box (F := F) b
  rw [← eq]
  exact amplified_cube dbl ha hs hd hr

#print axioms amplified_cube
#print axioms amplified_binary
end StrictProduct
