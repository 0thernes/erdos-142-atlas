import MaxCardBitmask

/-!
# Exact `r_3(N)` table extension past `N = 44` in core Lean 4

Zero-Mathlib, zero-`native_decide` extension of `MaxCardBitmask`.  This file
does not edit `MaxCardBitmask.lean`.  Jump/plateau lemmas are re-proved
because they are `private` there.  `CapsSound` certificates use a concrete
list definitionally equal to `a003002`, and each `noExt3` goal is decided
after unfolding a concrete caps literal.

This module proves `r 3 45 = 16` (the first plateau past the cutoff-envelope
equality boundary, where `E(45) = 17 > r_3(45) = 16`).  Further lengths are
split into `GrokMaxCardBitmaskExt46.lean`, `…Ext47.lean`, … so each `decide`
runs in its own compiler process and stays under the 5 GiB CI budget
(a combined 45-to-50 file peaked above 7 GiB because proof terms accumulated).
-/

namespace GrokMaxCardBitmaskExt

open Erdos142Patched MaxCardBitmask

theorem exact_jump {N v : Nat} {W : List Nat}
    (hprev : r 3 N = v)
    (hw : checkWitness3 (N + 1) W = true)
    (hlen : W.length = v + 1) :
    r 3 (N + 1) = v + 1 := by
  have hlo : v + 1 ≤ r 3 (N + 1) := hlen ▸ witness_lower hw
  have hhi : r 3 (N + 1) ≤ v + 1 := hprev ▸ r_succ_le_add_one 3 N
  omega

theorem exact_plateau {N v : Nat} {caps : List Nat}
    (hprev : r 3 N = v)
    (hcaps : CapsSound caps)
    (hok : noExt3 caps 0 (N + 1) (v + 1) [] = true) :
    r 3 (N + 1) = v := by
  have hlo : v ≤ r 3 (N + 1) := hprev ▸ r_le_succ 3 N
  have hhi : r 3 (N + 1) ≤ v := upper_of_noExt3 hcaps hok
  omega

theorem getD_indep_of_default {α : Type} {l : List α} {i : Nat} {d d' : α}
    (h : i < l.length) : l.getD i d = l.getD i d' := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some, Option.getD_some]

def caps44 : List Nat := [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16]

theorem caps44_eq_a003002 : caps44 = a003002 := rfl

theorem caps44_length : caps44.length = 45 := rfl

/-- `CapsSound` for the concrete 0-to-44 table, rebuilt from `r3_table_0_to_44`. -/
theorem cs44 : CapsSound caps44 := by
  intro m hm
  have hle : m ≤ 44 := by
    have := caps44_length
    omega
  have heq := r3_table_0_to_44 m hle
  have hltA : m < a003002.length := by
    have : a003002.length = 45 := rfl
    omega
  rw [caps44_eq_a003002]
  have hget : a003002.getD m m = a003002.getD m 0 := getD_indep_of_default hltA
  rw [hget, heq]
  exact Nat.le_refl _

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- Kernel check that `[0, 45)` admits no 3-AP-free 17-set. -/
theorem noext45 : noExt3 caps44 0 45 17 [] = true := by
  unfold caps44
  decide

/-- First plateau past the cutoff-envelope equality boundary: `r 3 45 = 16`. -/
theorem r3_45 : r 3 45 = 16 := exact_plateau r3_44 cs44 noext45

def caps45 : List Nat := [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16, 16]

theorem caps45_eq : caps44 ++ [16] = caps45 := rfl

theorem caps45_length : caps45.length = 46 := rfl

theorem cs45 : CapsSound caps45 :=
  caps45_eq ▸ capsSound_append cs44 caps44_length r3_45

end GrokMaxCardBitmaskExt
