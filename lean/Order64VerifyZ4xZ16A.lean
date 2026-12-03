/-
SPDX-License-Identifier: Apache-2.0
Pure-kernel (`by decide`, zero `native_decide`, `[propext, Quot.sound]` only)
chunked verification certificates (Part A: orbits 0..87 of 176) for `exact_Z4xZ16 : Z4xZ16.ExactMax 26`.
-/

import Order64TreeEngine
import Order64DataZ4xZ16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

namespace Order64VerifyZ4xZ16A

open Order64Abelian Order64TreeEngine Order64DataZ4xZ16

def encE416 (i : Fin 32) : Fin 64 := ⟨(i.val / 8) * 16 + 2 * (i.val % 8), by omega⟩
def encO416 (i : Fin 32) : Fin 64 := ⟨(i.val / 8) * 16 + (2 * (i.val % 8) + 1), by omega⟩

def checkZ4x16Item (item : Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) × RefuteTree32) : Bool :=
  let (sz, eMask, wits, tree) := item
  checkAdjWitList32 Z4xZ16 encE416 encO416 eMask wits &&
  checkRefute32 Z4xZ8 0x00FF00FF 0xFF00FF00 6 6 (27 - sz) 0 0 (buildAdjFromWits32 wits) tree

private theorem take_append_chunk {α : Type} (p : α → Bool) (l : List α) (s a b : Nat)
    (h1 : ((l.drop s).take a).all p = true)
    (h2 : ((l.drop (s + a)).take b).all p = true) :
    ((l.drop s).take (a + b)).all p = true := by
  have hsplit : (l.drop s).take (a + b) = (l.drop s).take a ++ ((l.drop s).drop a).take b := by
    have ht := List.take_append_drop a ((l.drop s).take (a + b))
    rw [List.take_take, Nat.min_eq_left (by omega)] at ht
    rw [List.drop_take] at ht
    have hsub : a + b - a = b := by omega
    rw [hsub] at ht
    exact ht.symm
  rw [hsplit, List.all_append, h1, List.drop_drop, h2]; rfl

private theorem z416_c0  : ((z4x16OrbitsData.drop 0).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c1  : ((z4x16OrbitsData.drop 8).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c2  : ((z4x16OrbitsData.drop 16).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c3  : ((z4x16OrbitsData.drop 24).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c4  : ((z4x16OrbitsData.drop 32).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c5  : ((z4x16OrbitsData.drop 40).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c6  : ((z4x16OrbitsData.drop 48).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c7  : ((z4x16OrbitsData.drop 56).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c8  : ((z4x16OrbitsData.drop 64).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c9  : ((z4x16OrbitsData.drop 72).take 8).all checkZ4x16Item = true := by decide
private theorem z416_c10 : ((z4x16OrbitsData.drop 80).take 8).all checkZ4x16Item = true := by decide

theorem z4x16_partA_refuted : (z4x16OrbitsData.take 88).all checkZ4x16Item = true := by
  have h9 := take_append_chunk checkZ4x16Item z4x16OrbitsData 72 8 8 z416_c9 z416_c10
  have h8 := take_append_chunk checkZ4x16Item z4x16OrbitsData 64 8 16 z416_c8 h9
  have h7 := take_append_chunk checkZ4x16Item z4x16OrbitsData 56 8 24 z416_c7 h8
  have h6 := take_append_chunk checkZ4x16Item z4x16OrbitsData 48 8 32 z416_c6 h7
  have h5 := take_append_chunk checkZ4x16Item z4x16OrbitsData 40 8 40 z416_c5 h6
  have h4 := take_append_chunk checkZ4x16Item z4x16OrbitsData 32 8 48 z416_c4 h5
  have h3 := take_append_chunk checkZ4x16Item z4x16OrbitsData 24 8 56 z416_c3 h4
  have h2 := take_append_chunk checkZ4x16Item z4x16OrbitsData 16 8 64 z416_c2 h3
  have h1 := take_append_chunk checkZ4x16Item z4x16OrbitsData 8 8 72 z416_c1 h2
  have h0 := take_append_chunk checkZ4x16Item z4x16OrbitsData 0 8 80 z416_c0 h1
  simpa using h0

end Order64VerifyZ4xZ16A
