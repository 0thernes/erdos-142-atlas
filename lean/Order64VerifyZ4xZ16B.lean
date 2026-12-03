/-
SPDX-License-Identifier: Apache-2.0
Pure-kernel (`by decide`, zero `native_decide`, `[propext, Quot.sound]` only)
chunked verification certificates (Part B: orbits 88..175 of 176 + `z2x16_no_7_7`)
for `exact_Z4xZ16 : Z4xZ16.ExactMax 26`.
-/

import Order64TreeEngine
import Order64DataZ64
import Order64DataZ8xZ8
import Order64DataZ4xZ16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

namespace Order64VerifyZ4xZ16B

open Order64Abelian Order64TreeEngine Order64DataZ64 Order64DataZ8xZ8 Order64DataZ4xZ16

def Z2xZ16 : FinGroup 32 := z2Prod Z16
def encL0 (x : Fin 16) : Fin 32 := encZ2 false x
def encL1 (x : Fin 16) : Fin 32 := encZ2 true x
def encE416 (i : Fin 32) : Fin 64 := ⟨(i.val / 8) * 16 + 2 * (i.val % 8), by omega⟩
def encO416 (i : Fin 32) : Fin 64 := ⟨(i.val / 8) * 16 + (2 * (i.val % 8) + 1), by omega⟩

def checkZ4x16ItemB (item : Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) × RefuteTree32) : Bool :=
  let (sz, eMask, wits, tree) := item
  checkAdjWitList32 Z4xZ16 encE416 encO416 eMask wits &&
  checkRefute32 Z4xZ8 0x00FF00FF 0xFF00FF00 6 6 (27 - sz) 0 0 (buildAdjFromWits32 wits) tree

def checkAdj16B (G32 : FinGroup 32) (encE encO : Fin 16 → Fin 32)
    (eMask : Nat) (adj : List Nat) : Bool :=
  (adj.length == 16) &&
  (List.finRange 16).all fun u =>
    (List.finRange 16).all fun v =>
      if (adj.getD u.val 0).testBit v.val then
        (List.finRange 32).any fun g =>
          let tryStart (a : Fin 32) : Bool :=
            let t0 := a; let t1 := G32.mul t0 g; let t2 := G32.mul t1 g; let t3 := G32.mul t2 g
            (t0 != t1) && (t0 != t2) && (t0 != t3) && (t1 != t2) && (t1 != t3) && (t2 != t3) &&
            [t0, t1, t2, t3].all fun t =>
              (t == encO u) || (t == encO v) ||
              (List.finRange 16).any (fun w => (t == encE w) && eMask.testBit w.val)
          tryStart (encO u) || tryStart (encO v)
      else true

private theorem all_of_chunkB {α : Type} (p : α → Bool) (l : List α) (s len : Nat)
    (h1 : ((l.drop s).take len).all p = true) (h2 : (l.drop (s + len)).all p = true) :
    (l.drop s).all p = true := by
  have h := List.take_append_drop len (l.drop s)
  rw [← h, List.all_append, h1, List.drop_drop, h2]; rfl

def countBits16 (m : Nat) : Nat :=
  ((List.finRange 16).filter (fun i => m.testBit i.val)).length

theorem adj16Z2xZ16_all_valid :
    orbits16.all (fun (_, m) => checkAdj16B Z2xZ16 encL0 encL1 m (adj16Z2xZ16 m)) = true := by decide

theorem z2x16_no_7_7_all_refuted :
    orbits16.all (fun (_, m) =>
      let ev := countBits16 (m &&& 0x5555)
      let od := countBits16 (m &&& 0xAAAA)
      dfsNoO16Parity byMax16 (adj16Z2xZ16 m) (7 - ev) (7 - od) 16 0 0 0 0 0) = true := by decide

theorem z4x16_orbits_match :
    orbitsZ4xZ8_64.all (fun (sz, m) => z4x16OrbitsData.any (fun (sz', m', _, _) => sz == sz' && m == m')) = true := by decide

private theorem z416_c11 : ((z4x16OrbitsData.drop 88).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c12 : ((z4x16OrbitsData.drop 96).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c13 : ((z4x16OrbitsData.drop 104).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c14 : ((z4x16OrbitsData.drop 112).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c15 : ((z4x16OrbitsData.drop 120).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c16 : ((z4x16OrbitsData.drop 128).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c17 : ((z4x16OrbitsData.drop 136).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c18 : ((z4x16OrbitsData.drop 144).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c19 : ((z4x16OrbitsData.drop 152).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c20 : ((z4x16OrbitsData.drop 160).take 8).all checkZ4x16ItemB = true := by decide
private theorem z416_c21 : (z4x16OrbitsData.drop 168).all checkZ4x16ItemB = true := by decide

theorem z4x16_partB_refuted : (z4x16OrbitsData.drop 88).all checkZ4x16ItemB = true := by
  have h20 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 160 8 z416_c20 z416_c21
  have h19 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 152 8 z416_c19 h20
  have h18 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 144 8 z416_c18 h19
  have h17 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 136 8 z416_c17 h18
  have h16 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 128 8 z416_c16 h17
  have h15 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 120 8 z416_c15 h16
  have h14 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 112 8 z416_c14 h15
  have h13 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 104 8 z416_c13 h14
  have h12 := all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 96 8 z416_c12 h13
  exact all_of_chunkB checkZ4x16ItemB z4x16OrbitsData 88 8 z416_c11 h12

end Order64VerifyZ4xZ16B
