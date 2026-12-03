/-
SPDX-License-Identifier: Apache-2.0
Pure-kernel (`by decide`, zero `native_decide`, `[propext, Quot.sound]` only)
chunked verification certificates for `exact_Z64 : Z64.ExactMax 24` (78 Z_32 orbits).
-/

import Order64TreeEngine
import Order64DataZ64

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 800000

namespace Order64VerifyZ64

open Order64Abelian Order64TreeEngine Order64DataZ64

def applyPermAux (f : Nat → Nat) (m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if m.testBit (f k) then acc + 2 ^ k else acc
    applyPermAux f m k acc'

def applyPerm (n : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  applyPermAux f m n 0

def encE64 (i : Fin 32) : Fin 64 := ⟨2 * i.val, by omega⟩
def encO64 (i : Fin 32) : Fin 64 := ⟨2 * i.val + 1, by omega⟩
def encE32 (i : Fin 16) : Fin 32 := ⟨2 * i.val, by omega⟩
def encO32 (i : Fin 16) : Fin 32 := ⟨2 * i.val + 1, by omega⟩

def checkAdj16In32 (G32 : FinGroup 32) (encE encO : Fin 16 → Fin 32)
    (eMask : Nat) (adj : List Nat) : Bool :=
  (adj.length == 16) &&
  (List.finRange 16).all fun u =>
    (List.finRange 16).all fun v =>
      if (adj.getD u.val 0).testBit v.val then
        (List.finRange 32).any fun g =>
          let tryStart (a : Fin 32) : Bool :=
            let t0 := a
            let t1 := G32.mul t0 g
            let t2 := G32.mul t1 g
            let t3 := G32.mul t2 g
            (t0 != t1) && (t0 != t2) && (t0 != t3) &&
            (t1 != t2) && (t1 != t3) && (t2 != t3) &&
            [t0, t1, t2, t3].all fun t =>
              (t == encO u) || (t == encO v) ||
              (List.finRange 16).any (fun w => (t == encE w) && eMask.testBit w.val)
          tryStart (encO u) || tryStart (encO v)
      else true

def interleave16 (m0 m1 : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, bit, acc =>
      let a1 := if m0.testBit k then acc + 2 ^ (2 * k) else acc
      let a2 := if m1.testBit k then a1 + 2 ^ (2 * k + 1) else a1
      go k bit a2
  go 16 0 0

def checkOrb16 (cnt m : Nat) : Bool :=
  match witLookup witTree16 m with
  | none => false
  | some code =>
    let u := code / 16
    let t := code % 16
    (u % 2 == 1) && decide (u < 16) &&
    orbits16.contains (cnt, applyPerm 16 (fun k => (u * k + t) % 16) m)

def checkLeafZ32 (e0Mask _cnt e2Mask : Nat) : Bool :=
  let m32 := interleave16 e0Mask e2Mask
  match witLookup witTreeZ32 m32 with
  | none => false
  | some code =>
    let u := code / 32
    let t := code % 32
    (u % 2 == 1) && decide (u < 32) &&
    orbitsZ32.contains (applyPerm 32 (fun k => (u * k + t) % 32) m32)

def checkZ64Item (item : Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) × RefuteTree32) : Bool :=
  let (eMask, wits, tree) := item
  checkAdjWitList32 Z64 encE64 encO64 eMask wits &&
  checkRefute32 Z32 0x55555555 0xAAAAAAAA 8 8 12 0 0 (buildAdjFromWits32 wits) tree

theorem all_of_chunk {α : Type} (p : α → Bool) (l : List α) (s len : Nat)
    (h1 : ((l.drop s).take len).all p = true) (h2 : (l.drop (s + len)).all p = true) :
    (l.drop s).all p = true := by
  have h := List.take_append_drop len (l.drop s)
  rw [← h, List.all_append, h1, List.drop_drop, h2]; rfl

theorem byMax16_valid : checkByMaxValid16 Z16 byMax16 = true := by decide
theorem dfsAll_Z16_orbits : dfsAll16From1 byMax16 7 checkOrb16 15 1 1 1 = true := by decide
theorem adj16Z32_all_valid :
    orbits16.all (fun (_, m) => checkAdj16In32 Z32 encE32 encO32 m (adj16Z32 m)) = true := by decide

private theorem dfsZ32_c0 : ((orbits16.drop 0).take 7).all (fun (c0, m0) =>
    dfsAll16Adj byMax16 (adj16Z32 m0) (13 - c0) (checkLeafZ32 m0) 16 0 0 0 0) = true := by decide
private theorem dfsZ32_c1 : ((orbits16.drop 7).take 6).all (fun (c0, m0) =>
    dfsAll16Adj byMax16 (adj16Z32 m0) (13 - c0) (checkLeafZ32 m0) 16 0 0 0 0) = true := by decide
private theorem dfsZ32_c2 : (orbits16.drop 13).all (fun (c0, m0) =>
    dfsAll16Adj byMax16 (adj16Z32 m0) (13 - c0) (checkLeafZ32 m0) 16 0 0 0 0) = true := by decide

theorem dfsAll_Z32_orbits :
    orbits16.all (fun (c0, m0) =>
      dfsAll16Adj byMax16 (adj16Z32 m0) (13 - c0) (checkLeafZ32 m0) 16 0 0 0 0) = true := by
  have h1 := all_of_chunk _ orbits16 7 6 dfsZ32_c1 dfsZ32_c2
  have h0 := all_of_chunk _ orbits16 0 7 dfsZ32_c0 h1
  simpa using h0

theorem z64_orbits_match :
    orbitsZ32.all (fun m => z64OrbitsData.any (fun (m', _, _) => m == m')) = true := by decide

private theorem z64_c0 : ((z64OrbitsData.drop 0).take 8).all checkZ64Item = true := by decide
private theorem z64_c1 : ((z64OrbitsData.drop 8).take 8).all checkZ64Item = true := by decide
private theorem z64_c2 : ((z64OrbitsData.drop 16).take 8).all checkZ64Item = true := by decide
private theorem z64_c3 : ((z64OrbitsData.drop 24).take 8).all checkZ64Item = true := by decide
private theorem z64_c4 : ((z64OrbitsData.drop 32).take 8).all checkZ64Item = true := by decide
private theorem z64_c5 : ((z64OrbitsData.drop 40).take 8).all checkZ64Item = true := by decide
private theorem z64_c6 : ((z64OrbitsData.drop 48).take 8).all checkZ64Item = true := by decide
private theorem z64_c7 : ((z64OrbitsData.drop 56).take 8).all checkZ64Item = true := by decide
private theorem z64_c8 : ((z64OrbitsData.drop 64).take 8).all checkZ64Item = true := by decide
private theorem z64_c9 : (z64OrbitsData.drop 72).all checkZ64Item = true := by decide

theorem z64_all_refuted : z64OrbitsData.all checkZ64Item = true := by
  have h8 := all_of_chunk checkZ64Item z64OrbitsData 64 8 z64_c8 z64_c9
  have h7 := all_of_chunk checkZ64Item z64OrbitsData 56 8 z64_c7 h8
  have h6 := all_of_chunk checkZ64Item z64OrbitsData 48 8 z64_c6 h7
  have h5 := all_of_chunk checkZ64Item z64OrbitsData 40 8 z64_c5 h6
  have h4 := all_of_chunk checkZ64Item z64OrbitsData 32 8 z64_c4 h5
  have h3 := all_of_chunk checkZ64Item z64OrbitsData 24 8 z64_c3 h4
  have h2 := all_of_chunk checkZ64Item z64OrbitsData 16 8 z64_c2 h3
  have h1 := all_of_chunk checkZ64Item z64OrbitsData 8 8 z64_c1 h2
  have h0 := all_of_chunk checkZ64Item z64OrbitsData 0 8 z64_c0 h1
  simpa using h0

end Order64VerifyZ64
