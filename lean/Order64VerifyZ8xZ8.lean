/-
SPDX-License-Identifier: Apache-2.0
Pure-kernel (`by decide`, zero `native_decide`, `[propext, Quot.sound]` only)
chunked verification certificates for `exact_Z8xZ8 : Z8xZ8.ExactMax 28` (88 Z_4xZ_8 orbits)
plus shared 176-orbit canonicalization of `Z_4 × Z_8` (`|E| ≥ 15`).
-/

import Order64TreeEngine
import Order64DataZ8xZ8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

namespace Order64VerifyZ8xZ8

open Order64Abelian Order64TreeEngine Order64DataZ8xZ8

def applyPermAux (f : Nat → Nat) (m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if m.testBit (f k) then acc + 2 ^ k else acc
    applyPermAux f m k acc'

def applyPerm (n : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  applyPermAux f m n 0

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

private theorem all_of_chunk {α : Type} (p : α → Bool) (l : List α) (s len : Nat)
    (h1 : ((l.drop s).take len).all p = true) (h2 : (l.drop (s + len)).all p = true) :
    (l.drop s).all p = true := by
  have h := List.take_append_drop len (l.drop s)
  rw [← h, List.all_append, h1, List.drop_drop, h2]; rfl

def Z2xZ8 : FinGroup 16 := z2Prod Z8

def encE88 (i : Fin 32) : Fin 64 := ⟨(i.val % 8) * 8 + 2 * (i.val / 8), by omega⟩
def encO88 (i : Fin 32) : Fin 64 := ⟨(i.val % 8) * 8 + (2 * (i.val / 8) + 1), by omega⟩
def encE48 (x : Fin 16) : Fin 32 := ⟨(2 * (x.val / 8)) * 8 + x.val % 8, by omega⟩
def encO48 (x : Fin 16) : Fin 32 := ⟨(2 * (x.val / 8) + 1) * 8 + x.val % 8, by omega⟩

def interleaveZ48 (m0 m1 : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      let p := k / 8
      let c := k % 8
      let a1 := if m0.testBit k then acc + 2 ^ ((2 * p) * 8 + c) else acc
      let a2 := if m1.testBit k then a1 + 2 ^ ((2 * p + 1) * 8 + c) else a1
      go k a2
  go 16 0

def permZ48_64 (p q r s ta tc k : Nat) : Nat :=
  ((p * (k / 8) + 2 * q * (k % 8) + ta) % 4) * 8 + (2 * r * (k / 8) + s * (k % 8) + tc) % 8

def permZ48_128 (p q r s ta tc k : Nat) : Nat :=
  ((p * (k / 8) + q * (k % 8) + ta) % 4) * 8 + (2 * r * (k / 8) + s * (k % 8) + tc) % 8

def permZ28 (s q ta tc k : Nat) : Nat :=
  ((k / 8 + q * (k % 8) + ta) % 2) * 8 + (s * (k % 8) + tc) % 8

def checkOrb28_8 (cnt m : Nat) : Bool :=
  match witLookup witTree28_8 m with
  | none => false
  | some code =>
    let tc := code % 8
    let ta := (code / 8) % 2
    let q := (code / 16) % 2
    let s := code / 32
    (s % 2 == 1) && decide (s < 8) &&
    orbits28_8.contains (cnt, applyPerm 16 (permZ28 s q ta tc) m)

def checkLeafZ48_64 (c0 e0Mask c1 e1Mask : Nat) : Bool :=
  let m32 := interleaveZ48 e0Mask e1Mask
  match witLookup witTreeZ4xZ8_64 m32 with
  | none => false
  | some code =>
    let tc := code % 8
    let ta := (code / 8) % 4
    let s := 2 * ((code / 32) % 4) + 1
    let r := (code / 128) % 4
    let q := (code / 512) % 2
    let p_idx := code / 1024
    let p := 2 * p_idx + 1
    decide (p_idx < 2) &&
    orbitsZ4xZ8_64.contains (c0 + c1, applyPerm 32 (permZ48_64 p q r s ta tc) m32)

def checkMap176to88 (item : Nat × Nat) : Bool :=
  let (sz, m32) := item
  let code := map176to88 m32
  let tc := code % 8
  let ta := (code / 8) % 4
  let s := 2 * ((code / 32) % 4) + 1
  let r := (code / 128) % 4
  let q := (code / 512) % 4
  let p_idx := code / 2048
  let p := 2 * p_idx + 1
  decide (p_idx < 2) &&
  orbitsZ8xZ8.contains (sz, applyPerm 32 (permZ48_128 p q r s ta tc) m32)

def checkZ8x8Item (item : Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) × RefuteTree32) : Bool :=
  let (sz, eMask, wits, tree) := item
  checkAdjWitList32 Z8xZ8 encE88 encO88 eMask wits &&
  checkRefute32 Z4xZ8 0x00FF00FF 0xFF00FF00 10 10 (29 - sz) 0 0 (buildAdjFromWits32 wits) tree

theorem byMax28_valid : checkByMaxValid16 Z2xZ8 byMax28 = true := by decide
theorem dfsAll_Z2xZ8_8 : dfsAll16From1 byMax28 8 checkOrb28_8 15 1 1 1 = true := by decide

private theorem adj48_c0 : ((orbits28_8.drop 0).take 15).all (fun (_, m) => checkAdj16In32 Z4xZ8 encE48 encO48 m (adj16Z4xZ8 m)) = true := by decide
private theorem adj48_c1 : ((orbits28_8.drop 15).take 15).all (fun (_, m) => checkAdj16In32 Z4xZ8 encE48 encO48 m (adj16Z4xZ8 m)) = true := by decide
private theorem adj48_c2 : (orbits28_8.drop 30).all (fun (_, m) => checkAdj16In32 Z4xZ8 encE48 encO48 m (adj16Z4xZ8 m)) = true := by decide

theorem adj16Z4xZ8_all_valid :
    orbits28_8.all (fun (_, m) => checkAdj16In32 Z4xZ8 encE48 encO48 m (adj16Z4xZ8 m)) = true := by
  have h1 := all_of_chunk _ orbits28_8 15 15 adj48_c1 adj48_c2
  have h0 := all_of_chunk _ orbits28_8 0 15 adj48_c0 h1
  simpa using h0

private def chkDfs48 (item : Nat × Nat) : Bool :=
  dfsAll16Adj byMax28 (adj16Z4xZ8 item.2) (15 - item.1) (checkLeafZ48_64 item.1 item.2) 16 0 0 0 0

private theorem dfs48_c0 : ((orbits28_8.drop 0).take 6).all chkDfs48 = true := by decide
private theorem dfs48_c1 : ((orbits28_8.drop 6).take 6).all chkDfs48 = true := by decide
private theorem dfs48_c2 : ((orbits28_8.drop 12).take 6).all chkDfs48 = true := by decide
private theorem dfs48_c3 : ((orbits28_8.drop 18).take 6).all chkDfs48 = true := by decide
private theorem dfs48_c4 : ((orbits28_8.drop 24).take 6).all chkDfs48 = true := by decide
private theorem dfs48_c5 : ((orbits28_8.drop 30).take 6).all chkDfs48 = true := by decide
private theorem dfs48_c6 : (orbits28_8.drop 36).all chkDfs48 = true := by decide

theorem dfsAll_Z4xZ8_64_orbits : orbits28_8.all chkDfs48 = true := by
  have h5 := all_of_chunk chkDfs48 orbits28_8 30 6 dfs48_c5 dfs48_c6
  have h4 := all_of_chunk chkDfs48 orbits28_8 24 6 dfs48_c4 h5
  have h3 := all_of_chunk chkDfs48 orbits28_8 18 6 dfs48_c3 h4
  have h2 := all_of_chunk chkDfs48 orbits28_8 12 6 dfs48_c2 h3
  have h1 := all_of_chunk chkDfs48 orbits28_8 6 6 dfs48_c1 h2
  have h0 := all_of_chunk chkDfs48 orbits28_8 0 6 dfs48_c0 h1
  simpa using h0

theorem map176to88_valid : orbitsZ4xZ8_64.all checkMap176to88 = true := by decide
theorem z8x8_orbits_match :
    orbitsZ8xZ8.all (fun (sz, m) => z8x8OrbitsData.any (fun (sz', m', _, _) => sz == sz' && m == m')) = true := by decide

private theorem z8x8_c0  : ((z8x8OrbitsData.drop 0).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c1  : ((z8x8OrbitsData.drop 8).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c2  : ((z8x8OrbitsData.drop 16).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c3  : ((z8x8OrbitsData.drop 24).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c4  : ((z8x8OrbitsData.drop 32).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c5  : ((z8x8OrbitsData.drop 40).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c6  : ((z8x8OrbitsData.drop 48).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c7  : ((z8x8OrbitsData.drop 56).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c8  : ((z8x8OrbitsData.drop 64).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c9  : ((z8x8OrbitsData.drop 72).take 8).all checkZ8x8Item = true := by decide
private theorem z8x8_c10 : (z8x8OrbitsData.drop 80).all checkZ8x8Item = true := by decide

theorem z8x8_all_refuted : z8x8OrbitsData.all checkZ8x8Item = true := by
  have h9 := all_of_chunk checkZ8x8Item z8x8OrbitsData 72 8 z8x8_c9 z8x8_c10
  have h8 := all_of_chunk checkZ8x8Item z8x8OrbitsData 64 8 z8x8_c8 h9
  have h7 := all_of_chunk checkZ8x8Item z8x8OrbitsData 56 8 z8x8_c7 h8
  have h6 := all_of_chunk checkZ8x8Item z8x8OrbitsData 48 8 z8x8_c6 h7
  have h5 := all_of_chunk checkZ8x8Item z8x8OrbitsData 40 8 z8x8_c5 h6
  have h4 := all_of_chunk checkZ8x8Item z8x8OrbitsData 32 8 z8x8_c4 h5
  have h3 := all_of_chunk checkZ8x8Item z8x8OrbitsData 24 8 z8x8_c3 h4
  have h2 := all_of_chunk checkZ8x8Item z8x8OrbitsData 16 8 z8x8_c2 h3
  have h1 := all_of_chunk checkZ8x8Item z8x8OrbitsData 8 8 z8x8_c1 h2
  have h0 := all_of_chunk checkZ8x8Item z8x8OrbitsData 0 8 z8x8_c0 h1
  simpa using h0

end Order64VerifyZ8xZ8
