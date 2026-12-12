import Angle16Cyclic

/-! Executable replay. Only the soundness implication is a theorem here.
    Parsing constructs proposed witnesses, never proofs. -/
set_option autoImplicit false
open Angle16 Lasserre3CyclicSOS

private def wordsOf (line : String) : List Int :=
  (line.trimAscii.toString.splitOn " ").map String.toInt!

private def readRows (path : String) : IO (Array (List Int)) := do
  let rows ← IO.FS.lines path
  return rows.map wordsOf

private def treeAt : Nat → Array (List Int) → Nat → Nat → IntTree
  | 0, _, _, _ => .leaf
  | depth+1, rows, lo, hi =>
    if lo ≥ hi then .leaf else
    let mid := (lo+hi)/2
    let r := rows[mid]!
    .node r[0]!.toNat r[1]! (treeAt depth rows lo mid) (treeAt depth rows (mid+1) hi)

private def readLower (path : String) : IO Lower := do
  let t ← readRows path
  let b := t[1]!.map Int.toNat
  let k := b.length + 2
  return ⟨t[0]![0]!, b, (t.extract 2 k).toList, treeAt t.size t k t.size⟩

private def parsePairs : List Int → List PairWit
  | tag :: a :: b :: c :: rest =>
    let w := if tag == 0 then PairWit.ap3 a.toNat b.toNat c.toNat
             else PairWit.orb a.toNat b.toNat c.toNat
    w :: parsePairs rest
  | _ => []

private def readDual (path : String) : IO DualCert := do
  let t ← readRows path
  let p := t[0]![0]!.toNat
  let reps := t[2]!.map Int.toNat
  let m := reps.length
  let rw := (t.extract 4 (4+m)).toList.map fun r =>
    (r[0]!.toNat,r[1]!.toNat,r[2]!.toNat)
  let mut idx := 4+m
  let mut pairs := #[]
  for i in [:m] do
    let stop := idx + m - i
    pairs := pairs.push ((t.extract idx stop).toList.map parsePairs)
    idx := stop
  let terms := (t.extract (idx+2) t.size).toList.map fun row =>
    if row[0]! == (0 : Int) then SOSTerm.b0 row[1]! row[2]! (row.drop 3)
    else SOSTerm.b1 row[1]! ((row.drop 2).take m) (row.drop (2+m))
  return ⟨p, t[1]!.map Int.toNat, reps, t[3]!.map Int.toNat, rw, pairs.toList,
     t[idx]!, t[idx+1]!, terms⟩

def main (args : List String) : IO Unit := do
  let [prime, lo, hi] := args | throw (IO.userError "expected prime, primal path and dual path")
  let p := prime.toNat!
  unless p == 23 || p == 29 do throw (IO.userError "unsupported prime")
  let b ← readLower lo
  let a ← readDual hi
  let n : Int := if p == 23 then 69208495 else 84286180
  let num : Int := if p == 23 then 6025724 else 8010331
  unless accepts p num 1000000 10000000 n a b do
    throw (IO.userError s!"p={p} rejected")
  IO.println s!"p={p} accepted: {num}/1000000 < {n}/10000000"
  unless !(checkLower p 10000000 (n+1) b) do
    throw (IO.userError "incorrect primal objective accepted")
  unless !(checkDualCert { a with terms := [] } num 1000000) do
    throw (IO.userError "empty dual accepted")
  IO.println "Incorrect objective and empty dual rejected."
