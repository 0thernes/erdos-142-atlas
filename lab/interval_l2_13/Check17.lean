import Lean.Data.Json

/-! Standalone exact executable for the finite certificate.
    Run with lean --run Check17.lean cert.json. -/

open Lean
namespace Check17

def rows : Array Nat := Id.run do
  let mut ms := #[0]
  for i in [:17] do ms := ms.push (1 <<< i)
  for i in [:17] do
    for j in [i+1:17] do
      ms := ms.push ((1 <<< i) ||| (1 <<< j))
  return ms

def forbidden (s : Nat) : Bool := Id.run do
  for i in [:17] do
    if s.testBit i then
      for j in [i+1:17] do
        if s.testBit j && s.testBit (2*j-i) then return true
  return false

def requireThat (b : Bool) (msg : String) : Except String Unit := do
  unless b do throw msg

def check (json : Json) : Except String Unit := do
  let d ← (← json.getObjVal? "D").getInt?
  let q ← fromJson? (α := Array (Array Int)) (← json.getObjVal? "Q")
  let input ← (← json.getObjVal? "R").getArr?
  let n := q.size
  requireThat (0 < d && n == 109 && input.size == n && q.all (·.size == n)) "dimension"
  let mut r : Array (Array (Nat × Int)) := #[]
  for polynomial in input do
    let mut p := #[]
    for (name, value) in (← polynomial.getObj?) do
      let some k := name.toNat? | throw "row index"
      requireThat (k < rows.size && toString k == name) "row index range"
      p := p.push (rows[k]!, ← value.getInt?)
    r := r.push p
  let mut coeff := Array.replicate (1 <<< 17) (0 : Int)
  coeff := coeff.set! 0 (-8 * d)
  for i in [:17] do coeff := coeff.set! (1 <<< i) d
  for i in [:n] do
    for j in [:n] do
      let a := q[i]![j]!
      requireThat (a == q[j]![i]!) "nonsymmetric"
      for (s, u) in r[i]! do
        for (t, v) in r[j]! do
          let k := s ||| t
          coeff := coeff.set! k (coeff[k]! + a*u*v)
  for k in [:coeff.size] do
    if coeff[k]! != 0 then requireThat (forbidden k) s!"coefficient at {k}"
  -- Fraction-free elimination of the upper triangle.
  let mut b := q
  let mut prev := 1
  for i in [:n] do
    let pivot := b[i]![i]!
    requireThat (0 < pivot) s!"minor {i+1}"
    for j in [i+1:n] do
      let mut row := b[j]!
      b := b.set! j #[]
      for k in [j:n] do
        let a := pivot * row[k]! - b[i]![j]! * b[i]![k]!
        let x := a / prev
        requireThat (prev * x == a) "inexact division"
        row := row.set! k x
      b := b.set! j row
    prev := pivot
  return ()

def witness : Nat :=
  [0,1,3,4,9,10,12,13].foldl (fun n i => n ||| (1 <<< i)) 0

theorem witness_valid :
    forbidden witness = false ∧ (List.range 17 |>.filter witness.testBit).length = 8 := by
  decide +kernel

#print axioms witness_valid
end Check17

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "use lean --run Check17.lean cert.json")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  IO.ofExcept (Check17.check json)
  IO.println "PASS 17-site identity and 109 positive leading principal minors"
