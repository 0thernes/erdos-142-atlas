import G2SequentialCounter
import Std.Data.HashMap

/-! Number the typed literals in first-use order, as in the archived G2 encoder.
The proof in G2SequentialCounter is about the typed clauses. The finite replay
checks these numbers and their DIMACS row order against the archived files. -/

namespace ExportG2Counter

abbrev Cells := Std.HashMap (Nat × Nat) Nat

private def numberCell (n p j : Nat) : StateM Cells Nat := do
  let cells ← get
  if let some v := cells[(p, j)]? then
    return v
  let v := n + cells.size + 1
  set (cells.insert (p, j) v)
  return v

private def numberLit (n : Nat) : G2SequentialCounter.Lit → StateM Cells Int
  | .input p => pure (Int.ofNat p)
  | .pos p j => return Int.ofNat (← numberCell n p j)
  | .neg p j => return -(Int.ofNat (← numberCell n p j))

def emit (n target : Nat) : IO Unit := do
  let symbolic := G2SequentialCounter.clauses n target
  let (rows, cells) := (symbolic.mapM fun (row : List G2SequentialCounter.Lit) => row.mapM (numberLit n)).run {}
  let stdout ← IO.getStdout
  stdout.putStrLn s!"@ {n} {target} {n + cells.size}"
  for row in rows do
    stdout.putStrLn (String.intercalate " " (row.map toString) ++ " 0")

end ExportG2Counter

def main (requests : List String) : IO Unit := do
  for request in requests do
    match (request.splitOn ":").map String.toNat? with
    | [some n, some target] =>
      unless 1 ≤ target && target ≤ n do
        throw (IO.userError s!"require 1 ≤ target ≤ n in {request}")
      ExportG2Counter.emit n target
    | _ => throw (IO.userError s!"expected n:target, received {request}")
