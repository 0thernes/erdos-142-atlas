import ProgressionClauses

/-- Emit the signed DIMACS progression rows for every finite case in the four
G2 tables. Cardinality rows are reconstructed separately by the Python checker. -/
def main : IO Unit := do
  for (k, lastN) in [(3, 77), (4, 67), (5, 102), (6, 80)] do
    for n in [1:lastN+1] do
      IO.println s!"@ {k} {n}"
      for C in Erdos142Sat.rows k n do
        IO.println (String.intercalate " " (C.map fun v => "-" ++ toString v) ++ " 0")
