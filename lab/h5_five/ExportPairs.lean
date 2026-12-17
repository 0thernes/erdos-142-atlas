-- SPDX-License-Identifier: Apache-2.0
import OrbitCover5Data

/-- Read the actual tree through the function used by the cover proof. -/
def main : IO Unit := do
  for i in [:2759] do
    let p := OrbitCover5Data.pairAt i
    IO.println s!"{p.1} {p.2}"
