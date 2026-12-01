import Std

/-! Native Lean replay of a 4-term, cutoff-22 positive-prefix certificate.
The original dump has a 24-byte little-endian header and 20-byte records.
Each record stores a 66-bit history in two 64-bit words, followed by a label.
The low bit is the latest one. The index stores only offsets into the file. -/
namespace Cutoff22Replay

@[inline] private def u32 (bytes : @& ByteArray) (i : Nat) : UInt64 :=
  bytes[i]!.toUInt64 ||| (bytes[i+1]!.toUInt64 <<< 8) |||
    (bytes[i+2]!.toUInt64 <<< 16) ||| (bytes[i+3]!.toUInt64 <<< 24)

@[inline] private def u64 (bytes : @& ByteArray) (i : Nat) : UInt64 :=
  u32 bytes i ||| (u32 bytes (i+4) <<< 32)

@[inline] private def mix (lo hi : UInt64) : UInt64 := Id.run do
  let x := lo ^^^ ((hi+1) * 0x9e3779b97f4a7c15)
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  return x ^^^ (x >>> 31)

/-- Zero marks an unused bucket. Every row offset starts at 24. The table
contains at most three rows per four buckets, so probing reaches an empty
bucket whenever the key is absent. -/
private def bucket (bytes : @& ByteArray) (index : @& Array Nat)
    (lo hi : UInt64) : Nat := Id.run do
  let mask := index.size - 1
  let mut slot := (mix lo hi &&& mask.toUInt64).toNat
  for _ in [:index.size] do
    let i := index[slot]!
    if i == 0 || (u64 bytes i == lo && u64 bytes (i+8) == hi) then
      return slot
    slot := (slot+1) &&& mask
  return index.size

@[inline] private def bitAt (lo hi age : UInt64) : Bool :=
  if age < 64 then (lo >>> age) &&& 1 != 0 else (hi >>> (age-64)) &&& 1 != 0

/-- At the new one, a forbidden progression with step d would require old
ones of ages d-g, 2d-g and 3d-g. Steps below g meet an empty gap. -/
private def legal (lo hi g : UInt64) : Bool := Id.run do
  let mut d := g
  while d ≤ 22 do
    if bitAt lo hi (d-g) && bitAt lo hi (2*d-g) && bitAt lo hi (3*d-g) then
      return false
    d := d + 1
  return true

/-- The old history moves back g sites, the new one occupies age zero,
and the only retained ages in the high word are 64 and 65. -/
@[inline] private def successor (lo hi g : UInt64) : UInt64 × UInt64 :=
  if g ≥ 66 then (1, 0)
  else if g ≥ 64 then (1, (lo <<< (g-64)) &&& 3)
  else ((lo <<< g) ||| 1, ((hi <<< g) ||| (lo >>> (64-g))) &&& 3)

private def requireIO (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

def verify (path : System.FilePath) (p q ceiling : Nat) : IO Unit := do
  requireIO (0 < p && p < q && q < 2^32 && ceiling < 2^31)
    "expected 0 < p < q < 2^32 and a nonnegative signed-32-bit label bound"
  let bytes ← IO.FS.readBinFile path
  requireIO (bytes.size ≥ 24) "truncated header"
  requireIO (u32 bytes 0 == 4 && u32 bytes 4 == 22 &&
    (u32 bytes 8).toNat == p && (u32 bytes 12).toNat == q) "unexpected certificate parameters"
  let n := (u64 bytes 16).toNat
  requireIO (n > 0 && 24 + 20*n == bytes.size) "incorrect record count or trailing bytes"
  let capacity := 2 ^ (Nat.log2 ((4*n+2)/3) + 1)
  let mut index : Array Nat := Array.replicate capacity 0
  let mut maximum := 0
  for r in [:n] do
    let i := 24 + 20*r
    let lo := u64 bytes i
    let hi := u64 bytes (i+8)
    let s := (u32 bytes (i+16)).toNat
    if lo &&& 1 == 0 || hi > 3 || s == 0 || s > ceiling then
      throw (IO.userError s!"invalid history or label at record {r}")
    let slot := bucket bytes index lo hi
    if slot ≥ capacity || index[slot]! != 0 then
      throw (IO.userError s!"duplicate history at record {r}")
    index := index.set! slot i
    maximum := max maximum s
  let start := index[bucket bytes index 1 0]!
  requireIO (start != 0 && (u32 bytes (start+16)).toNat ≥ q-p) "initial label fails"
  let mut edges := 0
  for r in [:n] do
    let i := 24+20*r
    let lo := u64 bytes i
    let hi := u64 bytes (i+8)
    let s := (u32 bytes (i+16)).toNat
    for k in [:1+(s-1)/p] do
      let gap := k+1
      if legal lo hi gap.toUInt64 then
        let (nextLo,nextHi) := successor lo hi gap.toUInt64
        let j := index[bucket bytes index nextLo nextHi]!
        if j == 0 then throw (IO.userError s!"missing successor at record {r}, gap {gap}")
        if (u32 bytes (j+16)).toNat < s+q-p*gap then
          throw (IO.userError s!"insufficient successor label at record {r}, gap {gap}")
        edges := edges+1
  IO.println s!"VERIFIED k=4 D=22 p={p} q={q} histories={n} edges={edges} max_label={maximum}"

end Cutoff22Replay

def main (args : List String) : IO Unit := do
  let [path,p,q,limit] := args | throw (IO.userError "Usage: cutoff22_replay DUMP P Q MAX_LABEL")
  let some p := p.toNat? | throw (IO.userError "invalid numerator")
  let some q := q.toNat? | throw (IO.userError "invalid denominator")
  let some limit := limit.toNat? | throw (IO.userError "invalid label bound")
  Cutoff22Replay.verify path p q limit
