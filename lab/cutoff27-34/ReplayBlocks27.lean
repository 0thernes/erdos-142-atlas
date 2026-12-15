import Std

/-! **Total compiled executable Lean 4 IO verifier (zero `partial def`; structurally terminating).**
Native Lean 4.35 replay of `AP4BLOCK` certificates up to `D ≤ 31`.
Checks every row directly using two 64-bit limbs (128-bit full `3D` age history),
testing each 4-AP directly without shared code with the Rust generator or C++20 checker. -/
namespace AP4BlockReplay27

@[inline] private def read32 (b : @& ByteArray) (i : Nat) : UInt64 :=
  b[i]!.toUInt64 ||| (b[i+1]!.toUInt64 <<< 8) |||
    (b[i+2]!.toUInt64 <<< 16) ||| (b[i+3]!.toUInt64 <<< 24)

@[inline] private def read64 (b : @& ByteArray) (i : Nat) : UInt64 :=
  read32 b i ||| (read32 b (i+4) <<< 32)

private structure Checkpoints where
  bytes : ByteArray
  slots : Array Nat
  d : UInt64
  p : UInt64
  q : UInt64
  cap : UInt64

private def bucket (b : @& ByteArray) (slots : @& Array Nat) (occ forbid : UInt64) : Nat := Id.run do
  let mask := slots.size - 1
  let h := (occ ^^^ (forbid * 0x9e3779b97f4a7c15)) * 0xd6e8feb86659fd93
  let mut i := ((h ^^^ (h >>> 32)) &&& mask.toUInt64).toNat
  for _ in [:slots.size] do
    let pos := slots[i]!
    if pos == 0 || (read64 b pos == occ && read32 b (pos+8) == forbid) then return i
    i := (i+1) &&& mask
  return slots.size

@[inline] private def lowMask (width : UInt64) : UInt64 := (1 <<< width) - 1

/-- For `D ≤ 31`, `a + e ≤ 2D - 1 ≤ 61 < 64` (fits in `lo`) and `a + 2e ≤ 3D - 1 ≤ 92 < 128`.
Structurally bounded by 64 set-bit clearings on `UInt64`. -/
private def completesAmongLoop (lo hi g candidates : UInt64) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if candidates == 0 then false else
      let lowest := candidates &&& (0-candidates)
      let a := lowest.log2
      let e := a+g
      let third := a+2*e
      let bit := if third < 64 then lo >>> third else hi >>> (third-64)
      if (lo >>> (a+e)) &&& bit &&& 1 != 0 then true
      else completesAmongLoop lo hi g (candidates ^^^ lowest) fuel

@[inline] private def completesAmong (lo hi g candidates : UInt64) : Bool :=
  completesAmongLoop lo hi g candidates 64

@[inline] private def completes (lo hi d g : UInt64) : Bool :=
  g ≤ d && completesAmong lo hi g (lo &&& lowMask (d-g+1))

private def leafForbidden (lo hi d : UInt64) (forbid0 : UInt64) : UInt64 := Id.run do
  let mut forbid := forbid0
  for i in [1:d.toNat + 1] do
    let g := i.toUInt64
    if completes lo hi d g then
      forbid := forbid ||| (1 <<< (g - 1))
  return forbid

private def covered (tbl : @& Checkpoints) (lo hi inherited score : UInt64) : Bool := Id.run do
  let forbid := leafForbidden lo hi tbl.d inherited
  let occ := lo &&& lowMask (2*tbl.d)
  let slot := bucket tbl.bytes tbl.slots occ forbid
  if slot ≥ tbl.slots.size then return false
  let pos := tbl.slots[slot]!
  return pos != 0 && read32 tbl.bytes (pos+12) ≥ score

-- Fast traversal using mutable Ref accumulators (handles >2^32 visits cleanly).
private def walkLoop (tbl : @& Checkpoints) (lo0 hi0 inh0 score0 : UInt64) (depth0 : Nat) : IO (Bool × Bool × UInt64 × UInt64) := do
  let visits ← IO.mkRef (0 : UInt64)
  let leaves ← IO.mkRef (0 : UInt64)
  let peakHit ← IO.mkRef false
  let rec go (lo hi inherited score : UInt64) : Nat → IO Bool
    | 0 => do
      if score > tbl.cap then return false
      visits.modify (· + 1)
      if score == tbl.cap then peakHit.set true
      if covered tbl lo hi inherited score then
        leaves.modify (· + 1)
        return true
      else return false
    | depth + 1 => do
      if score > tbl.cap then return false
      visits.modify (· + 1)
      if score == tbl.cap then peakHit.set true
      let mut g : UInt64 := 1
      let mut zeroCost : UInt64 := 0
      for _ in [:score.toNat] do
        if zeroCost ≥ score then return true
        let alreadyBlocked := g ≤ tbl.d && (inherited >>> (g-1)) &&& 1 != 0
        unless alreadyBlocked || completes lo hi tbl.d g do
          let nextLo := if g < 64 then (lo <<< g) ||| 1 else 1
          let nextHi := if g < 64 then (hi <<< g) ||| (lo >>> (64-g))
                        else if g < 128 then lo <<< (g-64) else 0
          let nextForbid := if g < tbl.d then inherited >>> g else 0
          let ok ← go nextLo nextHi nextForbid (score + tbl.q - zeroCost - tbl.p) depth
          if !ok then return false
        g := g + 1
        zeroCost := zeroCost + tbl.p
      return true
  let ok ← go lo0 hi0 inh0 score0 depth0
  return (ok, ← peakHit.get, ← visits.get, ← leaves.get)

private def requireIO (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def verify (path : System.FilePath) : IO Unit := do
  let b ← IO.FS.readBinFile path
  requireIO (b.size ≥ 36 && b.extract 0 8 == "AP4BLOCK".toUTF8) "invalid AP4BLOCK header"
  let d := read32 b 8
  let p := read32 b 12
  let q := read32 b 16
  let first := read32 b 20
  let stride := read32 b 24
  let cap := read32 b 28
  let n := (read32 b 32).toNat
  requireIO (1 ≤ d && d ≤ 31 && 1 ≤ p && p < q && q ≤ 10000 && first ≤ 128 &&
    1 ≤ stride && stride ≤ 64 && q-p ≤ cap && cap ≤ 100000) "invalid parameters"
  requireIO (b.size == 36+16*n) "incorrect payload length"
  let capacity := 2 ^ ((Nat.log2 (2*n))+1)
  let mut slots := Array.replicate capacity 0
  for r in [:n] do
    let pos := 36+16*r
    let occ := read64 b pos
    let forbid := read32 b (pos+8)
    let value := read32 b (pos+12)
    requireIO (occ &&& 1 == 1 && occ ≤ lowMask (2*d) && forbid ≤ lowMask d &&
      1 ≤ value && value ≤ cap) s!"invalid row {r}"
    let i := bucket b slots occ forbid
    requireIO (i < capacity && slots[i]! == 0) s!"duplicate checkpoint at row {r}"
    slots := slots.set! i pos
  let tbl := Checkpoints.mk b slots d p q cap
  let (ok0, ph0, v0, l0) ← walkLoop tbl 1 0 0 (q-p) first.toNat
  requireIO ok0 "root block fails"
  let mut totalV := v0
  let mut totalL := l0
  let mut peak := ph0
  for r in [:n] do
    let i := 36+16*r
    let (okr, phr, vr, lr) ← walkLoop tbl (read64 b i) 0 (read32 b (i+8)) (read32 b (i+12)) stride.toNat
    requireIO okr s!"block at row {r} fails"
    totalV := totalV + vr
    totalL := totalL + lr
    if phr then peak := true
  requireIO peak "cap never attained"
  IO.println s!"VERIFIED D={d} p={p} q={q} max={cap} checkpoints={n} checked={totalV} leaves={totalL}"

end AP4BlockReplay27

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: replay_blocks_27 certificate.ap4")
  AP4BlockReplay27.verify path
