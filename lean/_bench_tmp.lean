
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
def popTable : Nat := 95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224
def popByte (b : Nat) : Nat := (popTable >>> (4 * b)) &&& 15
def pop64 (m : Nat) : Nat :=
  popByte (m &&& 255) + popByte ((m >>> 8) &&& 255) +
  popByte ((m >>> 16) &&& 255) + popByte ((m >>> 24) &&& 255) +
  popByte ((m >>> 32) &&& 255) + popByte ((m >>> 40) &&& 255) +
  popByte ((m >>> 48) &&& 255) + popByte ((m >>> 56) &&& 255)

def msb64 (m : Nat) : Nat :=
  let r0 := if m >>> 32 != 0 then 32 else 0
  let m0 := if m >>> 32 != 0 then m >>> 32 else m
  let r1 := if m0 >>> 16 != 0 then r0 + 16 else r0
  let m1 := if m0 >>> 16 != 0 then m0 >>> 16 else m0
  let r2 := if m1 >>> 8 != 0 then r1 + 8 else r1
  let m2 := if m1 >>> 8 != 0 then m1 >>> 8 else m1
  let r3 := if m2 >>> 4 != 0 then r2 + 4 else r2
  let m3 := if m2 >>> 4 != 0 then m2 >>> 4 else m2
  let r4 := if m3 >>> 2 != 0 then r3 + 2 else r3
  let m4 := if m3 >>> 2 != 0 then m3 >>> 2 else m3
  if m4 >>> 1 != 0 then r4 + 1 else r4

def lsb64 (m : Nat) : Nat :=
  let r0 := if m &&& 0xFFFFFFFF == 0 then 32 else 0
  let m0 := if m &&& 0xFFFFFFFF == 0 then m >>> 32 else m
  let r1 := if m0 &&& 0xFFFF == 0 then r0 + 16 else r0
  let m1 := if m0 &&& 0xFFFF == 0 then m0 >>> 16 else m0
  let r2 := if m1 &&& 0xFF == 0 then r1 + 8 else r1
  let m2 := if m1 &&& 0xFF == 0 then m1 >>> 8 else m1
  let r3 := if m2 &&& 0xF == 0 then r2 + 4 else r2
  let m3 := if m2 &&& 0xF == 0 then m2 >>> 4 else m2
  let r4 := if m3 &&& 0x3 == 0 then r3 + 2 else r3
  let m4 := if m3 &&& 0x3 == 0 then m3 >>> 2 else m3
  if m4 &&& 0x1 == 0 then r4 + 1 else r4

def capAt (capsPacked sp : Nat) : Nat := (capsPacked >>> (6 * sp)) &&& 63

def evenMask64 : Nat := 0x5555555555555555
def oddMask64  : Nat := 0xAAAAAAAAAAAAAAAA

def parityCap64 (capsPacked avail : Nat) : Nat :=
  let mE := avail &&& evenMask64
  let mO := avail &&& oddMask64
  let cE := if mE == 0 then 0 else
    let pE := pop64 mE
    let sE := capAt capsPacked ((msb64 mE - lsb64 mE) / 2 + 1)
    if sE < pE then sE else pE
  let cO := if mO == 0 then 0 else
    let pO := pop64 mO
    let sO := capAt capsPacked ((msb64 mO - lsb64 mO) / 2 + 1)
    if sO < pO then sO else pO
  cE + cO

def noExtBit3 (N capsPacked half leftMask : Nat) : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | _, _, _, 0, _, _ => false
  | _, 0, _, _ + 1, _, _ => true
  | pos, rem + 1, leftNeed, need, avail, revChosen =>
    if avail == 0 then true
    else if capAt capsPacked (rem + 1) < need then true
    else if (avail >>> pos) &&& 1 == 0 then
      noExtBit3 N capsPacked half leftMask (pos + 1) rem leftNeed need avail revChosen
    else if leftNeed > 0 && (pos >= half || capAt capsPacked (half - pos) < leftNeed || pop64 (avail &&& leftMask) < leftNeed) then true
    else if pop64 avail < need then true
    else if capAt capsPacked (msb64 avail - pos + 1) < need then true
    else if parityCap64 capsPacked avail < need then true
    else
      let availRest := avail ^^^ (1 <<< pos)
      let forb := if 2 * pos + 1 >= N then revChosen <<< (2 * pos + 1 - N) else revChosen >>> (N - 1 - 2 * pos)
      let availInc := availRest ^^^ (availRest &&& forb)
      let revInc := revChosen ||| (1 <<< (N - 1 - pos))
      let lnInc := if pos < half && leftNeed > 0 then leftNeed - 1 else leftNeed
      noExtBit3 N capsPacked half leftMask (pos + 1) rem lnInc (need - 1) availInc revInc &&
      noExtBit3 N capsPacked half leftMask (pos + 1) rem leftNeed need availRest revChosen

theorem test_pos_57 : noExtBit3 57 513221508950839026009050635505652036105839150110388109974243469871485820640724949383701509418759330734144 29 536870911 0 57 10 19 144115188075855871 0 = true := by decide
