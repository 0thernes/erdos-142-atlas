module

@[expose] public section

/-!
# World-Record 10-Row Binary Flag Table `(2, 2, 2, 2, 2)` at Residual Dimension `m = 4`

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`) Lean 4.36.0 kernel verification of a
5-block width-`(2, 2, 2, 2, 2)` binary flag table on `3,125` profiles (`1,379` directed edges,
residual dimension `m = 4`, prefix factor `31/32`):

1. Every selected edge has source rank `≤ 4` and valid 15-bit rise encoding (`0..14`).
2. Every lower-end profile `p < 3125` has out-degree `≤ 2`, all in a single changing block.
3. Every upper-end profile `q < 3125` has in-degree `≤ 2`, all in a single changing block
   (checked exhaustively via exact predecessor enumeration `falls q`).
4. For every profile `p < 3125` of rank `≤ 3`, the directed extension graph on 1-dimensional
   rises of `p` has zero directed triangles and all 2-cycles lie inside a single block.
5. Exact integer window mass `= 370,150,337,740,800`, certifying
     `η = (31/32) * (370,150,337,740,800 / 2^50) = 175,089,423,675 / 549,755,813,888 = 0.318485806338...`,
   strictly beating 8-row `(2,2,2,2)` (`21880668589 / 68719476736 = 0.318405634447...`) by
   `+0.0000801719` and Wu v4's 7-row optimum (`10661655 / 33554432 = 0.3177420795...`) by
   `+0.0007437268`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace CapSetWorldRecord.FlagTable22222

def maskChunk0 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 2 => 1
    | 3 => 1
    | 4 => 40
    | 6 => 256
    | 7 => 192
    | 8 => 8
    | 9 => 320
    | 11 => 1
    | 12 => 1
    | 13 => 384
    | 14 => 8
    | 16 => 256
    | 17 => 192
    | 18 => 8
    | 19 => 8
    | 20 => 3
    | 21 => 384
    | 22 => 192
    | 23 => 192
    | 24 => 320
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 64
    | 5 => 5
    | 6 => 8
    | 7 => 2560
    | 8 => 1536
    | 9 => 2560
    | 10 => 8
    | 11 => 1
    | 12 => 64
    | 13 => 64
    | 14 => 64
    | 15 => 5
    | 16 => 1
    | 17 => 64
    | 18 => 64
    | 19 => 1024
    | 20 => 64
    | 21 => 64
    | 22 => 3072
    | 23 => 64
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 48
    | 5 => 5
    | 6 => 1
    | 7 => 2560
    | 8 => 1
    | 9 => 8
    | 10 => 8
    | 11 => 64
    | 12 => 64
    | 13 => 64
    | 14 => 2560
    | 15 => 5
    | 16 => 64
    | 17 => 64
    | 18 => 64
    | 19 => 8
    | 20 => 64
    | 21 => 64
    | 22 => 64
    | 23 => 64
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 16
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 6
    | 6 => 3072
    | 7 => 8
    | 8 => 8
    | 9 => 2560
    | 10 => 8
    | 11 => 64
    | 12 => 1
    | 13 => 1
    | 14 => 64
    | 15 => 6
    | 16 => 64
    | 17 => 1
    | 18 => 1
    | 19 => 1024
    | 20 => 512
    | 21 => 2560
    | 22 => 64
    | 23 => 1536
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 6
    | 1 => 8
    | 2 => 8
    | 3 => 8
    | 4 => 40
    | 5 => 1536
    | 6 => 1536
    | 7 => 1536
    | 8 => 3072
    | 10 => 20480
    | 11 => 1536
    | 12 => 1536
    | 13 => 3072
    | 15 => 3072
    | 16 => 3072
    | 17 => 2560
    | 18 => 2560
    | 20 => 3072
    | _ => 0
  | _ => 0

def maskChunk1 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 2 => 24
    | 3 => 1
    | 4 => 24
    | 5 => 8
    | 6 => 8
    | 7 => 512
    | 8 => 384
    | 9 => 128
    | 10 => 8
    | 11 => 8
    | 12 => 64
    | 13 => 384
    | 14 => 8
    | 15 => 5
    | 16 => 192
    | 17 => 1
    | 18 => 1
    | 19 => 8
    | 20 => 6
    | 21 => 512
    | 22 => 384
    | 23 => 512
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 1
    | 2 => 32
    | 3 => 1
    | 4 => 48
    | 5 => 1
    | 6 => 512
    | 7 => 20480
    | 8 => 8
    | 10 => 5
    | 11 => 512
    | 12 => 8
    | 13 => 8
    | 15 => 8
    | 16 => 8
    | 17 => 8
    | 18 => 512
    | 20 => 64
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 1
    | 2 => 1
    | 3 => 32
    | 4 => 64
    | 5 => 24576
    | 6 => 24576
    | 7 => 512
    | 8 => 8
    | 10 => 3
    | 11 => 512
    | 13 => 8
    | 15 => 8
    | 16 => 1
    | 17 => 512
    | 18 => 1
    | 20 => 1
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 1
    | 2 => 1
    | 3 => 64
    | 4 => 48
    | 5 => 1
    | 6 => 20480
    | 7 => 512
    | 8 => 64
    | 10 => 3
    | 12 => 512
    | 13 => 64
    | 15 => 3
    | 16 => 64
    | 17 => 512
    | 18 => 24576
    | 20 => 64
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 48
    | 2 => 512
    | 3 => 20480
    | 5 => 512
    | 10 => 20480
    | _ => 0
  | _ => 0

def maskChunk2 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 40
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 8
    | 6 => 192
    | 7 => 8
    | 8 => 256
    | 9 => 8
    | 10 => 6
    | 11 => 192
    | 12 => 8
    | 13 => 256
    | 14 => 8
    | 15 => 8
    | 16 => 1
    | 17 => 192
    | 18 => 1
    | 19 => 128
    | 20 => 5
    | 21 => 192
    | 22 => 512
    | 23 => 512
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 2
    | 6 => 512
    | 7 => 20480
    | 8 => 512
    | 10 => 6
    | 11 => 512
    | 13 => 512
    | 15 => 512
    | 16 => 512
    | 17 => 64
    | 18 => 8
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 6
    | 6 => 512
    | 7 => 1
    | 8 => 1
    | 10 => 6
    | 11 => 512
    | 12 => 1
    | 13 => 1
    | 15 => 512
    | 16 => 512
    | 17 => 8
    | 18 => 8
    | 20 => 512
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 1
    | 2 => 1
    | 3 => 64
    | 4 => 24
    | 5 => 2
    | 6 => 8
    | 7 => 512
    | 10 => 3
    | 12 => 512
    | 13 => 24576
    | 15 => 6
    | 16 => 8
    | 17 => 8
    | 18 => 64
    | 20 => 20480
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 16
    | 2 => 512
    | 5 => 512
    | 10 => 512
    | _ => 0
  | _ => 0

def maskChunk3 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 6
    | 6 => 192
    | 7 => 256
    | 8 => 8
    | 9 => 128
    | 10 => 3
    | 11 => 192
    | 12 => 256
    | 13 => 8
    | 14 => 8
    | 15 => 6
    | 16 => 1
    | 17 => 1
    | 18 => 384
    | 19 => 8
    | 20 => 3
    | 21 => 512
    | 22 => 512
    | 23 => 192
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 4 => 48
    | 5 => 4
    | 6 => 8
    | 7 => 64
    | 8 => 512
    | 10 => 6
    | 11 => 8
    | 12 => 64
    | 13 => 512
    | 15 => 512
    | 16 => 512
    | 18 => 512
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 64
    | 6 => 8
    | 7 => 8
    | 8 => 512
    | 10 => 6
    | 11 => 8
    | 12 => 8
    | 15 => 512
    | 16 => 1
    | 17 => 1
    | 18 => 512
    | 20 => 512
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 1
    | 2 => 32
    | 3 => 1
    | 4 => 48
    | 5 => 4
    | 6 => 64
    | 7 => 8
    | 8 => 20480
    | 10 => 5
    | 11 => 64
    | 12 => 8
    | 13 => 8
    | 15 => 8
    | 17 => 512
    | 18 => 8
    | 20 => 20480
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 5
    | 1 => 20480
    | 5 => 20480
    | 10 => 20480
    | 15 => 512
    | _ => 0
  | _ => 0

def maskChunk4 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 2 => 48
    | 3 => 1
    | 4 => 48
    | 5 => 5
    | 6 => 1
    | 7 => 64
    | 8 => 256
    | 10 => 8
    | 13 => 20480
    | 15 => 8
    | 16 => 20480
    | 17 => 20480
    | 18 => 20480
    | 20 => 320
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 6
    | 1 => 64
    | 2 => 1
    | 3 => 64
    | 10 => 2
    | 15 => 2
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 6
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 5 => 12288
    | 15 => 20480
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 3
    | 1 => 1
    | 3 => 1
    | 10 => 5
    | 15 => 5
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 20480
    | _ => 0
  | _ => 0

def maskChunk5 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 3 => 1
    | 4 => 40
    | 5 => 5
    | 6 => 256
    | 7 => 192
    | 8 => 8
    | 9 => 320
    | 10 => 5
    | 11 => 1
    | 12 => 1
    | 13 => 384
    | 14 => 8
    | 15 => 6
    | 16 => 256
    | 17 => 192
    | 18 => 8
    | 19 => 8
    | 20 => 3
    | 21 => 384
    | 22 => 192
    | 23 => 192
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 64
    | 5 => 5
    | 6 => 8
    | 7 => 2048
    | 8 => 1536
    | 10 => 1536
    | 11 => 1
    | 12 => 64
    | 13 => 64
    | 15 => 5
    | 16 => 1
    | 17 => 64
    | 18 => 64
    | 20 => 64
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 48
    | 5 => 5
    | 6 => 1
    | 7 => 2560
    | 8 => 1
    | 10 => 1536
    | 11 => 64
    | 12 => 64
    | 13 => 64
    | 15 => 5
    | 16 => 64
    | 17 => 64
    | 18 => 64
    | 20 => 64
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 16
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 6
    | 6 => 3072
    | 7 => 8
    | 8 => 8
    | 10 => 8
    | 11 => 64
    | 12 => 1
    | 13 => 1
    | 15 => 6
    | 16 => 64
    | 17 => 1
    | 18 => 1
    | 20 => 512
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 6
    | 1 => 8
    | 2 => 8
    | 3 => 8
    | 15 => 3072
    | _ => 0
  | _ => 0

def maskChunk6 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 24
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 8
    | 6 => 8
    | 7 => 256
    | 8 => 384
    | 10 => 8
    | 11 => 8
    | 12 => 320
    | 13 => 384
    | 15 => 6
    | 16 => 192
    | 17 => 1
    | 18 => 1
    | 20 => 6
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 64
    | 3 => 1
    | 5 => 1
    | 10 => 5
    | 15 => 8
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 1
    | 3 => 32
    | 5 => 4096
    | 10 => 3
    | 15 => 8
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 64
    | 3 => 512
    | 5 => 64
    | 10 => 1
    | 15 => 3
    | _ => 0
  | _ => 0

def maskChunk7 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 48
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 6
    | 6 => 192
    | 7 => 8
    | 8 => 256
    | 10 => 8
    | 11 => 192
    | 12 => 8
    | 13 => 256
    | 15 => 8
    | 16 => 1
    | 17 => 384
    | 18 => 1
    | 20 => 5
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 5
    | 1 => 32
    | 2 => 64
    | 3 => 1
    | 5 => 64
    | 10 => 6
    | 15 => 512
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 5
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 5 => 6
    | 10 => 6
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 6
    | 1 => 1
    | 2 => 1
    | 3 => 32
    | 5 => 2
    | 10 => 3
    | 15 => 512
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 1
    | _ => 0
  | _ => 0

def maskChunk8 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 48
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 6
    | 6 => 192
    | 7 => 256
    | 8 => 8
    | 10 => 8
    | 11 => 192
    | 12 => 256
    | 13 => 8
    | 15 => 8
    | 16 => 1
    | 17 => 1
    | 18 => 256
    | 20 => 3
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 6
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 5 => 4
    | 10 => 4
    | 15 => 512
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 6
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 10 => 6
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 6
    | 1 => 1
    | 2 => 32
    | 3 => 1
    | 5 => 512
    | 10 => 512
    | 15 => 512
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 6
    | _ => 0
  | _ => 0

def maskChunk9 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 0 => 5
    | 1 => 320
    | 2 => 24
    | 3 => 192
    | 5 => 5
    | 10 => 1
    | 15 => 8
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 2
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 3
    | _ => 0
  | _ => 0

def maskChunk10 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 2 => 1
    | 3 => 1
    | 4 => 40
    | 6 => 256
    | 7 => 192
    | 8 => 8
    | 9 => 320
    | 11 => 1
    | 12 => 1
    | 13 => 384
    | 14 => 8
    | 16 => 256
    | 17 => 192
    | 18 => 8
    | 19 => 8
    | 20 => 3
    | 21 => 384
    | 22 => 192
    | 23 => 192
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 64
    | 5 => 5
    | 6 => 8
    | 7 => 2560
    | 8 => 1536
    | 10 => 8
    | 11 => 1
    | 12 => 64
    | 13 => 64
    | 15 => 5
    | 16 => 1
    | 17 => 64
    | 18 => 64
    | 20 => 64
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 48
    | 5 => 5
    | 6 => 1
    | 7 => 2560
    | 8 => 1
    | 10 => 8
    | 11 => 64
    | 12 => 64
    | 13 => 64
    | 15 => 5
    | 16 => 64
    | 17 => 64
    | 18 => 64
    | 20 => 64
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 16
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 6
    | 6 => 3072
    | 7 => 8
    | 8 => 8
    | 10 => 8
    | 11 => 64
    | 12 => 1
    | 13 => 1
    | 15 => 6
    | 16 => 64
    | 17 => 1
    | 18 => 1
    | 20 => 512
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 6
    | 1 => 8
    | 2 => 8
    | 3 => 8
    | 5 => 1536
    | 10 => 4096
    | 15 => 3072
    | _ => 0
  | _ => 0

def maskChunk11 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 2 => 24
    | 3 => 1
    | 4 => 24
    | 5 => 8
    | 6 => 8
    | 7 => 512
    | 8 => 384
    | 10 => 8
    | 11 => 8
    | 12 => 64
    | 13 => 384
    | 15 => 5
    | 16 => 192
    | 17 => 1
    | 18 => 1
    | 20 => 6
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 1
    | 2 => 32
    | 3 => 1
    | 5 => 1
    | 10 => 5
    | 15 => 8
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 1
    | 2 => 1
    | 3 => 32
    | 5 => 4096
    | 10 => 3
    | 15 => 8
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 1
    | 2 => 1
    | 3 => 64
    | 5 => 1
    | 10 => 3
    | 15 => 3
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 48
    | _ => 0
  | _ => 0

def maskChunk12 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 40
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 8
    | 6 => 192
    | 7 => 8
    | 8 => 256
    | 10 => 6
    | 11 => 192
    | 12 => 8
    | 15 => 8
    | 16 => 1
    | 17 => 192
    | 18 => 1
    | 20 => 5
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 5 => 2
    | 10 => 6
    | 15 => 512
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 5 => 6
    | 10 => 6
    | 15 => 512
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 1
    | 2 => 1
    | 3 => 64
    | 5 => 2
    | 10 => 3
    | 15 => 6
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 16
    | _ => 0
  | _ => 0

def maskChunk13 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 2 => 384
    | 3 => 1
    | 4 => 24
    | 5 => 6
    | 6 => 192
    | 7 => 256
    | 8 => 8
    | 10 => 3
    | 11 => 192
    | 12 => 256
    | 13 => 8
    | 15 => 6
    | 16 => 1
    | 17 => 1
    | 18 => 384
    | 20 => 3
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 5 => 4
    | 10 => 6
    | 15 => 512
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 5 => 64
    | 10 => 6
    | 15 => 512
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 1
    | 2 => 32
    | 3 => 1
    | 5 => 4
    | 10 => 5
    | 15 => 8
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 5
    | _ => 0
  | _ => 0

def maskChunk14 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 2 => 48
    | 3 => 1
    | 5 => 5
    | 10 => 8
    | 15 => 8
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 6
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 6
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 3
    | _ => 0
  | _ => 0

def maskChunk15 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 3 => 1
    | 4 => 40
    | 5 => 5
    | 6 => 256
    | 7 => 192
    | 8 => 8
    | 9 => 320
    | 10 => 5
    | 11 => 1
    | 12 => 1
    | 13 => 384
    | 14 => 8
    | 15 => 6
    | 16 => 256
    | 17 => 192
    | 18 => 8
    | 19 => 8
    | 20 => 3
    | 21 => 384
    | 22 => 192
    | 23 => 192
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 64
    | 5 => 5
    | 6 => 8
    | 7 => 2048
    | 8 => 1536
    | 10 => 1536
    | 11 => 1
    | 12 => 64
    | 13 => 64
    | 15 => 5
    | 16 => 1
    | 17 => 64
    | 18 => 64
    | 20 => 64
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 48
    | 5 => 5
    | 6 => 1
    | 7 => 2560
    | 8 => 1
    | 10 => 1536
    | 11 => 64
    | 12 => 64
    | 13 => 64
    | 15 => 5
    | 16 => 64
    | 17 => 64
    | 18 => 64
    | 20 => 64
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 16
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 6
    | 6 => 3072
    | 7 => 8
    | 8 => 8
    | 10 => 8
    | 11 => 64
    | 12 => 1
    | 13 => 1
    | 15 => 6
    | 16 => 64
    | 17 => 1
    | 18 => 1
    | 20 => 512
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 6
    | 1 => 8
    | 2 => 8
    | 3 => 8
    | 10 => 4096
    | 15 => 3072
    | _ => 0
  | _ => 0

def maskChunk16 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 24
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 8
    | 6 => 8
    | 7 => 256
    | 8 => 384
    | 10 => 8
    | 11 => 8
    | 12 => 320
    | 13 => 384
    | 15 => 6
    | 16 => 192
    | 17 => 1
    | 18 => 1
    | 20 => 6
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 64
    | 3 => 1
    | 5 => 1
    | 10 => 5
    | 15 => 8
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 1
    | 3 => 32
    | 5 => 64
    | 10 => 3
    | 15 => 8
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 64
    | 3 => 512
    | 5 => 64
    | 10 => 1
    | 15 => 3
    | _ => 0
  | _ => 0

def maskChunk17 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 48
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 6
    | 6 => 192
    | 7 => 8
    | 8 => 256
    | 10 => 8
    | 11 => 192
    | 12 => 8
    | 15 => 8
    | 16 => 1
    | 17 => 384
    | 18 => 1
    | 20 => 5
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 5
    | 1 => 32
    | 2 => 64
    | 3 => 1
    | 5 => 64
    | 10 => 6
    | 15 => 512
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 5
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 5 => 6
    | 10 => 6
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 6
    | 1 => 1
    | 2 => 1
    | 3 => 32
    | 5 => 2
    | 10 => 3
    | 15 => 512
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 1
    | _ => 0
  | _ => 0

def maskChunk18 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 48
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 6
    | 6 => 192
    | 7 => 256
    | 8 => 8
    | 10 => 8
    | 11 => 192
    | 12 => 256
    | 13 => 8
    | 15 => 8
    | 16 => 1
    | 17 => 1
    | 18 => 256
    | 20 => 3
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 6
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 5 => 4
    | 10 => 4
    | 15 => 512
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 6
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 10 => 6
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 6
    | 1 => 1
    | 2 => 32
    | 3 => 1
    | 5 => 512
    | 10 => 512
    | 15 => 512
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 6
    | _ => 0
  | _ => 0

def maskChunk19 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 0 => 5
    | 1 => 320
    | 2 => 24
    | 3 => 192
    | 5 => 5
    | 10 => 1
    | 15 => 8
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 2
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 3
    | _ => 0
  | _ => 0

def maskChunk20 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 1
    | 3 => 1
    | 4 => 40
    | 5 => 5
    | 6 => 256
    | 7 => 192
    | 8 => 8
    | 10 => 5
    | 11 => 1
    | 12 => 1
    | 13 => 384
    | 15 => 6
    | 16 => 256
    | 17 => 192
    | 18 => 8
    | 20 => 3
    | _ => 0
  | 1 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 5 => 5
    | 10 => 1536
    | 15 => 5
    | _ => 0
  | 2 => match k % 25 with
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 5 => 5
    | 10 => 1536
    | 15 => 5
    | _ => 0
  | 3 => match k % 25 with
    | 1 => 16
    | 2 => 1
    | 3 => 1
    | 5 => 6
    | 10 => 8
    | 15 => 6
    | _ => 0
  | 4 => match k % 25 with
    | 0 => 6
    | _ => 0
  | _ => 0

def maskChunk21 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 24
    | 2 => 1
    | 3 => 1
    | 5 => 8
    | 10 => 8
    | 15 => 6
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 5
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 5
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 5
    | _ => 0
  | _ => 0

def maskChunk22 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 48
    | 2 => 1
    | 3 => 1
    | 5 => 6
    | 10 => 8
    | 15 => 8
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 5
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 5
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 6
    | _ => 0
  | _ => 0

def maskChunk23 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 1 => 48
    | 2 => 1
    | 3 => 1
    | 5 => 6
    | 10 => 8
    | 15 => 8
    | _ => 0
  | 1 => match k % 25 with
    | 0 => 6
    | _ => 0
  | 2 => match k % 25 with
    | 0 => 6
    | _ => 0
  | 3 => match k % 25 with
    | 0 => 6
    | _ => 0
  | _ => 0

def maskChunk24 (k : Nat) : Nat :=
  match k / 25 with
  | 0 => match k % 25 with
    | 0 => 5
    | _ => 0
  | _ => 0

def maskAt (idx : Nat) : Nat :=
  match idx / 125 with
  | 0 => maskChunk0 (idx % 125)
  | 1 => maskChunk1 (idx % 125)
  | 2 => maskChunk2 (idx % 125)
  | 3 => maskChunk3 (idx % 125)
  | 4 => maskChunk4 (idx % 125)
  | 5 => maskChunk5 (idx % 125)
  | 6 => maskChunk6 (idx % 125)
  | 7 => maskChunk7 (idx % 125)
  | 8 => maskChunk8 (idx % 125)
  | 9 => maskChunk9 (idx % 125)
  | 10 => maskChunk10 (idx % 125)
  | 11 => maskChunk11 (idx % 125)
  | 12 => maskChunk12 (idx % 125)
  | 13 => maskChunk13 (idx % 125)
  | 14 => maskChunk14 (idx % 125)
  | 15 => maskChunk15 (idx % 125)
  | 16 => maskChunk16 (idx % 125)
  | 17 => maskChunk17 (idx % 125)
  | 18 => maskChunk18 (idx % 125)
  | 19 => maskChunk19 (idx % 125)
  | 20 => maskChunk20 (idx % 125)
  | 21 => maskChunk21 (idx % 125)
  | 22 => maskChunk22 (idx % 125)
  | 23 => maskChunk23 (idx % 125)
  | 24 => maskChunk24 (idx % 125)
  | _ => 0

def dsize : Nat → Nat
  | 0 => 0 | 4 => 2 | _ => 1

def radix : Nat → Nat
  | 0 => 1 | 1 => 5 | 2 => 25 | 3 => 125 | _ => 625

def getDig (t j : Nat) : Nat := (t / radix j) % 5
def setDig (t j v : Nat) : Nat := t - getDig t j * radix j + v * radix j

def rank (t : Nat) : Nat :=
  dsize (getDig t 0) + dsize (getDig t 1) + dsize (getDig t 2) +
  dsize (getDig t 3) + dsize (getDig t 4)

def freeAfter (t j : Nat) : Nat :=
  (if j < 1 then 2 - dsize (getDig t 1) else 0) +
  (if j < 2 then 2 - dsize (getDig t 2) else 0) +
  (if j < 3 then 2 - dsize (getDig t 3) else 0) +
  (if j < 4 then 2 - dsize (getDig t 4) else 0)

def shear (t : Nat) : Nat :=
  dsize (getDig t 0) * freeAfter t 0 +
  dsize (getDig t 1) * freeAfter t 1 +
  dsize (getDig t 2) * freeAfter t 2 +
  dsize (getDig t 3) * freeAfter t 3

/-- Number of ordered linearly independent `r`-tuples in `F_2^4`: `prod_{i=0}^{r-1} (16 - 2^i)`. -/
def spanWays : Nat → Nat
  | 0 => 1 | 1 => 15 | 2 => 210 | 3 => 2520 | 4 => 20160 | _ => 0

def riseChoices (d : Nat) : List Nat :=
  if d == 4 then [] else if d != 0 then [4] else [1, 2, 3]

def fallChoices (d : Nat) : List Nat :=
  if d == 0 then [] else if d == 4 then [1, 2, 3] else [0]

def mapChoices (sb j t : Nat) : Nat → List Nat → List (Nat × Nat × Nat)
  | _, [] => []
  | off, v :: vs => (sb + off, j, setDig t j v) :: mapChoices sb j t (off + 1) vs

def rises (t : Nat) : List (Nat × Nat × Nat) :=
  ([0, 1, 2, 3, 4] : List Nat).foldr (fun j acc =>
    mapChoices (3 * j) j t 0 (riseChoices (getDig t j)) ++ acc) []

def falls (q : Nat) : List (Nat × Nat) :=
  ([0, 1, 2, 3, 4] : List Nat).foldr (fun j acc =>
    (fallChoices (getDig q j)).map (fun v => (j, setDig q j v)) ++ acc) []

def hasBit (m b : Nat) : Bool := ((m >>> b) &&& 1) == 1

/-- O(1) direct bit check for edge `(p, j) → rise(p, j, v)` with ZERO list allocation! -/
def hasRise (p j v : Nat) : Bool :=
  let m := maskAt p
  if m == 0 then false
  else
    let d := getDig p j
    let b := if d == 0 then 3 * j + (v - 1) else 3 * j
    hasBit m b

/-- Pure structural recursion over `0..3124` (chunked as `125 × 25` to keep stack depth ≤ 125). -/
def fold3125 {α : Type} (f : α → Nat → α) (init : α) : α :=
  let rec goHi (rem hi : Nat) (acc : α) : α :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let rec goLo (remL lo : Nat) (a : α) : α :=
        match remL with
        | 0 => a
        | rl + 1 => goLo rl (lo + 1) (f a (hi * 25 + lo))
      goHi r (hi + 1) (goLo 25 0 acc)
  goHi 125 0 init

def all3125 (p : Nat → Bool) : Bool :=
  let rec goHi (rem hi : Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let rec goLo (remL lo : Nat) : Bool :=
        match remL with
        | 0 => true
        | rl + 1 => if p (hi * 25 + lo) then goLo rl (lo + 1) else false
      if goLo 25 0 then goHi r (hi + 1) else false
  goHi 125 0

def checkForward : Nat × Nat × Bool :=
  fold3125 (fun (cnt, mass, ok) t =>
    let m := maskAt t
    if m == 0 then (cnt, mass, ok)
    else
      let r := rank t
      let sh := shear t
      let sw := spanWays r
      let sel := (rises t).filter (fun (b, _, _) => hasBit m b)
      let usedMask := sel.foldl (fun acc (b, _, _) => acc + (1 <<< b)) 0
      let validBits := usedMask == m
      let validRank := r <= 4
      let validDeg := sel.length <= 2
      let validBlk := match sel with
        | [] => true
        | (_, j0, _) :: rest => rest.all (fun (_, j, _) => j == j0)
      let addMass := sel.foldl (fun acc (_, j, _) =>
        acc + ((1 <<< (sh + r + freeAfter t j)) * sw)) 0
      (cnt + sel.length, mass + addMass, ok && validBits && validRank && validDeg && validBlk)
  ) (0, 0, true)

def checkReverse : Bool :=
  all3125 (fun q =>
    if rank q > 5 then true
    else
      let inBlks := (falls q).filterMap (fun (j, p) =>
        if hasRise p j (getDig q j) then some j else none)
      inBlks.length <= 2 && match inBlks with
        | [] => true
        | j0 :: rest => rest.all (fun j => j == j0))

def joinExt (x y : Nat) (ix iy : Nat) : Nat :=
  if ix == iy then setDig x iy 4
  else setDig x iy (getDig y iy)

def checkGraph : Bool :=
  all3125 (fun p =>
    if rank p > 3 then true
    else
      let nxt := (rises p).map (fun (_, j, x) => (x, j))
      let arc (x ix y iy : Nat) : Bool :=
        x != y && hasRise x iy (if ix == iy then 4 else getDig y iy)
      let ok2 := nxt.all (fun (x, ix) =>
        nxt.all (fun (y, iy) =>
          !(arc x ix y iy && arc y iy x ix) || ix == iy))
      let ok3 := nxt.all (fun (x, ix) =>
        nxt.all (fun (y, iy) =>
          if arc x ix y iy then
            nxt.all (fun (z, iz) =>
              !(arc y iy z iz && arc z iz x ix))
          else true))
      ok2 && ok3)

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem forward_valid : checkForward = (1379, 370150337740800, true) := by decide +kernel

theorem reverse_valid : checkReverse = true := by decide +kernel

theorem graph_valid : checkGraph = true := by decide +kernel

/-- Exact rational identity: `η = (31/32) * (370150337740800 / 2^50) = 175089423675 / 549755813888`. -/
theorem eta_exact_eq :
    31 * 370150337740800 * 549755813888 = 175089423675 * (32 * (2 ^ 50)) := by decide +kernel

/-- Strictly beats 8-row `(2,2,2,2)` (`21880668589 / 68719476736`) and Wu v4 (`10661655 / 33554432`). -/
theorem eta_beats_prior :
    175089423675 * 68719476736 > 21880668589 * 549755813888 ∧
    175089423675 * 33554432 > 10661655 * 549755813888 := by decide +kernel

end CapSetWorldRecord.FlagTable22222
