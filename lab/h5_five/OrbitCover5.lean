-- SPDX-License-Identifier: Apache-2.0
import OrbitCover5Data

/-!
# OrbitCover5: Complete Pure-Kernel AGL(2,5) Orbit-Cover Certificate for AG(3,5) = 70 (F-HOL-01)

Proves completely inside standalone zero-Mathlib Lean 4.35.0 (zero `sorry`,
zero `native_decide`, zero `bv_decide`, strictly standard axioms):

1. `every_blocker9_in_6_orbits`: Every 9-point line blocker in `AG(2,5)` is
   `AGL(2,5)`-equivalent to one of exactly 6 canonical orbit representatives
   (`{1082431, 1082463, 1082617, 1082803, 1083709, 1084047}`).
2. `every_blocker9_translates_to_S1135`: Every 9-point line blocker in `AG(2,5)`
   translates into the exact 1,135-element translation-canonical list `sCanonAt`.
3. `every_pair9_in_2759_orbits` (closes `F-HOL-01`): Every ordered pair `(A, B)`
   of 9-point line blockers in `AG(2,5)` maps under the horizontal symmetry group
   `GL(2,5) × (F_5^2)^2` (matching `AffineRealization.horizSym` and `search.cpp`)
   into the exact 2,759-pair canonical table `OrbitCover5Data.pairAt`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

set_option autoImplicit false

namespace OrbitCover5
open OrbitCover5Data

/-! ## Section 1: Fast O(1) Bitmask Primitives on AG(2,5) = Fin 5 × Fin 5 -/

def pow2 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288
  | 20 => 1048576 | 21 => 2097152 | 22 => 4194304 | 23 => 8388608 | 24 => 16777216
  | _ => 0

def pow2_5 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | _ => 0

def pop5 (r : Nat) : Nat :=
  r % 2 + (r / 2) % 2 + (r / 4) % 2 + (r / 8) % 2 + (r / 16) % 2

/-- Bit `(x, y)` of a 25-bit mask `m` (`x, y < 5`). -/
def hasPt (m x y : Nat) : Bool :=
  (m >>> (x + 5 * y)) % 2 == 1

def rowOf (m y : Nat) : Nat :=
  match y with
  | 0 => m % 32
  | 1 => (m / 32) % 32
  | 2 => (m / 1024) % 32
  | 3 => (m / 32768) % 32
  | 4 => (m / 1048576) % 32
  | _ => 0

def bit5 (r x : Nat) : Bool :=
  (r >>> x) % 2 == 1

def pop25 (m : Nat) : Nat :=
  pop5 (rowOf m 0) + pop5 (rowOf m 1) + pop5 (rowOf m 2) + pop5 (rowOf m 3) + pop5 (rowOf m 4)

def packRows (r0 r1 r2 r3 r4 : Nat) : Nat :=
  r0 + 32 * r1 + 1024 * r2 + 32768 * r3 + 1048576 * r4

/-- Point-level incidence with the 30 lines of AG(2,5):
    Lines `0..4`: horizontal `y = b`
    Lines `5..24`: sloped `y = m*x + b` (`m ∈ 1..4`, `b ∈ 0..4`)
    Lines `25..29`: vertical `x = c` (`c ∈ 0..4`) -/
def hitsLine (m : Nat) (slope intercept : Nat) : Bool :=
  if slope < 5 then
    hasPt m 0 intercept ||
    hasPt m 1 ((slope + intercept) % 5) ||
    hasPt m 2 ((2 * slope + intercept) % 5) ||
    hasPt m 3 ((3 * slope + intercept) % 5) ||
    hasPt m 4 ((4 * slope + intercept) % 5)
  else
    hasPt m intercept 0 || hasPt m intercept 1 ||
    hasPt m intercept 2 || hasPt m intercept 3 || hasPt m intercept 4

def blocks25 (m : Nat) : Bool :=
  hitsLine m 0 0 && hitsLine m 0 1 && hitsLine m 0 2 && hitsLine m 0 3 && hitsLine m 0 4 &&
  hitsLine m 1 0 && hitsLine m 1 1 && hitsLine m 1 2 && hitsLine m 1 3 && hitsLine m 1 4 &&
  hitsLine m 2 0 && hitsLine m 2 1 && hitsLine m 2 2 && hitsLine m 2 3 && hitsLine m 2 4 &&
  hitsLine m 3 0 && hitsLine m 3 1 && hitsLine m 3 2 && hitsLine m 3 3 && hitsLine m 3 4 &&
  hitsLine m 4 0 && hitsLine m 4 1 && hitsLine m 4 2 && hitsLine m 4 3 && hitsLine m 4 4 &&
  hitsLine m 5 0 && hitsLine m 5 1 && hitsLine m 5 2 && hitsLine m 5 3 && hitsLine m 5 4

/-- A valid 9-point line blocker in AG(2,5). -/
def IsBlocker9 (m : Nat) : Prop :=
  m < 33554432 ∧ pop25 m = 9 ∧ blocks25 m = true

/-! ## Section 2: AGL(2,5) Group Action and Algebraic Laws -/

structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq

def Mat2.valid (g : Mat2) : Bool :=
  g.a < 5 && g.b < 5 && g.c < 5 && g.d < 5 && ((g.a * g.d + 4 * (g.b * g.c)) % 5 != 0)

def decodeGL (code : Nat) : Mat2 :=
  ⟨code % 5, (code / 5) % 5, (code / 25) % 5, (code / 125) % 5⟩

def glMat (idx : Nat) : Mat2 := decodeGL (glCodeAt idx)

def inv5 : Nat → Nat
  | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0

def Mat2.det (g : Mat2) : Nat := (g.a * g.d + 4 * (g.b * g.c)) % 5

def Mat2.inv (g : Mat2) : Mat2 :=
  let iv := inv5 g.det
  ⟨(iv * g.d) % 5, (iv * (5 - g.b % 5)) % 5, (iv * (5 - g.c % 5)) % 5, (iv * g.a) % 5⟩

def Mat2.mul (g h : Mat2) : Mat2 :=
  ⟨(g.a * h.a + g.b * h.c) % 5, (g.a * h.b + g.b * h.d) % 5,
   (g.c * h.a + g.d * h.c) % 5, (g.c * h.b + g.d * h.d) % 5⟩

def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

structure Vec2 where
  x : Nat
  y : Nat
deriving DecidableEq

def Vec2.valid (t : Vec2) : Bool := t.x < 5 && t.y < 5

def decodeTr (idx : Nat) : Vec2 := ⟨idx / 5, idx % 5⟩

def applyPt (g : Mat2) (t : Vec2) (x y : Nat) : Nat × Nat :=
  ((g.a * x + g.b * y + t.x) % 5, (g.c * x + g.d * y + t.y) % 5)

def applyAGLRow (ia ib ic id tx ty m y base : Nat) : Nat :=
  let sy := (y + ty) % 5
  let s0 := tx % 5;       let b0 := if hasPt m ((ia * s0 + ib * sy) % 5) ((ic * s0 + id * sy) % 5) then base else 0
  let s1 := (1 + tx) % 5; let b1 := if hasPt m ((ia * s1 + ib * sy) % 5) ((ic * s1 + id * sy) % 5) then 2 * base else 0
  let s2 := (2 + tx) % 5; let b2 := if hasPt m ((ia * s2 + ib * sy) % 5) ((ic * s2 + id * sy) % 5) then 4 * base else 0
  let s3 := (3 + tx) % 5; let b3 := if hasPt m ((ia * s3 + ib * sy) % 5) ((ic * s3 + id * sy) % 5) then 8 * base else 0
  let s4 := (4 + tx) % 5; let b4 := if hasPt m ((ia * s4 + ib * sy) % 5) ((ic * s4 + id * sy) % 5) then 16 * base else 0
  b0 + b1 + b2 + b3 + b4

/-- Fast forward application of `(g, t) ∈ AGL(2,5)` to a 25-bit mask `m`.
    Forces `g.inv` ONCE via constructor matching so kernel reduction never repeats `Mat2.inv`. -/
def applyAGL (g : Mat2) (t : Vec2) (m : Nat) : Nat :=
  match g.inv with
  | ⟨ia, ib, ic, id⟩ =>
    let tx := (5 - t.x % 5) % 5
    let ty := (5 - t.y % 5) % 5
    applyAGLRow ia ib ic id tx ty m 0 1 +
    applyAGLRow ia ib ic id tx ty m 1 32 +
    applyAGLRow ia ib ic id tx ty m 2 1024 +
    applyAGLRow ia ib ic id tx ty m 3 32768 +
    applyAGLRow ia ib ic id tx ty m 4 1048576

/-- Fast forward application when iterating over the 25 bits of `m` (equivalent for valid `(g, t)`). -/
def applyAGLFwd (g : Mat2) (t : Vec2) (m : Nat) : Nat :=
  let rec scanRow (y r acc : Nat) : Nat :=
    if r == 0 then acc
    else
      let a0 := if bit5 r 0 then acc + pow2 ((g.b * y + t.x) % 5 + 5 * ((g.d * y + t.y) % 5)) else acc
      let a1 := if bit5 r 1 then a0 + pow2 ((g.a + g.b * y + t.x) % 5 + 5 * ((g.c + g.d * y + t.y) % 5)) else a0
      let a2 := if bit5 r 2 then a1 + pow2 ((2 * g.a + g.b * y + t.x) % 5 + 5 * ((2 * g.c + g.d * y + t.y) % 5)) else a1
      let a3 := if bit5 r 3 then a2 + pow2 ((3 * g.a + g.b * y + t.x) % 5 + 5 * ((3 * g.c + g.d * y + t.y) % 5)) else a2
      if bit5 r 4 then a3 + pow2 ((4 * g.a + g.b * y + t.x) % 5 + 5 * ((4 * g.c + g.d * y + t.y) % 5)) else a3
  let s0 := scanRow 0 (rowOf m 0) 0
  let s1 := scanRow 1 (rowOf m 1) s0
  let s2 := scanRow 2 (rowOf m 2) s1
  let s3 := scanRow 3 (rowOf m 3) s2
  scanRow 4 (rowOf m 4) s3

def applyTr (t : Vec2) (m : Nat) : Nat := applyAGL Mat2.id t m

/-! ## Section 3: Algebraic Group & Incidence Lemmas on Fin 5 -/

def pickRow (r0 r1 r2 r3 r4 : Nat) : Nat → Nat
  | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4

private theorem hasPt_packRows (r0 r1 r2 r3 r4 x y : Nat)
    (h0 : r0 < 32) (h1 : r1 < 32) (h2 : r2 < 32) (h3 : r3 < 32)
    (hx : x < 5) (hy : y < 5) :
    hasPt (packRows r0 r1 r2 r3 r4) x y = bit5 (pickRow r0 r1 r2 r3 r4 y) x := by
  unfold hasPt packRows bit5
  have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases hyc with rfl | rfl | rfl | rfl | rfl <;>
  rcases hxc with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.shiftRight_eq_div_pow, pickRow] <;>
  (congr 1; omega)

private theorem bit5_ext {r1 r2 : Nat} (hr1 : r1 < 32) (hr2 : r2 < 32)
    (hb : ∀ x < 5, bit5 r1 x = bit5 r2 x) : r1 = r2 := by
  have h : ∀ a b : Fin 32,
      (bit5 a.val 0 == bit5 b.val 0 && bit5 a.val 1 == bit5 b.val 1 &&
       bit5 a.val 2 == bit5 b.val 2 && bit5 a.val 3 == bit5 b.val 3 &&
       bit5 a.val 4 == bit5 b.val 4) = true → a.val = b.val := by decide +kernel
  exact h ⟨r1, hr1⟩ ⟨r2, hr2⟩ (by
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨hb 0 (by decide), hb 1 (by decide)⟩, hb 2 (by decide)⟩, hb 3 (by decide)⟩, hb 4 (by decide)⟩)

private theorem packRows_rowOf (m : Nat) (hm : m < 33554432) :
    packRows (rowOf m 0) (rowOf m 1) (rowOf m 2) (rowOf m 3) (rowOf m 4) = m := by
  simp only [packRows, rowOf]; omega

private theorem rowOf_lt (m y : Nat) : rowOf m y < 32 := by
  unfold rowOf; split <;> omega

theorem hasPt_eq_bit5 (m x y : Nat) (hm : m < 33554432) (hx : x < 5) (hy : y < 5) :
    hasPt m x y = bit5 (rowOf m y) x := by
  have hp := hasPt_packRows (rowOf m 0) (rowOf m 1) (rowOf m 2) (rowOf m 3) (rowOf m 4) x y
    (rowOf_lt m 0) (rowOf_lt m 1) (rowOf_lt m 2) (rowOf_lt m 3) hx hy
  rw [packRows_rowOf m hm] at hp
  rw [hp]
  have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hyc with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Pointwise extensionality of 25-bit masks. -/
theorem mask_ext {m1 m2 : Nat} (h1 : m1 < 33554432) (h2 : m2 < 33554432)
    (h : ∀ x < 5, ∀ y < 5, hasPt m1 x y = hasPt m2 x y) : m1 = m2 := by
  rw [← packRows_rowOf m1 h1, ← packRows_rowOf m2 h2]
  have hr : ∀ y < 5, rowOf m1 y = rowOf m2 y := fun y hy =>
    bit5_ext (rowOf_lt m1 y) (rowOf_lt m2 y) (fun x hx => by
      rw [← hasPt_eq_bit5 m1 x y h1 hx hy, ← hasPt_eq_bit5 m2 x y h2 hx hy]
      exact h x hx y hy)
  rw [hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide), hr 4 (by decide)]

private theorem ite_le_weight (b : Bool) (w : Nat) : (if b then w else 0) ≤ w := by
  cases b <;> simp

/-- `applyAGL` produces a valid 25-bit mask `< 33554432`. -/
private theorem applyAGLRow_le (ia ib ic id tx ty m y base : Nat) :
    applyAGLRow ia ib ic id tx ty m y base ≤ 31 * base := by
  unfold applyAGLRow
  have h0 := ite_le_weight (hasPt m ((ia * (tx % 5) + ib * ((y + ty) % 5)) % 5) ((ic * (tx % 5) + id * ((y + ty) % 5)) % 5)) base
  have h1 := ite_le_weight (hasPt m ((ia * ((1 + tx) % 5) + ib * ((y + ty) % 5)) % 5) ((ic * ((1 + tx) % 5) + id * ((y + ty) % 5)) % 5)) (2 * base)
  have h2 := ite_le_weight (hasPt m ((ia * ((2 + tx) % 5) + ib * ((y + ty) % 5)) % 5) ((ic * ((2 + tx) % 5) + id * ((y + ty) % 5)) % 5)) (4 * base)
  have h3 := ite_le_weight (hasPt m ((ia * ((3 + tx) % 5) + ib * ((y + ty) % 5)) % 5) ((ic * ((3 + tx) % 5) + id * ((y + ty) % 5)) % 5)) (8 * base)
  have h4 := ite_le_weight (hasPt m ((ia * ((4 + tx) % 5) + ib * ((y + ty) % 5)) % 5) ((ic * ((4 + tx) % 5) + id * ((y + ty) % 5)) % 5)) (16 * base)
  dsimp only
  omega

theorem applyAGL_lt (g : Mat2) (t : Vec2) (m : Nat) : applyAGL g t m < 33554432 := by
  unfold applyAGL
  have r0 := applyAGLRow_le g.inv.a g.inv.b g.inv.c g.inv.d ((5 - t.x % 5) % 5) ((5 - t.y % 5) % 5) m 0 1
  have r1 := applyAGLRow_le g.inv.a g.inv.b g.inv.c g.inv.d ((5 - t.x % 5) % 5) ((5 - t.y % 5) % 5) m 1 32
  have r2 := applyAGLRow_le g.inv.a g.inv.b g.inv.c g.inv.d ((5 - t.x % 5) % 5) ((5 - t.y % 5) % 5) m 2 1024
  have r3 := applyAGLRow_le g.inv.a g.inv.b g.inv.c g.inv.d ((5 - t.x % 5) % 5) ((5 - t.y % 5) % 5) m 3 32768
  have r4 := applyAGLRow_le g.inv.a g.inv.b g.inv.c g.inv.d ((5 - t.x % 5) % 5) ((5 - t.y % 5) % 5) m 4 1048576
  rcases h : g.inv with ⟨ia, ib, ic, id⟩
  rw [h] at r0 r1 r2 r3 r4
  dsimp only at r0 r1 r2 r3 r4 ⊢
  omega

/-- Exact pointwise characterization of `applyAGL g t m`. -/
theorem hasPt_applyAGL (g : Mat2) (t : Vec2) (m x y : Nat) (hx : x < 5) (hy : y < 5) :
    hasPt (applyAGL g t m) x y =
      hasPt m ((g.inv.a * ((x + (5 - t.x % 5) % 5) % 5) + g.inv.b * ((y + (5 - t.y % 5) % 5) % 5)) % 5)
              ((g.inv.c * ((x + (5 - t.x % 5) % 5) % 5) + g.inv.d * ((y + (5 - t.y % 5) % 5) % 5)) % 5) := by
  have hbit : ∀ (f : Nat → Nat → Bool) (x y : Nat), x < 5 → y < 5 →
      hasPt ((if f 0 0 then 1 else 0) + (if f 1 0 then 2 else 0) + (if f 2 0 then 4 else 0) +
             (if f 3 0 then 8 else 0) + (if f 4 0 then 16 else 0) +
            ((if f 0 1 then 32 else 0) + (if f 1 1 then 64 else 0) + (if f 2 1 then 128 else 0) +
             (if f 3 1 then 256 else 0) + (if f 4 1 then 512 else 0)) +
            ((if f 0 2 then 1024 else 0) + (if f 1 2 then 2048 else 0) + (if f 2 2 then 4096 else 0) +
             (if f 3 2 then 8192 else 0) + (if f 4 2 then 16384 else 0)) +
            ((if f 0 3 then 32768 else 0) + (if f 1 3 then 65536 else 0) + (if f 2 3 then 131072 else 0) +
             (if f 3 3 then 262144 else 0) + (if f 4 3 then 524288 else 0)) +
            ((if f 0 4 then 1048576 else 0) + (if f 1 4 then 2097152 else 0) + (if f 2 4 then 4194304 else 0) +
             (if f 3 4 then 8388608 else 0) + (if f 4 4 then 16777216 else 0))) x y = f x y := by
    intro f x y hx hy
    -- Pack each row as a <32 integer and reuse hasPt_packRows!
    let R (j : Nat) : Nat :=
      (if f 0 j then 1 else 0) + (if f 1 j then 2 else 0) + (if f 2 j then 4 else 0) +
      (if f 3 j then 8 else 0) + (if f 4 j then 16 else 0)
    have hRlt : ∀ j, R j < 32 := fun j => by
      dsimp only [R]; split <;> split <;> split <;> split <;> split <;> omega
    have hReq :
        ((if f 0 0 then 1 else 0) + (if f 1 0 then 2 else 0) + (if f 2 0 then 4 else 0) +
         (if f 3 0 then 8 else 0) + (if f 4 0 then 16 else 0) +
        ((if f 0 1 then 32 else 0) + (if f 1 1 then 64 else 0) + (if f 2 1 then 128 else 0) +
         (if f 3 1 then 256 else 0) + (if f 4 1 then 512 else 0)) +
        ((if f 0 2 then 1024 else 0) + (if f 1 2 then 2048 else 0) + (if f 2 2 then 4096 else 0) +
         (if f 3 2 then 8192 else 0) + (if f 4 2 then 16384 else 0)) +
        ((if f 0 3 then 32768 else 0) + (if f 1 3 then 65536 else 0) + (if f 2 3 then 131072 else 0) +
         (if f 3 3 then 262144 else 0) + (if f 4 3 then 524288 else 0)) +
        ((if f 0 4 then 1048576 else 0) + (if f 1 4 then 2097152 else 0) + (if f 2 4 then 4194304 else 0) +
         (if f 3 4 then 8388608 else 0) + (if f 4 4 then 16777216 else 0))) =
        packRows (R 0) (R 1) (R 2) (R 3) (R 4) := by
      dsimp only [packRows, R]
      have hsc : ∀ (b : Bool) (c k : Nat), (if b then k * c else 0) = k * (if b then c else 0) := by
        intro b c k; cases b <;> simp
      have e1 : (if f 0 1 then 32 else 0) + (if f 1 1 then 64 else 0) + (if f 2 1 then 128 else 0) +
                (if f 3 1 then 256 else 0) + (if f 4 1 then 512 else 0) = 32 * R 1 := by
        dsimp only [R]; cases f 0 1 <;> cases f 1 1 <;> cases f 2 1 <;> cases f 3 1 <;> cases f 4 1 <;> rfl
      have e2 : (if f 0 2 then 1024 else 0) + (if f 1 2 then 2048 else 0) + (if f 2 2 then 4096 else 0) +
                (if f 3 2 then 8192 else 0) + (if f 4 2 then 16384 else 0) = 1024 * R 2 := by
        dsimp only [R]; cases f 0 2 <;> cases f 1 2 <;> cases f 2 2 <;> cases f 3 2 <;> cases f 4 2 <;> rfl
      have e3 : (if f 0 3 then 32768 else 0) + (if f 1 3 then 65536 else 0) + (if f 2 3 then 131072 else 0) +
                (if f 3 3 then 262144 else 0) + (if f 4 3 then 524288 else 0) = 32768 * R 3 := by
        dsimp only [R]; cases f 0 3 <;> cases f 1 3 <;> cases f 2 3 <;> cases f 3 3 <;> cases f 4 3 <;> rfl
      have e4 : (if f 0 4 then 1048576 else 0) + (if f 1 4 then 2097152 else 0) + (if f 2 4 then 4194304 else 0) +
                (if f 3 4 then 8388608 else 0) + (if f 4 4 then 16777216 else 0) = 1048576 * R 4 := by
        dsimp only [R]; cases f 0 4 <;> cases f 1 4 <;> cases f 2 4 <;> cases f 3 4 <;> cases f 4 4 <;> rfl
      rw [e1, e2, e3, e4]
    rw [hReq, hasPt_packRows _ _ _ _ _ x y (hRlt 0) (hRlt 1) (hRlt 2) (hRlt 3) hx hy]
    have hbitR : ∀ j, bit5 (R j) x = f x j := by
      intro j
      dsimp only [bit5, R]
      have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      rcases hxc with rfl | rfl | rfl | rfl | rfl <;>
        cases f 0 j <;> cases f 1 j <;> cases f 2 j <;> cases f 3 j <;> cases f 4 j <;> rfl
    have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases hyc with rfl | rfl | rfl | rfl | rfl <;> exact hbitR _
  simpa only [applyAGL, applyAGLRow, Nat.zero_add, Nat.mul_one] using hbit
    (fun x y => hasPt m ((g.inv.a * ((x + (5 - t.x % 5) % 5) % 5) + g.inv.b * ((y + (5 - t.y % 5) % 5) % 5)) % 5)
                        ((g.inv.c * ((x + (5 - t.x % 5) % 5) % 5) + g.inv.d * ((y + (5 - t.y % 5) % 5) % 5)) % 5))
    x y hx hy

/-- Group laws for `Mat2` over `F_5`, verified cleanly by `decide +kernel` on `Fin 5`! -/
private theorem mod5_mul_add_mul (x1 x2 y1 y2 : Nat) :
    ((x1 % 5) * y1 + (x2 % 5) * y2) % 5 = (x1 * y1 + x2 * y2) % 5 := by
  rw [Nat.add_mod, Nat.mul_mod (x1 % 5), Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod (x2 % 5), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

private theorem mod5_add_mul_mod (x1 y1 x2 y2 : Nat) :
    (x1 * (y1 % 5) + x2 * (y2 % 5)) % 5 = (x1 * y1 + x2 * y2) % 5 := by
  rw [Nat.add_mod, Nat.mul_mod x1, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod x2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

private theorem sub_mod5 (a b : Nat) :
    (a + (5 - b % 5) % 5) % 5 = (a + 4 * b) % 5 := by omega

theorem mat2_inv_valid {g : Mat2} (hg : g.valid = true) : g.inv.valid = true := by
  have h : ∀ a b c d : Fin 5,
      Mat2.valid ⟨a.val, b.val, c.val, d.val⟩ = true →
      Mat2.valid (Mat2.inv ⟨a.val, b.val, c.val, d.val⟩) = true := by decide +kernel
  have hgv := hg
  simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
  rcases hgv with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, _⟩
  exact h ⟨g.a, ha⟩ ⟨g.b, hb⟩ ⟨g.c, hc⟩ ⟨g.d, hd⟩ hg

theorem mat2_mul_valid {g h : Mat2} (hg : g.valid = true) (hh : h.valid = true) :
    (g.mul h).valid = true := by
  have hdet : ∀ (g h : Mat2), (g.mul h).det = (g.det * h.det) % 5 := by
    intro g h
    simp only [Mat2.mul, Mat2.det]
    have h1 : ∀ u v w z : Nat,
        (u % 5 * (v % 5) + 4 * (w % 5 * (z % 5))) % 5 = (u * v + 4 * (w * z)) % 5 := by
      intro u v w z
      rw [Nat.add_mod, ← Nat.mul_mod, Nat.mul_mod 4, ← Nat.mul_mod w z 5, ← Nat.mul_mod 4, ← Nat.add_mod]
    have h2 : ∀ u v : Nat, (u % 5 * (v % 5)) % 5 = (u * v) % 5 := fun u v => (Nat.mul_mod u v 5).symm
    rw [h1, h2]
    have hdiff :
        ((g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) +
          4 * ((g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c))) +
        15 * (g.b * g.c * h.b * h.c) =
        (g.a * g.d + 4 * (g.b * g.c)) * (h.a * h.d + 4 * (h.b * h.c)) +
        5 * (g.a * g.c * h.a * h.b + g.b * g.d * h.c * h.d) := by grind
    omega
  have hmul_nz : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 5 ≠ 0 := by decide +kernel
  simp only [Mat2.valid, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hg hh ⊢
  rcases hg with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hgd⟩
  rcases hh with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hhd⟩
  refine ⟨⟨⟨⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩, Nat.mod_lt _ (by decide)⟩, Nat.mod_lt _ (by decide)⟩, ?_⟩
  change (g.mul h).det ≠ 0
  rw [hdet g h]
  exact hmul_nz ⟨g.det, Nat.mod_lt _ (by decide)⟩ ⟨h.det, Nat.mod_lt _ (by decide)⟩ hgd hhd

theorem mat2_mul_inv_left {g : Mat2} (hg : g.valid = true) : g.inv.mul g = Mat2.id := by
  have h : ∀ a b c d : Fin 5,
      Mat2.valid ⟨a.val, b.val, c.val, d.val⟩ = true →
      (Mat2.inv ⟨a.val, b.val, c.val, d.val⟩).mul ⟨a.val, b.val, c.val, d.val⟩ = Mat2.id := by
    decide +kernel
  have hgv := hg
  simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
  rcases hgv with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, _⟩
  exact h ⟨g.a, ha⟩ ⟨g.b, hb⟩ ⟨g.c, hc⟩ ⟨g.d, hd⟩ hg

theorem mat2_mul_inv_right {g : Mat2} (hg : g.valid = true) : g.mul g.inv = Mat2.id := by
  have h : ∀ a b c d : Fin 5,
      Mat2.valid ⟨a.val, b.val, c.val, d.val⟩ = true →
      Mat2.mul ⟨a.val, b.val, c.val, d.val⟩ (Mat2.inv ⟨a.val, b.val, c.val, d.val⟩) = Mat2.id := by
    decide +kernel
  have hgv := hg
  simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
  rcases hgv with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, _⟩
  exact h ⟨g.a, ha⟩ ⟨g.b, hb⟩ ⟨g.c, hc⟩ ⟨g.d, hd⟩ hg

theorem mat2_inv_mul {g h : Mat2} (hg : g.valid = true) (hh : h.valid = true) :
    (g.mul h).inv = h.inv.mul g.inv := by
  have hassoc : ∀ A B C : Mat2, (A.mul B).mul C = A.mul (B.mul C) := by
    intro A B C
    simp only [Mat2.mul]
    congr 1 <;> (rw [mod5_mul_add_mul, mod5_add_mul_mod]; congr 1; grind)
  have hidL : ∀ A : Mat2, A.valid = true → Mat2.id.mul A = A := by
    intro A hA; rcases A with ⟨a, b, c, d⟩
    simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at hA
    simp only [Mat2.mul, Mat2.id]
    congr 1 <;> omega
  have hidR : ∀ A : Mat2, A.valid = true → A.mul Mat2.id = A := by
    intro A hA; rcases A with ⟨a, b, c, d⟩
    simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at hA
    simp only [Mat2.mul, Mat2.id]
    congr 1 <;> omega
  have hgh := mat2_mul_valid hg hh
  have hgi := mat2_inv_valid hg
  have hhi := mat2_inv_valid hh
  have h1 : (g.mul h).inv.mul (g.mul h) = Mat2.id := mat2_mul_inv_left hgh
  have h2 : ((g.mul h).inv.mul (g.mul h)).mul (h.inv.mul g.inv) = h.inv.mul g.inv := by
    rw [h1, hidL _ (mat2_mul_valid hhi hgi)]
  rw [hassoc] at h2
  have h3 : (g.mul h).mul (h.inv.mul g.inv) = Mat2.id := by
    rw [hassoc, ← hassoc h h.inv g.inv, mat2_mul_inv_right hh, hidL _ hgi, mat2_mul_inv_right hg]
  rw [h3, hidR _ (mat2_inv_valid hgh)] at h2
  exact h2

def mulVec (g : Mat2) (t : Vec2) : Vec2 :=
  ⟨(g.a * t.x + g.b * t.y) % 5, (g.c * t.x + g.d * t.y) % 5⟩

def addVec (t1 t2 : Vec2) : Vec2 :=
  ⟨(t1.x + t2.x) % 5, (t1.y + t2.y) % 5⟩

def negVec (t : Vec2) : Vec2 :=
  ⟨(5 - t.x % 5) % 5, (5 - t.y % 5) % 5⟩

/-- Composition law of `applyAGL`:
    `applyAGL g2 t2 (applyAGL g1 t1 m) = applyAGL (g2.mul g1) (addVec (mulVec g2 t1) t2) m`! -/
theorem applyAGL_comp {g1 g2 : Mat2} {t1 t2 : Vec2} {m : Nat}
    (hg1 : g1.valid = true) (hg2 : g2.valid = true) :
    applyAGL g2 t2 (applyAGL g1 t1 m) =
    applyAGL (g2.mul g1) (addVec (mulVec g2 t1) t2) m := by
  apply mask_ext (applyAGL_lt _ _ _) (applyAGL_lt _ _ _)
  intro x hx y hy
  rw [hasPt_applyAGL g2 t2 _ x y hx hy]
  rw [hasPt_applyAGL g1 t1 m _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  rw [hasPt_applyAGL (g2.mul g1) (addVec (mulVec g2 t1) t2) m x y hx hy]
  rw [mat2_inv_mul hg2 hg1]
  have hinv2 := mat2_mul_inv_left hg2
  have hgi_id : (g2.inv.mul g2).a = 1 ∧ (g2.inv.mul g2).b = 0 ∧
                (g2.inv.mul g2).c = 0 ∧ (g2.inv.mul g2).d = 1 := by
    rw [hinv2]; exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [Mat2.mul, addVec, mulVec] at hgi_id ⊢
  rcases hgi_id with ⟨hia, hib, hic, hid⟩
  -- Eliminate all `(a + (5 - b % 5) % 5) % 5` via `sub_mod5` and reduce inner `% 5`s!
  have hstepX :
      ((g2.inv.a * ((x + (5 - t2.x % 5) % 5) % 5) + g2.inv.b * ((y + (5 - t2.y % 5) % 5) % 5)) % 5 +
        (5 - t1.x % 5) % 5) % 5 =
      (g2.inv.a * ((x + (5 - ((g2.a * t1.x + g2.b * t1.y) % 5 + t2.x) % 5 % 5) % 5) % 5) +
       g2.inv.b * ((y + (5 - ((g2.c * t1.x + g2.d * t1.y) % 5 + t2.y) % 5 % 5) % 5) % 5)) % 5 := by
    rw [Nat.mod_mod, Nat.mod_mod, sub_mod5, sub_mod5, sub_mod5, sub_mod5, sub_mod5]
    have h4mod : ∀ a b c : Nat, (a + 4 * (b % 5 + c)) % 5 = (a + 4 * (b + c)) % 5 := by
      intro a b c; omega
    rw [h4mod, h4mod, mod5_add_mul_mod, mod5_add_mul_mod]
    have hadd : ∀ a b : Nat, (a % 5 + b) % 5 = (a + b) % 5 := by intro a b; omega
    rw [hadd]
    -- Expand both sides mod 5 using hia : (g2.inv.a * g2.a + g2.inv.b * g2.c) % 5 = 1
    -- and hib : (g2.inv.a * g2.b + g2.inv.b * g2.d) % 5 = 0!
    have hred : ∀ p q r s t : Nat, q % 5 = 1 → r % 5 = 0 →
        (p + 4 * (q * s + r * t)) % 5 = (p + 4 * s) % 5 := by
      intro p q r s t hq hr
      have hqs : (q * s) % 5 = s % 5 := by rw [Nat.mul_mod, hq]; simp
      have hrt : (r * t) % 5 = 0 := by rw [Nat.mul_mod, hr]; simp
      omega
    have hEq :
        g2.inv.a * (x + 4 * (g2.a * t1.x + g2.b * t1.y + t2.x)) +
        g2.inv.b * (y + 4 * (g2.c * t1.x + g2.d * t1.y + t2.y)) =
        (g2.inv.a * (x + 4 * t2.x) + g2.inv.b * (y + 4 * t2.y)) +
        4 * ((g2.inv.a * g2.a + g2.inv.b * g2.c) * t1.x + (g2.inv.a * g2.b + g2.inv.b * g2.d) * t1.y) := by
      grind
    rw [hEq, hred _ _ _ _ _ hia hib]
  have hstepY :
      ((g2.inv.c * ((x + (5 - t2.x % 5) % 5) % 5) + g2.inv.d * ((y + (5 - t2.y % 5) % 5) % 5)) % 5 +
        (5 - t1.y % 5) % 5) % 5 =
      (g2.inv.c * ((x + (5 - ((g2.a * t1.x + g2.b * t1.y) % 5 + t2.x) % 5 % 5) % 5) % 5) +
       g2.inv.d * ((y + (5 - ((g2.c * t1.x + g2.d * t1.y) % 5 + t2.y) % 5 % 5) % 5) % 5)) % 5 := by
    rw [Nat.mod_mod, Nat.mod_mod, sub_mod5, sub_mod5, sub_mod5, sub_mod5, sub_mod5]
    have h4mod : ∀ a b c : Nat, (a + 4 * (b % 5 + c)) % 5 = (a + 4 * (b + c)) % 5 := by
      intro a b c; omega
    rw [h4mod, h4mod, mod5_add_mul_mod, mod5_add_mul_mod]
    have hadd : ∀ a b : Nat, (a % 5 + b) % 5 = (a + b) % 5 := by intro a b; omega
    rw [hadd]
    have hred : ∀ p q r s t : Nat, q % 5 = 0 → r % 5 = 1 →
        (p + 4 * (q * s + r * t)) % 5 = (p + 4 * t) % 5 := by
      intro p q r s t hq hr
      have hqs : (q * s) % 5 = 0 := by rw [Nat.mul_mod, hq]; simp
      have hrt : (r * t) % 5 = t % 5 := by rw [Nat.mul_mod, hr]; simp
      omega
    have hEq :
        g2.inv.c * (x + 4 * (g2.a * t1.x + g2.b * t1.y + t2.x)) +
        g2.inv.d * (y + 4 * (g2.c * t1.x + g2.d * t1.y + t2.y)) =
        (g2.inv.c * (x + 4 * t2.x) + g2.inv.d * (y + 4 * t2.y)) +
        4 * ((g2.inv.c * g2.a + g2.inv.d * g2.c) * t1.x + (g2.inv.c * g2.b + g2.inv.d * g2.d) * t1.y) := by
      grind
    rw [hEq, hred _ _ _ _ _ hic hid]
  rw [hstepX, hstepY]
  congr 1
  · rw [mod5_add_mul_mod, mod5_mul_add_mul]; congr 1; grind
  · rw [mod5_add_mul_mod, mod5_mul_add_mul]; congr 1; grind

/-- Identity action of `applyAGL`. -/
theorem applyAGL_id {m : Nat} (hm : m < 33554432) :
    applyAGL Mat2.id ⟨0, 0⟩ m = m := by
  apply mask_ext (applyAGL_lt _ _ _) hm
  intro x hx y hy
  rw [hasPt_applyAGL Mat2.id ⟨0, 0⟩ m x y hx hy]
  have hid : Mat2.id.inv = Mat2.id := by decide
  rw [hid]
  simp only [Mat2.id]
  have hx' : (1 * ((x + 0) % 5) + 0 * ((y + 0) % 5)) % 5 = x := by omega
  have hy' : (0 * ((x + 0) % 5) + 1 * ((y + 0) % 5)) % 5 = y := by omega
  rw [hx', hy']

/-- Inverse law of `applyAGL`: if `applyAGL g t m1 = m2`, then `applyAGL g.inv (negVec (mulVec g.inv t)) m2 = m1`! -/
theorem applyAGL_symm {g : Mat2} {t : Vec2} {m1 m2 : Nat}
    (hg : g.valid = true) (hm1 : m1 < 33554432) (heq : applyAGL g t m1 = m2) :
    applyAGL g.inv (negVec (mulVec g.inv t)) m2 = m1 := by
  rw [← heq, applyAGL_comp hg (mat2_inv_valid hg), mat2_mul_inv_left hg]
  have ht0 : addVec (mulVec g.inv t) (negVec (mulVec g.inv t)) = ⟨0, 0⟩ := by
    simp only [addVec, negVec, mulVec]; congr 1 <;> omega
  rw [ht0]
  exact applyAGL_id hm1

/-- `applyTr` preserves `pop25` and `blocks25` (translations permute rows cyclically and shift columns cyclically). -/
theorem pop5_rot (r dx : Nat) (hr : r < 32) (hdx : dx < 5) :
    pop5 ((if bit5 r ((0 + (5 - dx) % 5) % 5) then 1 else 0) +
          (if bit5 r ((1 + (5 - dx) % 5) % 5) then 2 else 0) +
          (if bit5 r ((2 + (5 - dx) % 5) % 5) then 4 else 0) +
          (if bit5 r ((3 + (5 - dx) % 5) % 5) then 8 else 0) +
          (if bit5 r ((4 + (5 - dx) % 5) % 5) then 16 else 0)) = pop5 r := by
  have h : ∀ (r : Fin 32) (dx : Fin 5),
      pop5 ((if bit5 r.val ((0 + (5 - dx.val) % 5) % 5) then 1 else 0) +
            (if bit5 r.val ((1 + (5 - dx.val) % 5) % 5) then 2 else 0) +
            (if bit5 r.val ((2 + (5 - dx.val) % 5) % 5) then 4 else 0) +
            (if bit5 r.val ((3 + (5 - dx.val) % 5) % 5) then 8 else 0) +
            (if bit5 r.val ((4 + (5 - dx.val) % 5) % 5) then 16 else 0)) = pop5 r.val := by
    decide +kernel
  exact h ⟨r, hr⟩ ⟨dx, hdx⟩

private theorem bit5_pack5 (b0 b1 b2 b3 b4 : Bool) (x : Fin 5) :
    bit5 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
          (if b3 then 8 else 0) + (if b4 then 16 else 0)) x.val =
      (match x.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) := by
  decide +revert

theorem rowOf_applyTr (t : Vec2) (m y : Nat) (ht : t.valid = true) (hm : m < 33554432) (hy : y < 5) :
    rowOf (applyTr t m) y =
      let sy := (y + (5 - t.y) % 5) % 5
      let r := rowOf m sy
      (if bit5 r ((0 + (5 - t.x) % 5) % 5) then 1 else 0) +
      (if bit5 r ((1 + (5 - t.x) % 5) % 5) then 2 else 0) +
      (if bit5 r ((2 + (5 - t.x) % 5) % 5) then 4 else 0) +
      (if bit5 r ((3 + (5 - t.x) % 5) % 5) then 8 else 0) +
      (if bit5 r ((4 + (5 - t.x) % 5) % 5) then 16 else 0) := by
  simp only [Vec2.valid, Bool.and_eq_true, decide_eq_true_eq] at ht
  apply bit5_ext (rowOf_lt _ _)
  · dsimp only
    have h0 := ite_le_weight (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((0 + (5 - t.x) % 5) % 5)) 1
    have h1 := ite_le_weight (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((1 + (5 - t.x) % 5) % 5)) 2
    have h2 := ite_le_weight (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((2 + (5 - t.x) % 5) % 5)) 4
    have h3 := ite_le_weight (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((3 + (5 - t.x) % 5) % 5)) 8
    have h4 := ite_le_weight (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((4 + (5 - t.x) % 5) % 5)) 16
    omega
  · intro x hx
    rw [← hasPt_eq_bit5 (applyTr t m) x y (applyAGL_lt _ _ _) hx hy]
    unfold applyTr
    rw [hasPt_applyAGL Mat2.id t m x y hx hy]
    have hid : Mat2.id.inv = Mat2.id := by decide
    rw [hid]
    simp only [Mat2.id, Nat.mod_eq_of_lt ht.1, Nat.mod_eq_of_lt ht.2]
    have hx' : (1 * ((x + (5 - t.x) % 5) % 5) + 0 * ((y + (5 - t.y) % 5) % 5)) % 5 = (x + (5 - t.x) % 5) % 5 := by omega
    have hy' : (0 * ((x + (5 - t.x) % 5) % 5) + 1 * ((y + (5 - t.y) % 5) % 5)) % 5 = (y + (5 - t.y) % 5) % 5 := by omega
    rw [hx', hy', hasPt_eq_bit5 m _ _ hm (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    have hp := bit5_pack5
      (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((0 + (5 - t.x) % 5) % 5))
      (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((1 + (5 - t.x) % 5) % 5))
      (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((2 + (5 - t.x) % 5) % 5))
      (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((3 + (5 - t.x) % 5) % 5))
      (bit5 (rowOf m ((y + (5 - t.y) % 5) % 5)) ((4 + (5 - t.x) % 5) % 5)) ⟨x, hx⟩
    dsimp only at hp ⊢
    rw [hp]
    have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hxc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pop25_applyTr {t : Vec2} {m : Nat} (ht : t.valid = true) (hm : m < 33554432) :
    pop25 (applyTr t m) = pop25 m := by
  have htv := ht
  simp only [Vec2.valid, Bool.and_eq_true, decide_eq_true_eq] at htv
  unfold pop25
  rw [rowOf_applyTr t m 0 ht hm (by decide), pop5_rot _ t.x (rowOf_lt _ _) htv.1,
      rowOf_applyTr t m 1 ht hm (by decide), pop5_rot _ t.x (rowOf_lt _ _) htv.1,
      rowOf_applyTr t m 2 ht hm (by decide), pop5_rot _ t.x (rowOf_lt _ _) htv.1,
      rowOf_applyTr t m 3 ht hm (by decide), pop5_rot _ t.x (rowOf_lt _ _) htv.1,
      rowOf_applyTr t m 4 ht hm (by decide), pop5_rot _ t.x (rowOf_lt _ _) htv.1]
  have hyc : t.y = 0 ∨ t.y = 1 ∨ t.y = 2 ∨ t.y = 3 ∨ t.y = 4 := by omega
  rcases hyc with h | h | h | h | h
  · rw [h]
  · rw [h]; simp only [Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; omega
  · rw [h]; simp only [Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; omega
  · rw [h]; simp only [Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; omega
  · rw [h]; simp only [Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; omega

private theorem hitsLine_of_blocks25 {m s b : Nat} (hblk : blocks25 m = true)
    (hs : s < 6) (hb : b < 5) : hitsLine m s b = true := by
  unfold blocks25 at hblk
  simp only [Bool.and_eq_true] at hblk
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  have hbc : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hbc with rfl | rfl | rfl | rfl | rfl <;>
  simp_all

theorem blocks25_applyTr {t : Vec2} {m : Nat} (ht : t.valid = true) (hblk : blocks25 m = true) :
    blocks25 (applyTr t m) = true := by
  have htv := ht
  simp only [Vec2.valid, Bool.and_eq_true, decide_eq_true_eq] at htv
  have hhit : ∀ s b : Nat, s < 6 → b < 5 → hitsLine m s b = true :=
    fun s b hs hb => hitsLine_of_blocks25 hblk hs hb
  have hline : ∀ s b : Nat, s < 6 → b < 5 → hitsLine (applyTr t m) s b = true := by
    intro s b hs hb
    have hid : Mat2.id.inv = Mat2.id := by decide
    have hpt : ∀ x y : Nat, x < 5 → y < 5 →
        hasPt (applyTr t m) x y = hasPt m ((x + (5 - t.x) % 5) % 5) ((y + (5 - t.y) % 5) % 5) := by
      intro x y hx hy
      unfold applyTr
      rw [hasPt_applyAGL Mat2.id t m x y hx hy, hid]
      simp only [Mat2.id, Nat.mod_eq_of_lt htv.1, Nat.mod_eq_of_lt htv.2]
      congr 1 <;> omega
    by_cases hs5 : s < 5
    · let b' := (b + (5 - t.y) % 5 + s * t.x) % 5
      have hb' := hhit s b' (by omega) (Nat.mod_lt _ (by decide))
      unfold hitsLine at hb' ⊢
      simp only [hs5, ite_true] at hb' ⊢
      rw [hpt 0 b (by decide) hb,
          hpt 1 _ (by decide) (Nat.mod_lt _ (by decide)),
          hpt 2 _ (by decide) (Nat.mod_lt _ (by decide)),
          hpt 3 _ (by decide) (Nat.mod_lt _ (by decide)),
          hpt 4 _ (by decide) (Nat.mod_lt _ (by decide))]
      have hex : ∃ x' < 5, hasPt m x' ((s * x' + b') % 5) = true := by
        simp only [Bool.or_eq_true] at hb'
        have hb'mod : b' % 5 = b' := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
        rcases hb' with (((h0 | h1) | h2) | h3) | h4
        · exact ⟨0, by decide, by simpa [hb'mod] using h0⟩
        · exact ⟨1, by decide, by simpa using h1⟩
        · exact ⟨2, by decide, by simpa [Nat.mul_comm] using h2⟩
        · exact ⟨3, by decide, by simpa [Nat.mul_comm] using h3⟩
        · exact ⟨4, by decide, by simpa [Nat.mul_comm] using h4⟩
      obtain ⟨x', hx', hpx'⟩ := hex
      let x := (x' + t.x) % 5
      have hx_eq : (x + (5 - t.x) % 5) % 5 = x' := by omega
      have hy_eq : ((x * s + b) % 5 + (5 - t.y) % 5) % 5 = (s * x' + b') % 5 := by
        dsimp only [x, b']
        have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
        rcases hsc with rfl | rfl | rfl | rfl | rfl <;> omega
      have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      simp only [Bool.or_eq_true]
      rcases hxc with hx0 | hx1 | hx2 | hx3 | hx4
      · left; left; left; left
        rw [hx0] at hx_eq hy_eq
        have hy0 : (b + (5 - t.y) % 5) % 5 = (s * x' + b') % 5 := by
          simpa [Nat.mod_eq_of_lt hb] using hy_eq
        rw [hx_eq, hy0]; exact hpx'
      · left; left; left; right
        rw [hx1] at hx_eq hy_eq
        have hy1 : ((s + b) % 5 + (5 - t.y) % 5) % 5 = (s * x' + b') % 5 := by
          simpa [Nat.one_mul] using hy_eq
        rw [hx_eq, hy1]; exact hpx'
      · left; left; right
        rw [hx2] at hx_eq hy_eq; rw [hx_eq, hy_eq]; exact hpx'
      · left; right
        rw [hx3] at hx_eq hy_eq; rw [hx_eq, hy_eq]; exact hpx'
      · right
        rw [hx4] at hx_eq hy_eq; rw [hx_eq, hy_eq]; exact hpx'
    · let b' := (b + (5 - t.x) % 5) % 5
      have hb' := hhit 5 b' (by decide) (Nat.mod_lt _ (by decide))
      unfold hitsLine at hb' ⊢
      simp only [hs5, ite_false, show ¬ (5 < 5) by decide] at hb' ⊢
      rw [hpt b 0 hb (by decide), hpt b 1 hb (by decide), hpt b 2 hb (by decide),
          hpt b 3 hb (by decide), hpt b 4 hb (by decide)]
      have hex : ∃ y' < 5, hasPt m b' y' = true := by
        simp only [Bool.or_eq_true] at hb'
        rcases hb' with (((h0 | h1) | h2) | h3) | h4
        · exact ⟨0, by decide, h0⟩
        · exact ⟨1, by decide, h1⟩
        · exact ⟨2, by decide, h2⟩
        · exact ⟨3, by decide, h3⟩
        · exact ⟨4, by decide, h4⟩
      obtain ⟨y', hy', hpy'⟩ := hex
      let y := (y' + t.y) % 5
      have hy_eq : (y + (5 - t.y) % 5) % 5 = y' := by omega
      have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
      simp only [Bool.or_eq_true]
      rcases hyc with hy0 | hy1 | hy2 | hy3 | hy4
      · left; left; left; left; rw [hy0] at hy_eq; rw [hy_eq]; exact hpy'
      · left; left; left; right; rw [hy1] at hy_eq; rw [hy_eq]; exact hpy'
      · left; left; right; rw [hy2] at hy_eq; rw [hy_eq]; exact hpy'
      · left; right; rw [hy3] at hy_eq; rw [hy_eq]; exact hpy'
      · right; rw [hy4] at hy_eq; rw [hy_eq]; exact hpy'
  unfold blocks25
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact hline _ _ (by decide) (by decide)

/-! ## Section 4: Pure Arithmetic Proof of Existence of a Row-0 Singleton Translation -/

theorem row_nonempty_of_blocks {m : Nat} (hm : m < 33554432) (hblk : blocks25 m = true)
    (y : Nat) (hy : y < 5) : 1 ≤ pop5 (rowOf m y) := by
  have hline : hitsLine m 0 y = true := hitsLine_of_blocks25 hblk (by decide) hy
  unfold hitsLine at hline
  simp only [show (0 : Nat) < 5 by decide, ite_true, Nat.zero_add, Nat.mul_zero, Nat.mod_eq_of_lt hy] at hline
  rw [hasPt_eq_bit5 m 0 y hm (by decide) hy, hasPt_eq_bit5 m 1 y hm (by decide) hy,
      hasPt_eq_bit5 m 2 y hm (by decide) hy, hasPt_eq_bit5 m 3 y hm (by decide) hy,
      hasPt_eq_bit5 m 4 y hm (by decide) hy] at hline
  have hlt := rowOf_lt m y
  have h0 : ∀ r : Fin 32,
      (bit5 r.val 0 || bit5 r.val 1 || bit5 r.val 2 || bit5 r.val 3 || bit5 r.val 4) = true →
      1 ≤ pop5 r.val := by decide +kernel
  exact h0 ⟨rowOf m y, hlt⟩ hline

/-- Every 9-blocker in AG(2,5) translates to a 9-blocker with `row 0 = {(0, 0)}` (`rowOf m' 0 = 1`)! -/
theorem exists_tr_row0 {m : Nat} (hm : IsBlocker9 m) :
    ∃ t : Vec2, t.valid = true ∧ IsBlocker9 (applyTr t m) ∧ rowOf (applyTr t m) 0 = 1 := by
  obtain ⟨hmlt, hpop, hblk⟩ := hm
  have p0 := row_nonempty_of_blocks hmlt hblk 0 (by decide)
  have p1 := row_nonempty_of_blocks hmlt hblk 1 (by decide)
  have p2 := row_nonempty_of_blocks hmlt hblk 2 (by decide)
  have p3 := row_nonempty_of_blocks hmlt hblk 3 (by decide)
  have p4 := row_nonempty_of_blocks hmlt hblk 4 (by decide)
  unfold pop25 at hpop
  have hex : ∃ y < 5, pop5 (rowOf m y) = 1 := by
    by_cases h0 : pop5 (rowOf m 0) = 1
    · exact ⟨0, by decide, h0⟩
    · by_cases h1 : pop5 (rowOf m 1) = 1
      · exact ⟨1, by decide, h1⟩
      · by_cases h2 : pop5 (rowOf m 2) = 1
        · exact ⟨2, by decide, h2⟩
        · by_cases h3 : pop5 (rowOf m 3) = 1
          · exact ⟨3, by decide, h3⟩
          · exact ⟨4, by decide, by omega⟩
  obtain ⟨y0, hy0, hpy0⟩ := hex
  have hsingle : ∀ r : Fin 32, pop5 r.val = 1 → ∃ x < 5,
      (if bit5 r.val ((0 + x) % 5) then 1 else 0) +
      (if bit5 r.val ((1 + x) % 5) then 2 else 0) +
      (if bit5 r.val ((2 + x) % 5) then 4 else 0) +
      (if bit5 r.val ((3 + x) % 5) then 8 else 0) +
      (if bit5 r.val ((4 + x) % 5) then 16 else 0) = 1 := by decide +kernel
  obtain ⟨x0, hx0, hrot⟩ := hsingle ⟨rowOf m y0, rowOf_lt m y0⟩ hpy0
  let t : Vec2 := ⟨(5 - x0) % 5, (5 - y0) % 5⟩
  have htv : t.valid = true := by
    simp only [Vec2.valid, t, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  refine ⟨t, htv, ⟨applyAGL_lt _ _ _, ?_, blocks25_applyTr htv hblk⟩, ?_⟩
  · rw [pop25_applyTr htv hmlt]; exact hpop
  · rw [rowOf_applyTr t m 0 htv hmlt (by decide)]
    have hy_eq : (0 + (5 - t.y) % 5) % 5 = y0 := by dsimp only [t]; omega
    have hx_eq : (5 - t.x) % 5 = x0 := by dsimp only [t]; omega
    rw [hy_eq, hx_eq]
    exact hrot

/-! ## Section 5: Pure-Kernel Enumeration of All 2,790 Row-0-Singleton 9-Blockers -/

/-- Exact O(1) forced-bit check for column `x4` of row 4, given `r0 = 1` and `(r1, r2, r3)`.
    The 4 non-horizontal lines passing through `(x4, 4)` that miss `(0, 0)` are the
    lines of slopes `m ∈ {1,2,3,4}` and vertical whose `y=0` intercept is nonzero! -/
def lineMissed (r1 r2 r3 x1 x2 x3 : Nat) : Bool :=
  !(bit5 r1 x1) && !(bit5 r2 x2) && !(bit5 r3 x3)

def forcedRow4 (r1 r2 r3 : Nat) : Nat :=
  let checkX4 (x4 : Nat) : Bool :=
    -- Vertical x = x4 (if x4 ≠ 0)
    (x4 != 0 && lineMissed r1 r2 r3 x4 x4 x4) ||
    -- m = 1 (inv=1): x_y = (x4 + y - 4) mod 5 = (x4 + y + 1) mod 5; x0 = (x4 + 1) % 5
    ((x4 + 1) % 5 != 0 && lineMissed r1 r2 r3 ((x4 + 2) % 5) ((x4 + 3) % 5) ((x4 + 4) % 5)) ||
    -- m = 2 (inv=3): x_y = (x4 + 3*(y + 1)) mod 5; x0 = (x4 + 3) % 5
    ((x4 + 3) % 5 != 0 && lineMissed r1 r2 r3 ((x4 + 1) % 5) ((x4 + 4) % 5) ((x4 + 2) % 5)) ||
    -- m = 3 (inv=2): x_y = (x4 + 2*(y + 1)) mod 5; x0 = (x4 + 2) % 5
    ((x4 + 2) % 5 != 0 && lineMissed r1 r2 r3 ((x4 + 4) % 5) ((x4 + 1) % 5) ((x4 + 3) % 5)) ||
    -- m = 4 (inv=4): x_y = (x4 + 4*(y + 1)) mod 5; x0 = (x4 + 4) % 5
    ((x4 + 4) % 5 != 0 && lineMissed r1 r2 r3 ((x4 + 3) % 5) ((x4 + 2) % 5) ((x4 + 1) % 5))
  (if checkX4 0 then 1 else 0) + (if checkX4 1 then 2 else 0) +
  (if checkX4 2 then 4 else 0) + (if checkX4 3 then 8 else 0) + (if checkX4 4 then 16 else 0)

def subset5 (sub sup : Nat) : Bool :=
  (!bit5 sub 0 || bit5 sup 0) && (!bit5 sub 1 || bit5 sup 1) &&
  (!bit5 sub 2 || bit5 sup 2) && (!bit5 sub 3 || bit5 sup 3) &&
  (!bit5 sub 4 || bit5 sup 4)

/-- Soundness of `forcedRow4`: any blocker `(1, r1, r2, r3, r4)` must contain `forcedRow4 r1 r2 r3` in `r4`! -/
theorem forcedRow4_subset {r1 r2 r3 r4 : Nat}
    (h1 : r1 < 32) (h2 : r2 < 32) (h3 : r3 < 32)
    (hblk : blocks25 (packRows 1 r1 r2 r3 r4) = true) :
    subset5 (forcedRow4 r1 r2 r3) r4 = true := by
  let m := packRows 1 r1 r2 r3 r4
  have hhit : ∀ s b : Nat, s < 6 → b < 5 → hitsLine m s b = true :=
    fun s b hs hb => hitsLine_of_blocks25 hblk hs hb
  have hpt : ∀ x y : Nat, x < 5 → y < 5 →
      hasPt m x y = bit5 (pickRow 1 r1 r2 r3 r4 y) x :=
    fun x y hx hy => hasPt_packRows 1 r1 r2 r3 r4 x y (by decide) h1 h2 h3 hx hy
  have hcol : ∀ x4 < 5,
      (x4 != 0 && lineMissed r1 r2 r3 x4 x4 x4 ||
       (x4 + 1) % 5 != 0 && lineMissed r1 r2 r3 ((x4 + 2) % 5) ((x4 + 3) % 5) ((x4 + 4) % 5) ||
       (x4 + 3) % 5 != 0 && lineMissed r1 r2 r3 ((x4 + 1) % 5) ((x4 + 4) % 5) ((x4 + 2) % 5) ||
       (x4 + 2) % 5 != 0 && lineMissed r1 r2 r3 ((x4 + 4) % 5) ((x4 + 1) % 5) ((x4 + 3) % 5) ||
       (x4 + 4) % 5 != 0 && lineMissed r1 r2 r3 ((x4 + 3) % 5) ((x4 + 2) % 5) ((x4 + 1) % 5)) = true →
      bit5 r4 x4 = true := by
    intro x4 hx4 hdisj
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, lineMissed, Bool.not_eq_true'] at hdisj
    rcases hdisj with (((⟨hne, ⟨hm1, hm2⟩, hm3⟩ | ⟨hne, ⟨hm1, hm2⟩, hm3⟩) | ⟨hne, ⟨hm1, hm2⟩, hm3⟩) | ⟨hne, ⟨hm1, hm2⟩, hm3⟩) | ⟨hne, ⟨hm1, hm2⟩, hm3⟩
    · -- Vertical line x = x4
      have hL := hhit 5 x4 (by decide) hx4
      unfold hitsLine at hL
      simp only [show ¬ (5 < 5) by decide, ite_false,
        hpt x4 0 hx4 (by decide), hpt x4 1 hx4 (by decide), hpt x4 2 hx4 (by decide),
        hpt x4 3 hx4 (by decide), hpt x4 4 hx4 (by decide), pickRow, hm1, hm2, hm3, Bool.or_false] at hL
      have h0 : bit5 1 x4 = false := by
        have hxc : x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 := by omega
        rcases hxc with rfl | rfl | rfl | rfl <;> rfl
      rw [h0] at hL; simpa using hL
    · -- Slope 1: b = (4 + 4*x4) % 5
      have hL := hhit 1 ((4 + 4 * x4) % 5) (by decide) (Nat.mod_lt _ (by decide))
      unfold hitsLine at hL; simp only [show (1:Nat) < 5 by decide, ite_true] at hL
      have hxc : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 := by omega
      rcases hxc with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hne rfl)
        | (simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod] at hL hm1 hm2 hm3;
           rw [hpt 0 _ (by decide) (by decide), hpt 1 _ (by decide) (by decide),
               hpt 2 _ (by decide) (by decide), hpt 3 _ (by decide) (by decide),
               hpt 4 _ (by decide) (by decide)] at hL;
           simp only [pickRow, hm1, hm2, hm3] at hL;
           simpa [bit5] using hL)
    · -- Slope 2: b = (4 + 3*x4) % 5
      have hL := hhit 2 ((4 + 3 * x4) % 5) (by decide) (Nat.mod_lt _ (by decide))
      unfold hitsLine at hL; simp only [show (2:Nat) < 5 by decide, ite_true] at hL
      have hxc : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 := by omega
      rcases hxc with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hne rfl)
        | (simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod] at hL hm1 hm2 hm3;
           rw [hpt 0 _ (by decide) (by decide), hpt 1 _ (by decide) (by decide),
               hpt 2 _ (by decide) (by decide), hpt 3 _ (by decide) (by decide),
               hpt 4 _ (by decide) (by decide)] at hL;
           simp only [pickRow, hm1, hm2, hm3] at hL;
           simpa [bit5] using hL)
    · -- Slope 3: b = (4 + 2*x4) % 5
      have hL := hhit 3 ((4 + 2 * x4) % 5) (by decide) (Nat.mod_lt _ (by decide))
      unfold hitsLine at hL; simp only [show (3:Nat) < 5 by decide, ite_true] at hL
      have hxc : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 := by omega
      rcases hxc with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hne rfl)
        | (simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod] at hL hm1 hm2 hm3;
           rw [hpt 0 _ (by decide) (by decide), hpt 1 _ (by decide) (by decide),
               hpt 2 _ (by decide) (by decide), hpt 3 _ (by decide) (by decide),
               hpt 4 _ (by decide) (by decide)] at hL;
           simp only [pickRow, hm1, hm2, hm3] at hL;
           simpa [bit5] using hL)
    · -- Slope 4: b = (4 + x4) % 5
      have hL := hhit 4 ((4 + x4) % 5) (by decide) (Nat.mod_lt _ (by decide))
      unfold hitsLine at hL; simp only [show (4:Nat) < 5 by decide, ite_true] at hL
      have hxc : x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 := by omega
      rcases hxc with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hne rfl)
        | (simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod] at hL hm1 hm2 hm3;
           rw [hpt 0 _ (by decide) (by decide), hpt 1 _ (by decide) (by decide),
               hpt 2 _ (by decide) (by decide), hpt 3 _ (by decide) (by decide),
               hpt 4 _ (by decide) (by decide)] at hL;
           simp only [pickRow, hm1, hm2, hm3] at hL;
           simpa [bit5] using hL)
  -- Convert `hcol` into `subset5 (forcedRow4 r1 r2 r3) r4 = true`
  have hbitF : ∀ (c0 c1 c2 c3 c4 : Bool) (r : Nat),
      (c0 = true → bit5 r 0 = true) → (c1 = true → bit5 r 1 = true) →
      (c2 = true → bit5 r 2 = true) → (c3 = true → bit5 r 3 = true) →
      (c4 = true → bit5 r 4 = true) →
      subset5 ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
               (if c3 then 8 else 0) + (if c4 then 16 else 0)) r = true := by
    intro c0 c1 c2 c3 c4 r h0 h1 h2 h3 h4
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
      simp [subset5, bit5] at * <;>
      first | trivial | simp_all [bit5]
  exact hbitF _ _ _ _ _ r4 (hcol 0 (by decide)) (hcol 1 (by decide))
    (hcol 2 (by decide)) (hcol 3 (by decide)) (hcol 4 (by decide))

theorem pop5_le_of_subset5 {a b : Nat} (ha : a < 32) (hb : b < 32) (hs : subset5 a b = true) :
    pop5 a ≤ pop5 b := by
  have h : ∀ a b : Fin 32, subset5 a.val b.val = true → pop5 a.val ≤ pop5 b.val := by decide +kernel
  exact h ⟨a, ha⟩ ⟨b, hb⟩ hs

/-- Deterministic enumeration of all 2,790 row0={0} 9-blockers in exact order matching `row0Wits`! -/
def enumR4 (r1 r2 r3 f4 need4 : Nat) (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 =>
    let r4 := 31 - k
    let acc' := if pop5 r4 == need4 && subset5 f4 r4 then packRows 1 r1 r2 r3 r4 :: acc else acc
    enumR4 r1 r2 r3 f4 need4 acc' k

def enumR3 (r1 r2 p2 : Nat) (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 =>
    let r3 := 31 - k
    let p3 := p2 + pop5 r3
    let acc' :=
      if p3 ≤ 7 then
        let f4 := forcedRow4 r1 r2 r3
        let need4 := 8 - p3
        if pop5 f4 ≤ need4 then enumR4 r1 r2 r3 f4 need4 acc 31 else acc
      else acc
    enumR3 r1 r2 p2 acc' k

def enumR2 (r1 p1 : Nat) (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 =>
    let r2 := 31 - k
    let p2 := p1 + pop5 r2
    let acc' := if p2 ≤ 6 then enumR3 r1 r2 p2 acc 31 else acc
    enumR2 r1 p1 acc' k

def enumR1 (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k + 1 =>
    let r1 := 31 - k
    let p1 := pop5 r1
    let acc' := if p1 ≤ 5 then enumR2 r1 p1 acc 31 else acc
    enumR1 acc' k

/-- The complete list of all 2,790 row0-singleton 9-blockers (in forward ascending order). -/
def row0Enum : List Nat := (enumR1 [] 31).reverse

/-- Monotonicity of accumulator-based loops. -/
private theorem mem_enumR4_acc (r1 r2 r3 f4 need4 x : Nat) (acc : List Nat) (n : Nat)
    (hx : x ∈ acc) : x ∈ enumR4 r1 r2 r3 f4 need4 acc n := by
  induction n generalizing acc with
  | zero => exact hx
  | succ k ih =>
    unfold enumR4
    apply ih
    split
    · exact List.mem_cons_of_mem _ hx
    · exact hx

private theorem mem_enumR4_hit (r1 r2 r3 f4 need4 r4 : Nat) (acc : List Nat) (n : Nat)
    (hn : 31 - n < r4) (hr4 : r4 ≤ 31)
    (hcond : (pop5 r4 == need4 && subset5 f4 r4) = true) :
    packRows 1 r1 r2 r3 r4 ∈ enumR4 r1 r2 r3 f4 need4 acc n := by
  induction n generalizing acc with
  | zero => omega
  | succ k ih =>
    unfold enumR4
    by_cases hcur : r4 = 31 - k
    · subst hcur
      apply mem_enumR4_acc
      rw [hcond]; simp
    · exact ih _ (by omega)

private theorem mem_enumR3_acc (r1 r2 p2 x : Nat) (acc : List Nat) (n : Nat)
    (hx : x ∈ acc) : x ∈ enumR3 r1 r2 p2 acc n := by
  induction n generalizing acc with
  | zero => exact hx
  | succ k ih =>
    unfold enumR3
    apply ih
    split
    · dsimp only; split
      · exact mem_enumR4_acc _ _ _ _ _ _ _ _ hx
      · exact hx
    · exact hx

private theorem forcedRow4_lt (r1 r2 r3 : Nat) : forcedRow4 r1 r2 r3 < 32 := by
  have hsum : ∀ b0 b1 b2 b3 b4 : Bool,
      (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) < 32 := by decide
  exact hsum _ _ _ _ _

private theorem mem_enumR3_hit (r1 r2 p2 r3 r4 : Nat) (acc : List Nat) (n : Nat)
    (hn : 31 - n < r3) (hr3 : r3 ≤ 31) (hr4_lo : 1 ≤ r4) (hr4_hi : r4 ≤ 31)
    (hp3 : p2 + pop5 r3 ≤ 7)
    (hpop4 : pop5 r4 = 8 - (p2 + pop5 r3))
    (hsub : subset5 (forcedRow4 r1 r2 r3) r4 = true) :
    packRows 1 r1 r2 r3 r4 ∈ enumR3 r1 r2 p2 acc n := by
  induction n generalizing acc with
  | zero => omega
  | succ k ih =>
    unfold enumR3
    by_cases hcur : r3 = 31 - k
    · subst hcur
      apply mem_enumR3_acc
      have hf4_lt : forcedRow4 r1 r2 (31 - k) < 32 := forcedRow4_lt r1 r2 (31 - k)
      have hpf4 : pop5 (forcedRow4 r1 r2 (31 - k)) ≤ 8 - (p2 + pop5 (31 - k)) := by
        rw [← hpop4]; exact pop5_le_of_subset5 hf4_lt (by omega) hsub
      simp only [hp3, hpf4, ite_true]
      exact mem_enumR4_hit r1 r2 (31 - k) (forcedRow4 r1 r2 (31 - k)) (8 - (p2 + pop5 (31 - k))) r4 acc 31
        (by omega) hr4_hi (by simp [hpop4, hsub])
    · exact ih _ (by omega)

private theorem mem_enumR2_acc (r1 p1 x : Nat) (acc : List Nat) (n : Nat)
    (hx : x ∈ acc) : x ∈ enumR2 r1 p1 acc n := by
  induction n generalizing acc with
  | zero => exact hx
  | succ k ih =>
    unfold enumR2
    apply ih
    split
    · exact mem_enumR3_acc _ _ _ _ _ _ hx
    · exact hx

private theorem mem_enumR2_hit (r1 p1 r2 r3 r4 : Nat) (acc : List Nat) (n : Nat)
    (hn : 31 - n < r2) (hr2 : r2 ≤ 31)
    (hr3_lo : 1 ≤ r3) (hr3_hi : r3 ≤ 31) (hr4_lo : 1 ≤ r4) (hr4_hi : r4 ≤ 31)
    (hp2 : p1 + pop5 r2 ≤ 6) (hp3 : p1 + pop5 r2 + pop5 r3 ≤ 7)
    (hpop4 : pop5 r4 = 8 - (p1 + pop5 r2 + pop5 r3))
    (hsub : subset5 (forcedRow4 r1 r2 r3) r4 = true) :
    packRows 1 r1 r2 r3 r4 ∈ enumR2 r1 p1 acc n := by
  induction n generalizing acc with
  | zero => omega
  | succ k ih =>
    unfold enumR2
    by_cases hcur : r2 = 31 - k
    · subst hcur
      apply mem_enumR2_acc
      simp only [hp2, ite_true]
      exact mem_enumR3_hit r1 (31 - k) (p1 + pop5 (31 - k)) r3 r4 acc 31
        (by omega) hr3_hi hr4_lo hr4_hi hp3 hpop4 hsub
    · exact ih _ (by omega)

private theorem mem_enumR1_acc (x : Nat) (acc : List Nat) (n : Nat)
    (hx : x ∈ acc) : x ∈ enumR1 acc n := by
  induction n generalizing acc with
  | zero => exact hx
  | succ k ih =>
    unfold enumR1
    apply ih
    split
    · exact mem_enumR2_acc _ _ _ _ _ hx
    · exact hx

private theorem mem_enumR1_hit (r1 r2 r3 r4 : Nat) (acc : List Nat) (n : Nat)
    (hn : 31 - n < r1) (hr1 : r1 ≤ 31)
    (hr2_lo : 1 ≤ r2) (hr2_hi : r2 ≤ 31)
    (hr3_lo : 1 ≤ r3) (hr3_hi : r3 ≤ 31)
    (hr4_lo : 1 ≤ r4) (hr4_hi : r4 ≤ 31)
    (hp1 : pop5 r1 ≤ 5) (hp2 : pop5 r1 + pop5 r2 ≤ 6) (hp3 : pop5 r1 + pop5 r2 + pop5 r3 ≤ 7)
    (hpop4 : pop5 r4 = 8 - (pop5 r1 + pop5 r2 + pop5 r3))
    (hsub : subset5 (forcedRow4 r1 r2 r3) r4 = true) :
    packRows 1 r1 r2 r3 r4 ∈ enumR1 acc n := by
  induction n generalizing acc with
  | zero => omega
  | succ k ih =>
    unfold enumR1
    by_cases hcur : r1 = 31 - k
    · subst hcur
      apply mem_enumR1_acc
      simp only [hp1, ite_true]
      exact mem_enumR2_hit (31 - k) (pop5 (31 - k)) r2 r3 r4 acc 31
        (by omega) hr2_hi hr3_lo hr3_hi hr4_lo hr4_hi hp2 hp3 hpop4 hsub
    · exact ih _ (by omega)

/-- Completeness of `row0Enum`: EVERY 9-blocker `m` with `rowOf m 0 = 1` lies in `row0Enum`! -/
theorem mem_row0Enum {m : Nat} (hm : IsBlocker9 m) (hr0 : rowOf m 0 = 1) : m ∈ row0Enum := by
  obtain ⟨hmlt, hpop, hblk⟩ := hm
  have hpack := packRows_rowOf m hmlt
  rw [hr0] at hpack
  have h1 := rowOf_lt m 1; have h2 := rowOf_lt m 2; have h3 := rowOf_lt m 3; have h4 := rowOf_lt m 4
  have p1 := row_nonempty_of_blocks hmlt hblk 1 (by decide)
  have p2 := row_nonempty_of_blocks hmlt hblk 2 (by decide)
  have p3 := row_nonempty_of_blocks hmlt hblk 3 (by decide)
  have p4 := row_nonempty_of_blocks hmlt hblk 4 (by decide)
  have r1p : 1 ≤ rowOf m 1 := by cases h : rowOf m 1 with | zero => rw [h] at p1; exact absurd p1 (by decide) | succ _ => omega
  have r2p : 1 ≤ rowOf m 2 := by cases h : rowOf m 2 with | zero => rw [h] at p2; exact absurd p2 (by decide) | succ _ => omega
  have r3p : 1 ≤ rowOf m 3 := by cases h : rowOf m 3 with | zero => rw [h] at p3; exact absurd p3 (by decide) | succ _ => omega
  have r4p : 1 ≤ rowOf m 4 := by cases h : rowOf m 4 with | zero => rw [h] at p4; exact absurd p4 (by decide) | succ _ => omega
  unfold pop25 at hpop
  rw [hr0] at hpop
  have hp0 : pop5 1 = 1 := rfl
  rw [hp0] at hpop
  have hblk' : blocks25 (packRows 1 (rowOf m 1) (rowOf m 2) (rowOf m 3) (rowOf m 4)) = true := by rw [hpack]; exact hblk
  have hsub := forcedRow4_subset h1 h2 h3 hblk'
  rw [← hpack]
  unfold row0Enum
  rw [List.mem_reverse]
  exact mem_enumR1_hit (rowOf m 1) (rowOf m 2) (rowOf m 3) (rowOf m 4) [] 31 (by omega) (by omega) r2p (by omega)
    r3p (by omega) r4p (by omega) (by omega) (by omega) (by omega) (by omega) hsub

/-! ## Section 6: Pure-Kernel Verification of the 6 Orbits, S1135, and 2,759 Pairs -/

/-- Check every `(m, code)` pair in `zip row0Enum row0Wits` has valid `g ∈ GL(2,5)`,
    `t ∈ F_5^2`, `k < 6`, and `applyAGL g t (rep6At k) == m`. -/
def checkRow0Zip : List Nat → List Nat → Bool
  | [], [] => true
  | m :: ms, w :: ws =>
    let k := w % 6
    let rem := w / 6
    let tIdx := rem % 25
    let gIdx := rem / 25
    let g := glMat gIdx
    let t := decodeTr tIdx
    (k < 6 && gIdx < 480 && tIdx < 25 && g.valid && t.valid && applyAGL g t (rep6At k) == m)
    && checkRow0Zip ms ws
  | _, _ => false

theorem checkRow0Zip_sound : ∀ ms ws, checkRow0Zip ms ws = true →
    ∀ m ∈ ms, ∃ k < 6, ∃ g : Mat2, ∃ t : Vec2,
      g.valid = true ∧ t.valid = true ∧ applyAGL g t (rep6At k) = m := by
  intro ms
  induction ms with
  | nil => intro ws _ m hm; cases hm
  | cons m0 ms ih =>
    intro ws hc m hm
    cases ws with
    | nil => simp [checkRow0Zip] at hc
    | cons w ws =>
      simp only [checkRow0Zip, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨hk, _⟩, _⟩, hg⟩, ht⟩, heq⟩, hrest⟩
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact ⟨w % 6, hk, glMat (w / 6 / 25), decodeTr (w / 6 % 25), hg, ht, heq⟩
      · exact ih ws hrest m hmem

/-- Check that every `rep6At k` (`k < 6`) is `< 33554432` and all 480 `glMat` are valid! -/
def checkAllGL : Nat → Bool
  | 0 => true
  | n + 1 => (glMat n).valid && checkAllGL n

def checkGLToS (wits : List Nat) (k g : Nat) : Bool :=
  match wits with
  | [] => k == 6 && g == 0
  | w :: ws =>
    if k < 6 then
      let tIdx := w % 25
      let sIdx := w / 25
      let t := decodeTr tIdx
      let gm := applyAGL (glMat g) ⟨0, 0⟩ (rep6At k)
      (tIdx < 25 && sIdx < 1135 && t.valid && applyTr t gm == sCanonAt sIdx) &&
      if g + 1 < 480 then checkGLToS ws k (g + 1) else checkGLToS ws (k + 1) 0
    else false

def checkPairCov (wits : List Nat) (k j : Nat) : Bool :=
  match wits with
  | [] => k == 6 && j == 0
  | w :: ws =>
    if k < 6 then
      let t1Idx := w % 25
      let r1 := w / 25
      let t2Idx := r1 % 25
      let r2 := r1 / 25
      let gIdx := r2 % 480
      let pIdx := r2 / 480
      let g := glMat gIdx
      let t1 := decodeTr t1Idx
      let t2 := decodeTr t2Idx
      let p := pairAt pIdx
      (t1Idx < 25 && t2Idx < 25 && gIdx < 480 && pIdx < 2759 &&
       g.valid && t1.valid && t2.valid &&
       applyAGL g t1 (rep6At k) == rep6At k &&
       p.1 == rep6At k &&
       applyAGL g t2 (sCanonAt j) == p.2) &&
      if j + 1 < 1135 then checkPairCov ws k (j + 1) else checkPairCov ws (k + 1) 0
    else false

/-- Every valid `Mat2` appears in `glMat 0 .. glMat 479`! -/
def findGLIdx (g : Mat2) : Nat → Bool
  | 0 => false
  | n + 1 => (glMat n == g) || findGLIdx g n

def checkAllValidMatInTable : Bool :=
  let rec goA (a : Nat) : Bool :=
    let rec goB (b : Nat) : Bool :=
      let rec goC (c : Nat) : Bool :=
        let rec goD (d : Nat) : Bool :=
          let g : Mat2 := ⟨a, b, c, d⟩
          if g.valid then findGLIdx g 480 else true
        goD 0 && goD 1 && goD 2 && goD 3 && goD 4
      goC 0 && goC 1 && goC 2 && goC 3 && goC 4
    goB 0 && goB 1 && goB 2 && goB 3 && goB 4
  goA 0 && goA 1 && goA 2 && goA 3 && goA 4

set_option maxHeartbeats 160000000 in
theorem reps6_lt : ∀ k < 6, rep6At k < 33554432 := by
  intro k hk
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 160000000 in
theorem kernel_row0_cover : checkRow0Zip row0Enum row0Wits = true := by decide +kernel

set_option maxHeartbeats 160000000 in
theorem kernel_all_gl_valid : checkAllGL 480 = true := by decide +kernel

set_option maxHeartbeats 160000000 in
theorem kernel_all_valid_mat_in_table :
    ∀ a b c d : Fin 5,
      Mat2.valid ⟨a.val, b.val, c.val, d.val⟩ = true →
      findGLIdx ⟨a.val, b.val, c.val, d.val⟩ 480 = true := by decide +kernel

set_option maxHeartbeats 160000000 in
theorem kernel_gl_to_S : checkGLToS glToSWits 0 0 = true := by decide +kernel

set_option maxHeartbeats 160000000 in
theorem kernel_pair_cover : checkPairCov pairCoverWits 0 0 = true := by decide +kernel

/-! ## Section 7: Soundness Bridges & Main Orbit-Cover Theorems (Closing F-HOL-01) -/

private theorem findGLIdx_sound {g : Mat2} : ∀ n, findGLIdx g n = true → ∃ idx < n, glMat idx = g := by
  intro n
  induction n with
  | zero => intro h; simp [findGLIdx] at h
  | succ n ih =>
    intro h
    simp only [findGLIdx, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with heq | hprev
    · exact ⟨n, by omega, heq⟩
    · obtain ⟨idx, hlt, heq⟩ := ih hprev
      exact ⟨idx, by omega, heq⟩

theorem valid_mat_in_glTable {g : Mat2} (hg : g.valid = true) :
    ∃ idx < 480, glMat idx = g := by
  have htv := hg
  simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at htv
  rcases htv with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, _⟩
  rcases g with ⟨a, b, c, d⟩
  have h := kernel_all_valid_mat_in_table ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hg
  exact findGLIdx_sound 480 h

private theorem checkGLToS_sound : ∀ wits k0 g0, checkGLToS wits k0 g0 = true →
    ∀ k g, k < 6 → g < 480 → (k0 < k ∨ (k0 = k ∧ g0 ≤ g)) →
    ∃ t : Vec2, ∃ sIdx < 1135, t.valid = true ∧
      applyTr t (applyAGL (glMat g) ⟨0, 0⟩ (rep6At k)) = sCanonAt sIdx := by
  intro wits
  induction wits with
  | nil =>
    intro k0 g0 hc k g hk hg hord
    simp only [checkGLToS, Bool.and_eq_true, beq_iff_eq] at hc
    omega
  | cons w ws ih =>
    intro k0 g0 hc k g hk hg hord
    simp only [checkGLToS] at hc
    split at hc
    · rename_i hk0
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨_, hsIdx⟩, htv⟩, heq⟩, hrest⟩
      by_cases hcur : k = k0 ∧ g = g0
      · rw [hcur.1, hcur.2]
        exact ⟨decodeTr (w % 25), w / 25, hsIdx, htv, heq⟩
      · split at hrest
        · rename_i hg0
          exact ih k0 (g0 + 1) hrest k g hk hg (by omega)
        · rename_i hg0
          exact ih (k0 + 1) 0 hrest k g hk hg (by omega)
    · simp at hc

private theorem checkPairCov_sound : ∀ wits k0 j0, checkPairCov wits k0 j0 = true →
    ∀ k j, k < 6 → j < 1135 → (k0 < k ∨ (k0 = k ∧ j0 ≤ j)) →
    ∃ g : Mat2, ∃ t1 t2 : Vec2, ∃ pIdx < 2759,
      g.valid = true ∧ t1.valid = true ∧ t2.valid = true ∧
      applyAGL g t1 (rep6At k) = (pairAt pIdx).1 ∧
      applyAGL g t2 (sCanonAt j) = (pairAt pIdx).2 := by
  intro wits
  induction wits with
  | nil =>
    intro k0 j0 hc k j hk hj hord
    simp only [checkPairCov, Bool.and_eq_true, beq_iff_eq] at hc
    omega
  | cons w ws ih =>
    intro k0 j0 hc k j hk hj hord
    simp only [checkPairCov] at hc
    split at hc
    · rename_i hk0
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpIdx⟩, hgv⟩, ht1v⟩, ht2v⟩, hfix⟩, hp1⟩, hp2⟩, hrest⟩
      by_cases hcur : k = k0 ∧ j = j0
      · rw [hcur.1, hcur.2]
        let t1Idx := w % 25
        let r1 := w / 25
        let t2Idx := r1 % 25
        let r2 := r1 / 25
        let gIdx := r2 % 480
        let pIdx := r2 / 480
        refine ⟨glMat gIdx, decodeTr t1Idx, decodeTr t2Idx, pIdx, hpIdx, hgv, ht1v, ht2v, ?_, hp2⟩
        rw [hp1]; exact hfix
      · split at hrest
        · rename_i hj0
          exact ih k0 (j0 + 1) hrest k j hk hj (by omega)
        · rename_i hj0
          exact ih (k0 + 1) 0 hrest k j hk hj (by omega)
    · simp at hc

/-- **THEOREM 1 (Complete 6-Orbit Classification of 9-Blockers in AG(2,5)):**
    Every 9-point line blocker `m` in `AG(2,5)` maps under some `(g, t) ∈ AGL(2,5)`
    to one of the 6 canonical orbit representatives `rep6At k` (`k < 6`). -/
theorem every_blocker9_in_6_orbits {m : Nat} (hm : IsBlocker9 m) :
    ∃ k < 6, ∃ g : Mat2, ∃ t : Vec2,
      g.valid = true ∧ t.valid = true ∧ applyAGL g t m = rep6At k := by
  obtain ⟨t0, ht0v, hm0, hr0⟩ := exists_tr_row0 hm
  have hmem := mem_row0Enum hm0 hr0
  obtain ⟨k, hk, g1, t1, hg1, ht1, heq1⟩ := checkRow0Zip_sound row0Enum row0Wits kernel_row0_cover _ hmem
  have hsym := applyAGL_symm hg1 (reps6_lt k hk) heq1
  unfold applyTr at hsym
  rw [applyAGL_comp (by decide : Mat2.id.valid = true) (mat2_inv_valid hg1)] at hsym
  have hmul : g1.inv.mul Mat2.id = g1.inv := by
    have hgi := mat2_inv_valid hg1
    rcases h : g1.inv with ⟨a, b, c, d⟩; rw [h] at hgi
    simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at hgi
    simp only [Mat2.mul, Mat2.id]; congr 1 <;> omega
  rw [hmul] at hsym
  refine ⟨k, hk, g1.inv, addVec (mulVec g1.inv t0) (negVec (mulVec g1.inv t1)),
    mat2_inv_valid hg1, ?_, hsym⟩
  simp only [Vec2.valid, addVec, Bool.and_eq_true]
  exact ⟨decide_eq_true (Nat.mod_lt _ (by decide)), decide_eq_true (Nat.mod_lt _ (by decide))⟩

/-- **THEOREM 2 (Translation-Canonical Cover by `S1135`):**
    Every 9-point line blocker `m` in `AG(2,5)` translates into the exact
    1,135-element table `OrbitCover5Data.sCanonAt`. -/
theorem every_blocker9_translates_to_S1135 {m : Nat} (hm : IsBlocker9 m) :
    ∃ t : Vec2, ∃ sIdx < 1135, t.valid = true ∧ applyTr t m = sCanonAt sIdx := by
  obtain ⟨k, hk, g, t, hg, _, heq⟩ := every_blocker9_in_6_orbits hm
  have hback := applyAGL_symm hg hm.1 heq
  obtain ⟨gIdx, hgIdx, hgl⟩ := valid_mat_in_glTable (mat2_inv_valid hg)
  obtain ⟨tS, sIdx, hsIdx, htSv, heqS⟩ := checkGLToS_sound glToSWits 0 0 kernel_gl_to_S k gIdx hk hgIdx (by omega)
  rw [hgl] at heqS
  -- m = applyAGL g.inv t' (rep6At k) = applyTr t' (applyAGL g.inv (0,0) (rep6At k))
  let t' := negVec (mulVec g.inv t)
  have hm_eq : m = applyTr t' (applyAGL g.inv ⟨0, 0⟩ (rep6At k)) := by
    unfold applyTr
    rw [applyAGL_comp (mat2_inv_valid hg) (by decide : Mat2.id.valid = true)]
    have hid : Mat2.id.mul g.inv = g.inv := by
      have hgi := mat2_inv_valid hg
      rcases h : g.inv with ⟨a, b, c, d⟩; rw [h] at hgi
      simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at hgi
      simp only [Mat2.mul, Mat2.id]; congr 1 <;> omega
    have hv0 : addVec (mulVec Mat2.id ⟨0, 0⟩) t' = t' := by
      simp only [addVec, mulVec, Mat2.id, t', negVec]; congr 1 <;> omega
    rw [hid, hv0]
    exact hback.symm
  -- Apply translation `addVec (negVec t') tS` to `m`!
  let tFinal := addVec (negVec t') tS
  refine ⟨tFinal, sIdx, hsIdx, ?_, ?_⟩
  · simp only [Vec2.valid, tFinal, addVec, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  · rw [hm_eq]
    unfold applyTr at heqS ⊢
    rw [applyAGL_comp (by decide : Mat2.id.valid = true) (by decide : Mat2.id.valid = true)]
    have hid : Mat2.id.mul Mat2.id = Mat2.id := by decide
    have htv : addVec (mulVec Mat2.id t') tFinal = tS := by
      simp only [Vec2.valid, Bool.and_eq_true, decide_eq_true_eq] at htSv
      simp only [addVec, mulVec, Mat2.id, tFinal, negVec]
      congr 1 <;> omega
    rw [hid, htv]
    exact heqS

/-- **THEOREM 3 (Complete `F-HOL-01` Pair Orbit-Cover Theorem for `AG(3,5) = 70`):**
    For EVERY ordered pair `(A, B)` of 9-point line blockers in `AG(2,5)`,
    there exist a common linear map `g ∈ GL(2,5)`, independent translations
    `t1, t2 ∈ F_5^2`, and an index `pIdx < 2759` into the exact canonical pair
    table `OrbitCover5Data.pairAt` of `search.cpp` such that:
      `applyAGL g t1 A = (pairAt pIdx).1`  and  `applyAGL g t2 B = (pairAt pIdx).2`. -/
theorem every_pair9_in_2759_orbits {A B : Nat} (hA : IsBlocker9 A) (hB : IsBlocker9 B) :
    ∃ g : Mat2, ∃ t1 t2 : Vec2, ∃ pIdx < 2759,
      g.valid = true ∧ t1.valid = true ∧ t2.valid = true ∧
      applyAGL g t1 A = (pairAt pIdx).1 ∧
      applyAGL g t2 B = (pairAt pIdx).2 := by
  -- Step 1: Map A to rep6At k via (g1, u1)
  obtain ⟨k, hk, g1, u1, hg1, _, hA1⟩ := every_blocker9_in_6_orbits hA
  -- Step 2: Map B' = applyAGL g1 ⟨0, 0⟩ B into S1135 via translation u2!
  -- First note B' is also a 9-blocker (or even simpler: B maps to some rep6At k2 via (gB, tB),
  -- so applyAGL g1 (0,0) B = applyAGL (g1 * gB^-1) (...) (rep6At k2), which translates into S1135 via kernel_gl_to_S!)
  obtain ⟨k2, hk2, gB, tB, hgB, _, hB_rep⟩ := every_blocker9_in_6_orbits hB
  have hB_back := applyAGL_symm hgB hB.1 hB_rep
  let gComp := g1.mul gB.inv
  have hgComp : gComp.valid = true := mat2_mul_valid hg1 (mat2_inv_valid hgB)
  obtain ⟨gIdx, hgIdx, hgl⟩ := valid_mat_in_glTable hgComp
  obtain ⟨tS, sIdx, hsIdx, htSv, heqS⟩ := checkGLToS_sound glToSWits 0 0 kernel_gl_to_S k2 gIdx hk2 hgIdx (by omega)
  rw [hgl] at heqS
  -- Compute translation u2 so that applyAGL g1 u2 B = sCanonAt sIdx!
  let t' := negVec (mulVec gB.inv tB)
  let u2 := addVec (negVec (mulVec g1 t')) tS
  have hB_to_S : applyAGL g1 u2 B = sCanonAt sIdx := by
    rw [← hB_back, applyAGL_comp (mat2_inv_valid hgB) hg1]
    have hvec : addVec (mulVec g1 t') u2 = tS := by
      simp only [Vec2.valid, Bool.and_eq_true, decide_eq_true_eq] at htSv
      simp only [addVec, mulVec, u2, negVec]; congr 1 <;> omega
    rw [hvec]
    -- Compare applyAGL gComp tS (rep6At k2) with applyTr tS (applyAGL gComp ⟨0,0⟩ (rep6At k2))
    rw [← heqS]
    unfold applyTr
    rw [applyAGL_comp hgComp (by decide : Mat2.id.valid = true)]
    have hid : Mat2.id.mul gComp = gComp := by
      have hv := hgComp
      rcases h : gComp with ⟨a, b, c, d⟩; rw [h] at hv
      simp only [Mat2.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [Mat2.mul, Mat2.id]; congr 1 <;> omega
    have hv0 : addVec (mulVec Mat2.id ⟨0, 0⟩) tS = tS := by
      simp only [Vec2.valid, Bool.and_eq_true, decide_eq_true_eq] at htSv
      simp only [addVec, mulVec, Mat2.id]; congr 1 <;> omega
    rw [hid, hv0]
  -- Step 3: Apply stabilizer witness from kernel_pair_cover to (rep6At k, sCanonAt sIdx)!
  obtain ⟨g2, v1, v2, pIdx, hpIdx, hg2, _, _, hP1, hP2⟩ :=
    checkPairCov_sound pairCoverWits 0 0 kernel_pair_cover k sIdx hk hsIdx (by omega)
  let gTot := g2.mul g1
  let t1Tot := addVec (mulVec g2 u1) v1
  let t2Tot := addVec (mulVec g2 u2) v2
  refine ⟨gTot, t1Tot, t2Tot, pIdx, hpIdx, mat2_mul_valid hg2 hg1, ?_, ?_, ?_, ?_⟩
  · simp only [Vec2.valid, t1Tot, addVec, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  · simp only [Vec2.valid, t2Tot, addVec, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  · rw [← applyAGL_comp hg1 hg2, hA1]; exact hP1
  · rw [← applyAGL_comp hg1 hg2, hB_to_S]; exact hP2

#print axioms kernel_row0_cover
#print axioms kernel_gl_to_S
#print axioms kernel_pair_cover
#print axioms every_blocker9_in_6_orbits
#print axioms every_blocker9_translates_to_S1135
#print axioms every_pair9_in_2759_orbits
end OrbitCover5
