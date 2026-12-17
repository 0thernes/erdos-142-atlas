import Rows

/-!
# A finite certificate for the two signs

Work in doubled coordinates, translated and relabelled so the two closed
intervals are [0,x] and [2q−y,q+z]. Multiply by 12 to clear denominators.
The theorem below certifies explicit witnesses, without requiring a solver
or a floating point calculation at replay time. In each case the step
is one of the lower bounds (lower j − upper i)/(j−i), with the starting
point fixed by equality at the endpoints. The branch hypotheses and
all ten endpoint tests are checked by integer arithmetic.
-/

namespace Geometry

set_option maxHeartbeats 2000000

private theorem fiveIndices {i : Nat} (h : i ≤ 4) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

structure Path (q x y z : Nat) where
  a : Nat
  b : Nat
  h : Nat → Nat
  hb : b ≤ 12*q
  lo : ∀ i : Nat, i ≤ 4 →
    12 * (h i + h i % 2) * q ≤ a + i*b + (if h i % 2 = 0 then 0 else 12*y)
  hi : ∀ i : Nat, i ≤ 4 →
    a + i*b ≤ 12 * h i * q + (if h i % 2 = 0 then 12*x else 12*z)

variable {q x y z : Nat}

/-- Only the three unit bounds and the strict density test are needed. -/
structure Domain (q x y z : Nat) : Prop where
  hx : x ≤ q
  hy : y ≤ q
  hz : z ≤ q
  hd : 11*q < 5*(x+y+z)

def Plus (q x y z : Nat) : Prop :=
  ∃ p : Path q x y z, 2 * (p.h 2 % 2) < p.h 0 % 2 + p.h 4 % 2

def Minus (q x y z : Nat) : Prop :=
  ∃ p : Path q x y z, p.h 0 % 2 + p.h 4 % 2 < 2 * (p.h 2 % 2)

private theorem path00001 (D : Domain q x y z)
    (h0 : 4*x + 3*y ≥ 6*q) : Plus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  -- Bind the upper endpoint at 3 and the lower endpoint at 4.
  obtain ⟨a, ha⟩ : ∃ a : Nat, a + (72*q) = 48*x + 36*y := ⟨(48*x + 36*y) - (72*q), by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
  refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | _ => 1), by omega, ?_, ?_⟩, ?_⟩
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · simp

private theorem path12222 (D : Domain q x y z)
    (h0 : x + 3*z ≥ 3*q) : Plus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  -- Bind the upper endpoint at 0 and the lower endpoint at 1.
  let a := 12*z + 12*q
  obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*z) = 12*q := ⟨(12*q) - (12*z), by omega⟩
  refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · simp

private theorem path12234 (D : Domain q x y z)
    (h0 : 3*z ≥ q)
    (h1 : 3*x + 3*y ≥ 4*q)
    (h2 : 2*x + y ≥ 2*q)
    (h3 : 3*x ≥ 2*q) : Plus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  by_cases ht0 : 3*q ≥ 4*y + 1*z ∧ 12*x + 8*y ≥ 4*z + 12*q ∧ 6*x ≥ 4*y + 4*z
  · -- Bind the upper endpoint at 0 and the lower endpoint at 3.
    let a := 12*z + 12*q
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (4*y + 4*z) = 12*q := ⟨(12*q) - (4*y + 4*z), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 4), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp
  by_cases ht1 : 12*x + 12*y ≥ 3*z + 15*q ∧ 6*x ≥ 3*z + 3*q
  · -- Bind the upper endpoint at 0 and the lower endpoint at 4.
    let a := 12*z + 12*q
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (3*z) = 9*q := ⟨(9*q) - (3*z), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 4), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp
  by_cases ht2 : 12*q ≥ 6*x + 12*y
  · -- Bind the upper endpoint at 2 and the lower endpoint at 3.
    obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 36*x + 24*y := ⟨(36*x + 24*y) - (24*q), by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 4), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp
  · -- Bind the upper endpoint at 2 and the lower endpoint at 4.
    let a := 24*x
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (6*x) = 12*q := ⟨(12*q) - (6*x), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 4), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp

private theorem path11222 (D : Domain q x y z)
    (h0 : y + 2*z ≥ 2*q)
    (h2 : x + 2*z ≥ 2*q) : Plus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  -- Bind the upper endpoint at 1 and the lower endpoint at 2.
  let a := 24*z
  obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*z) = 12*q := ⟨(12*q) - (12*z), by omega⟩
  refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · simp

private theorem path11233 (D : Domain q x y z)
    (h0 : 3*y + 3*z ≥ 5*q)
    (h1 : x + 2*y + z ≥ 3*q)
    (h2 : 3*x + 3*y ≥ 4*q)
    (h3 : 4*x + 5*y + z ≥ 7*q) : Plus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  by_cases ht2 : 12*x + 6*y ≥ 6*z + 6*q
  · -- Bind the upper endpoint at 1 and the lower endpoint at 3.
    obtain ⟨a, ha⟩ : ∃ a : Nat, a + (6*q) = 6*y + 18*z := ⟨(6*y + 18*z) - (6*q), by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (6*y + 6*z) = 18*q := ⟨(18*q) - (6*y + 6*z), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 3), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp
  · -- Bind the upper endpoint at 2 and the lower endpoint at 3.
    obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 36*x + 24*y := ⟨(36*x + 24*y) - (24*q), by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 3), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp

private theorem path11223 (D : Domain q x y z)
    (h0 : y + 2*z ≥ 2*q)
    (h1 : 2*y + 2*z ≥ 3*q)
    (h2 : x + 2*y + z ≥ 3*q)
    (h3 : 2*x + 2*y ≥ 3*q)
    (h4 : 2*x + y ≥ 2*q) : Plus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  by_cases ht2 : 12*x + 8*y ≥ 4*z + 12*q
  · -- Bind the upper endpoint at 1 and the lower endpoint at 4.
    let a := 4*y + 16*z
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (4*y + 4*z) = 12*q := ⟨(12*q) - (4*y + 4*z), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 3), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp
  · -- Bind the upper endpoint at 3 and the lower endpoint at 4.
    obtain ⟨a, ha⟩ : ∃ a : Nat, a + (48*q) = 48*x + 36*y := ⟨(48*x + 36*y) - (48*q), by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 3), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp

private theorem path12233 (D : Domain q x y z)
    (h0 : 2*z ≥ q)
    (h1 : y + 2*z ≥ 2*q)
    (h2 : 2*y + 2*z ≥ 3*q)
    (h3 : 3*x + 3*y ≥ 4*q)
    (h5 : 2*x + y ≥ 2*q)
    (h7 : x + 2*y + z ≥ 3*q) : Plus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  by_cases ht2 : 12*x + 8*y ≥ 4*z + 12*q
  · -- Bind the upper endpoint at 0 and the lower endpoint at 3.
    let a := 12*z + 12*q
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (4*y + 4*z) = 12*q := ⟨(12*q) - (4*y + 4*z), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 3), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp
  · -- Bind the upper endpoint at 2 and the lower endpoint at 3.
    obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 36*x + 24*y := ⟨(36*x + 24*y) - (24*q), by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 3), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp

private theorem path01111 (D : Domain q x y z)
    (h0 : 3*x + 4*y + z ≥ 7*q) : Minus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  -- Bind the upper endpoint at 0 and the lower endpoint at 1.
  let a := 12*x
  obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
  refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | _ => 1), by omega, ?_, ?_⟩, ?_⟩
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · simp

private theorem path11122 (D : Domain q x y z)
    (h0 : y + 3*z ≥ 3*q) : Minus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  -- Bind the upper endpoint at 2 and the lower endpoint at 3.
  obtain ⟨a, ha⟩ : ∃ a : Nat, a + (12*q) = 36*z := ⟨(36*z) - (12*q), by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*z) = 12*q := ⟨(12*q) - (12*z), by omega⟩
  refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · simp

private theorem path00111 (D : Domain q x y z)
    (h0 : 2*x + y ≥ 2*q)
    (h2 : 2*x + 3*y + z ≥ 5*q) : Minus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  -- Bind the upper endpoint at 1 and the lower endpoint at 2.
  obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 24*x + 12*y := ⟨(24*x + 12*y) - (24*q), by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
  refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | _ => 1), by omega, ?_, ?_⟩, ?_⟩
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · simp

private theorem path00122 (D : Domain q x y z)
    (h0 : 2*x + y ≥ 2*q)
    (h2 : 3*x + 3*y ≥ 4*q)
    (h3 : 3*x ≥ 2*q)
    (h4 : 3*z ≥ q) : Minus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  by_cases ht2 : 12*q ≥ 6*x + 12*y
  · by_cases ht4 : 12*z + 12*q ≥ 12*x + 12*y
    · -- Bind the upper endpoint at 1 and the lower endpoint at 2.
      obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 24*x + 12*y := ⟨(24*x + 12*y) - (24*q), by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
      refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · simp
    · -- Bind the upper endpoint at 2 and the lower endpoint at 3.
      obtain ⟨a, ha⟩ : ∃ a : Nat, a + (12*q) = 36*z := ⟨(36*z) - (12*q), by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*z) = 12*q := ⟨(12*q) - (12*z), by omega⟩
      refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · simp
  · by_cases ht4 : 12*z ≥ 6*x
    · -- Bind the upper endpoint at 1 and the lower endpoint at 3.
      obtain ⟨a, ha⟩ : ∃ a : Nat, a + (12*q) = 18*x := ⟨(18*x) - (12*q), by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, b + (6*x) = 12*q := ⟨(12*q) - (6*x), by omega⟩
      refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · simp
    · -- Bind the upper endpoint at 2 and the lower endpoint at 3.
      obtain ⟨a, ha⟩ : ∃ a : Nat, a + (12*q) = 36*z := ⟨(36*z) - (12*q), by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*z) = 12*q := ⟨(12*q) - (12*z), by omega⟩
      refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · simp

private theorem path00123 (D : Domain q x y z)
    (h0 : 4*x + y ≥ 4*q)
    (h1 : 2*x + 2*y + 3*z ≥ 5*q)
    (h2 : 2*x + y + z ≥ 3*q)
    (h3 : y + 2*z ≥ 2*q) : Minus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  by_cases ht2 : 2*y + 6*z ≥ 4*x + 2*q
  · -- Bind the upper endpoint at 1 and the lower endpoint at 4.
    obtain ⟨a, ha⟩ : ∃ a : Nat, a + (16*q) = 16*x + 4*y := ⟨(16*x + 4*y) - (16*q), by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (4*x + 4*y) = 16*q := ⟨(16*q) - (4*x + 4*y), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 3), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp
  · -- Bind the upper endpoint at 2 and the lower endpoint at 4.
    obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 12*y + 24*z := ⟨(12*y + 24*z) - (24*q), by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (6*y + 6*z) = 18*q := ⟨(18*q) - (6*y + 6*z), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 3), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp

private theorem path00112 (D : Domain q x y z)
    (h0 : 2*x + y ≥ 2*q)
    (h1 : 3*x + 3*y + z ≥ 5*q)
    (h3 : x + 2*y + z ≥ 3*q)
    (h4 : 3*x + 3*y ≥ 4*q)
    (h5 : 2*x ≥ q)
    (h6 : x + 3*y + 3*z ≥ 5*q)
    (h7 : 2*z ≥ q)
    (h8 : y + 2*z ≥ 2*q) : Minus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  by_cases ht2 : 16*q ≥ 8*x + 12*y
  · by_cases ht4 : 12*z + 12*q ≥ 12*x + 12*y
    · -- Bind the upper endpoint at 1 and the lower endpoint at 2.
      obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 24*x + 12*y := ⟨(24*x + 12*y) - (24*q), by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*x + 12*y) = 24*q := ⟨(24*q) - (12*x + 12*y), by omega⟩
      refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · simp
    · -- Bind the upper endpoint at 3 and the lower endpoint at 4.
      obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 48*z := ⟨(48*z) - (24*q), by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*z) = 12*q := ⟨(12*q) - (12*z), by omega⟩
      refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · simp
  · by_cases ht4 : 12*z ≥ 4*x + 4*q
    · -- Bind the upper endpoint at 1 and the lower endpoint at 4.
      obtain ⟨a, ha⟩ : ∃ a : Nat, a + (8*q) = 16*x := ⟨(16*x) - (8*q), by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, b + (4*x) = 8*q := ⟨(8*q) - (4*x), by omega⟩
      refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · simp
    · -- Bind the upper endpoint at 3 and the lower endpoint at 4.
      obtain ⟨a, ha⟩ : ∃ a : Nat, a + (24*q) = 48*z := ⟨(48*z) - (24*q), by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, b + (12*z) = 12*q := ⟨(12*q) - (12*z), by omega⟩
      refine ⟨⟨a, b, (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | _ => 2), by omega, ?_, ?_⟩, ?_⟩
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
      · simp

private theorem path12344 (D : Domain q x y z)
    (h0 : x + 2*y + z ≥ 3*q)
    (h1 : 2*x + y + z ≥ 3*q)
    (h2 : 3*x + 3*y + 2*z ≥ 6*q)
    (h3 : 3*x + z ≥ 3*q)
    (h5 : 2*x + y ≥ 2*q)
    (h6 : 3*x ≥ 2*q) : Minus q x y z := by
  rcases D with ⟨hx, hy, hz, hd⟩
  by_cases ht2 : 6*q ≥ 6*y + 2*z
  · -- Bind the upper endpoint at 0 and the lower endpoint at 2.
    let a := 12*z + 12*q
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (6*y + 6*z) = 18*q := ⟨(18*q) - (6*y + 6*z), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 4), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp
  · -- Bind the upper endpoint at 0 and the lower endpoint at 3.
    let a := 12*z + 12*q
    obtain ⟨b, hb⟩ : ∃ b : Nat, b + (4*z) = 12*q := ⟨(12*q) - (4*z), by omega⟩
    refine ⟨⟨a, b, (fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 4), by omega, ?_, ?_⟩, ?_⟩
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · intro i hi; rcases fiveIndices hi with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    · simp

theorem positivePath (D : Domain q x y z) : Plus q x y z := by
  have ⟨hx, hy, hz, hd⟩ := D
  by_cases ht0 : 4*x + 3*y ≥ 6*q
  · exact path00001 D (by omega)
  · by_cases ht1 : x + 3*z ≥ 3*q
    · exact path12222 D (by omega)
    · by_cases ht2 : 3*x + 3*y ≥ 4*q
      · by_cases ht3 : 2*x + y ≥ 2*q
        · by_cases ht4 : 3*x ≥ 2*q
          · exact path12234 D (by omega) (by omega) (by omega) (by omega)
          · by_cases ht5 : x + y + 4*z ≥ 4*q
            · by_cases ht6 : x + 2*z ≥ 2*q
              · exact path11222 D (by omega) (by omega)
              · by_cases ht7 : 2*x + y ≥ 2*q
                · exact path12233 D (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact path11233 D (by omega) (by omega) (by omega) (by omega)
            · exact path11223 D (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases ht4 : x + 2*z ≥ 2*q
          · exact path11222 D (by omega) (by omega)
          · exact path11233 D (by omega) (by omega) (by omega) (by omega)
      · exact path11222 D (by omega) (by omega)

theorem negativePath (D : Domain q x y z) : Minus q x y z := by
  have ⟨hx, hy, hz, hd⟩ := D
  by_cases ht0 : 3*x + 4*y + z ≥ 7*q
  · exact path01111 D (by omega)
  · by_cases ht1 : y + 3*z ≥ 3*q
    · exact path11122 D (by omega)
    · by_cases ht2 : 4*x + 4*y + z ≥ 7*q
      · by_cases ht3 : 2*x + 3*y + z ≥ 5*q
        · exact path00111 D (by omega) (by omega)
        · by_cases ht4 : 3*x + 3*y ≥ 4*q
          · by_cases ht5 : 3*x ≥ 2*q
            · by_cases ht6 : 3*z ≥ q
              · exact path00122 D (by omega) (by omega) (by omega) (by omega)
              · exact path12344 D (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact path00112 D (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact path00123 D (by omega) (by omega) (by omega) (by omega)
      · by_cases ht3 : 3*x + 3*y ≥ 4*q
        · by_cases ht4 : 3*x ≥ 2*q
          · exact path00122 D (by omega) (by omega) (by omega) (by omega)
          · exact path00112 D (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact path00123 D (by omega) (by omega) (by omega) (by omega)

end Geometry
