-- Standalone file, including the earlier SA2 algebra and both SA3 duals.
-- Arithmetic over scaled integer profiles. The affine-limit argument and
-- the universal arrangement proof are given in the accompanying manuscript.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, Independent Researcher, Spokane, Washington
-- ORCID 0009-0006-8168-9648
-- Elimination for the affine projection. All quantities are scaled integers.
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Interval142

def num (k : Int) := (k-1)*(k*k-3*k+3)
def den (k : Int) := k*k*k-3*k*k+5*k-2
def F (k b : Int) := (k-3)*b
def G (k a b : Int) := (2*k-3)*b-(k-2)*a
def H (k m a b : Int) := (k-1)*m-(3*k-2)*a+(3*k-1)*b
def U (k a b : Int) := (k-2)*G k a b-(k-1)*F k b
def L (k m a b : Int) := (k-1)*H k m a b-k*G k a b

theorem eliminate (k m a b : Int) :
    (k*k-3*k+3)*L k m a b - (k*k-k+1)*U k a b =
    (k-1)*(num k*m-den k*a) := by
  unfold U L F G H num den
  grind

/-- A and B are the tail sums of the two parities, after centering.
The last two conditions are the two rectangle inequalities. -/
theorem oddGrids (h u l A B : Int) (hh : 0 < h) (tail : 0 ≤ A+B)
    (grid1 : 3*h*u+A ≤ 2*h*l) (grid2 : 2*(h*u+B) ≤ 2*h*l) :
    4*u ≤ 3*l := by
  apply Int.le_of_mul_le_mul_left _ hh
  have he : h*(4*u) = 4*(h*u) := by grind
  have hf : h*(3*l) = 3*(h*l) := by grind
  have hg : 3*h*u = 3*(h*u) := by grind
  have hi : 2*h*l = 2*(h*l) := by grind
  omega

/-- Two interleaved progressions in the even case. -/
theorem evenGrid (k u l s : Int) (lo : (k-1)*u ≤ s)
    (hi : s ≤ l-u) : k*u ≤ l := by
  rw [Int.sub_mul, Int.one_mul] at lo
  omega

/-- Unnormalized centered projection of the lifted edge constraints.
No integrality of real LP solutions is presumed. Rational data are scaled. -/
def Bound (k u l : Int) : Prop :=
  0 ≤ l ∧ ((k = 3 ∧ 3*u ≤ l) ∨ (k = 5 ∧ 11*u ≤ 3*l) ∨
    (k = 7 ∧ 20*u ≤ 8*l) ∨ (4 ≤ k ∧ k*u ≤ l) ∨ (9 ≤ k ∧ 4*u ≤ 3*l))

theorem strictMargin (k u l : Int) (p : Bound k u l) :
    l ≤ 4*((k*k-3*k+3)*l-(k*k-k+1)*u) := by
  rcases p with ⟨hl, ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hk,h⟩ | ⟨hk,h⟩⟩
  · omega
  · omega
  · omega
  · have t : 0 ≤ l-2*u := by
      by_cases hu : 0 ≤ u
      · have hx := Int.mul_nonneg (show 0 ≤ k-2 by omega) hu
        rw [Int.sub_mul] at hx
        omega
      · omega
    have q : 0 ≤ k*k-k+1 := by
      have hn := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k-1 by omega)
      rw [Int.mul_sub, Int.mul_one] at hn
      omega
    have r : 0 ≤ 2*k*k-10*k+9 := by
      have hn := Int.mul_nonneg (show 0 ≤ k-4 by omega) (show 0 ≤ 2*k-2 by omega)
      have hx : (k-4)*(2*k-2) = 2*k*k-10*k+8 := by grind
      omega
    have hx := Int.mul_nonneg q t
    have hy := Int.mul_nonneg r hl
    have hz : 4*((k*k-3*k+3)*l-(k*k-k+1)*u)-l =
        2*((k*k-k+1)*(l-2*u))+(2*k*k-10*k+9)*l := by grind
    omega
  · have q : 0 ≤ k*k-k+1 := by
      have hn := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k-1 by omega)
      rw [Int.mul_sub, Int.mul_one] at hn
      omega
    have r : 0 ≤ k*k-9*k+8 := by
      have hn := Int.mul_nonneg (show 0 ≤ k-9 by omega) (show 0 ≤ k by omega)
      rw [Int.sub_mul] at hn
      omega
    have hx := Int.mul_nonneg q (show 0 ≤ 3*l-4*u by omega)
    have hy := Int.mul_nonneg r hl
    have hz : 4*((k*k-3*k+3)*l-(k*k-k+1)*u)-l =
        (k*k-k+1)*(3*l-4*u)+(k*k-9*k+8)*l := by grind
    omega

theorem projectionUpper (k m a b : Int) (hk : 3 ≤ k) (_hm : 0 < m)
    (p : Bound k (U k a b) (L k m a b)) :
    den k*a ≤ num k*m ∧
    L k m a b ≤ 4*((k-1)*(num k*m-den k*a)) := by
  have H1 := strictMargin _ _ _ p
  rw [eliminate] at H1
  have H2 := p.1
  refine ⟨?_, H1⟩
  apply Int.le_of_mul_le_mul_left _ (show 0 < k-1 by omega)
  rw [Int.mul_sub] at H1
  omega

theorem attained (k : Int) (hk : 3 ≤ k) :
    0 < den k ∧
    U k (num k) ((k-1)*(k-2)*(k-2)) = 0 ∧
    L k (den k) (num k) ((k-1)*(k-2)*(k-2)) = 0 := by
  have hp := Int.mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ k-2 by omega)
  have hq := Int.mul_nonneg hp (show 0 ≤ k-3 by omega)
  have hd : den k = 1+3*(k-1)+3*((k-1)*(k-2))+(k-1)*(k-2)*(k-3) := by
    unfold den
    grind
  refine ⟨by omega, ?_, ?_⟩
  · unfold U F G num
    grind
  · unfold L G H num den
    grind

#print axioms eliminate
#print axioms oddGrids
#print axioms evenGrid
#print axioms projectionUpper
#print axioms attained
end Interval142


-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue | ORCID 0009-0006-8168-9648
-- Independent Researcher, Spokane, Washington
-- Lean 4, core only. This file concerns the finite dual, not the global
-- primal enumeration. The latter is carried out separately in VerifySA3.mjs.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

namespace SA3Five

/-- Scaled integer coordinates of an affine-invariant profile.
    The second gap of a quadruple stays in the middle under reflection. -/
structure Profile where
  mass : Int
  a : Int
  b : Int
  tri : Nat → Nat → Int
  quad : Nat → Nat → Nat → Int

def put (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js else if i = j then j :: js else j :: put i js

def support : List Nat → List Nat
  | [] => []
  | i :: rest => put i (support rest)

def ap (i j k : Nat) : Bool := (j-i == k-j)

def moment (w : Profile) (S : List Nat) : Int :=
  match support S with
  | [] => w.mass
  | [_] => w.a
  | [_,_] => w.b
  | [i,j,k] =>
    if ap i j k then 0 else
      let p := j-i
      let q := k-j
      let g := Nat.gcd p q
      w.tri (min p q / g) (max p q / g)
  | [i,j,k,l] =>
    if ap i j k || ap i j l || ap i k l || ap j k l then 0 else
      let p := j-i
      let q := k-j
      let r := l-k
      let g := Nat.gcd (Nat.gcd p q) r
      w.quad (min p r / g) (q / g) (max p r / g)
  | _ => 0

def row (w : Profile) (x d : Nat) (P : List Nat) : List Nat → Int
  | [] => 2 * moment w P - moment w (x :: P) -
      moment w ((x+d) :: P) - moment w ((x+2*d) :: P)
  | j :: js => row w x d P js - row w x d (j :: P) js

/-- Only a necessary part of feasibility is used by the upper certificate. -/
def Rows (N : Nat) (w : Profile) : Prop :=
  ∀ (x d : Nat) (P Q : List Nat), 0 < d → x + 2*d < N →
    P.length + Q.length ≤ 3 → (∀ i ∈ P ++ Q, i < N) → 0 ≤ row w x d P Q

def residual (w : Profile) : Int :=
  4 * (w.tri 1 4 + w.tri 1 9 + w.tri 1 10) + 3 * w.tri 1 5 -
  5 * (w.tri 1 6 + w.tri 2 7 + w.tri 3 4)

def certificate (w : Profile) : Int :=
  13 * row w 2 1 [2] [0,1] +
  2 * row w 6 1 [8] [0,4] +
  4 * row w 9 1 [10] [0,5] +
  1 * row w 0 5 [] [1,7,8] +
  4 * row w 3 3 [0,2,9] [] +
  1 * row w 2 2 [0,6] [5] +
  4 * row w 0 3 [0,1,4] [] +
  4 * row w 2 5 [] [0,3,9] +
  1 * row w 0 5 [1,7,8] []

-- Each of these is a definitional calculation of a lifted row.
theorem expand0 (w : Profile) : row w 2 1 [2] [0,1] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - 0 - w.tri 1 2)) - ((2 * w.b - w.b - w.tri 1 2 - 0) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand1 (w : Profile) : row w 6 1 [8] [0,4] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - 0 - w.tri 1 3 - w.b)) - ((2 * w.b - w.tri 1 3 - w.tri 1 7 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand2 (w : Profile) : row w 9 1 [10] [0,5] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 1 4 - w.b - w.tri 1 5)) - ((2 * w.b - w.tri 1 9 - w.b - w.tri 1 10) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand3 (w : Profile) : row w 0 5 [] [1,7,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 4 - w.tri 2 7)) - ((2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6)))) := by rfl

theorem expand4 (w : Profile) : row w 3 3 [0,2,9] [] =
    (2 * w.tri 2 7 - w.quad 2 1 6 - w.quad 2 4 3 - w.tri 2 7) := by rfl

theorem expand5 (w : Profile) : row w 2 2 [0,6] [5] =
    ((2 * w.b - w.tri 1 2 - w.tri 1 2 - w.b) - (2 * w.tri 1 5 - w.quad 1 3 2 - 0 - w.tri 1 5)) := by rfl

theorem expand6 (w : Profile) : row w 0 3 [0,1,4] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 2 1 - w.quad 1 3 2) := by rfl

theorem expand7 (w : Profile) : row w 2 5 [] [0,3,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 2 7 - w.tri 1 3)) - ((2 * w.b - w.tri 1 2 - w.tri 3 4 - w.tri 1 3) - (2 * w.tri 1 2 - w.quad 2 1 6 - w.quad 2 4 3 - w.quad 1 2 1)))) := by rfl

theorem expand8 (w : Profile) : row w 0 5 [1,7,8] [] =
    (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6) := by rfl

theorem identity (w : Profile) :
    certificate w + 3 * w.quad 1 3 2 =
      10 * w.mass - 26 * w.a + residual w := by
  unfold certificate residual
  rw [expand0, expand1, expand2, expand3, expand4, expand5, expand6, expand7, expand8]
  omega

theorem certificate_nonneg (w : Profile) (N : Nat) (hN : 13 ≤ N) (h : Rows N w) :
    0 ≤ certificate w := by
  have h0 := h 2 1 [2] [0,1] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h1 := h 6 1 [8] [0,4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h2 := h 9 1 [10] [0,5] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h3 := h 0 5 [] [1,7,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h4 := h 3 3 [0,2,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h5 := h 2 2 [0,6] [5] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h6 := h 0 3 [0,1,4] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h7 := h 2 5 [] [0,3,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h8 := h 0 5 [1,7,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  unfold certificate
  exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 13) h0)
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h1))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h2))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h3))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h4))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h5))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h6))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h7))
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h8))

theorem obstruction (w : Profile) (N : Nat) (hN : 13 ≤ N) (h : Rows N w) :
    26 * w.a + 3 * w.quad 1 3 2 ≤ 10 * w.mass + residual w := by
  have h₁ := certificate_nonneg w N hN h
  have h₂ := identity w
  omega

theorem upper (w : Profile) (N : Nat) (hN : 13 ≤ N) (h : Rows N w)
    (hq : 0 ≤ w.quad 1 3 2) (hr : residual w ≤ 0) :
    13 * w.a ≤ 5 * w.mass := by
  have h₁ := obstruction w N hN h
  omega

theorem seven_equal (w : Profile) (c : Int)
    (h1 : w.tri 1 4 = c) (h2 : w.tri 1 9 = c) (h3 : w.tri 1 10 = c)
    (h4 : w.tri 1 5 = c) (h5 : w.tri 1 6 = c) (h6 : w.tri 2 7 = c)
    (h7 : w.tri 3 4 = c) : residual w = 0 := by
  unfold residual
  omega

-- Only the entries used by the nine rows. The complete table lives in
-- VerifySA3.mjs. No global feasibility is asserted for this projection.
def projection : Profile where
  mass := 416
  a := 160
  b := 50
  tri i j := match i, j with
    | 1, 2 => 20
    | 1, 3 => 12
    | 1, 7 => 16
    | _, _ => 10
  quad i j k := match i, j, k with
    | 1, 6, 1 => 9
    | 1, 2, 4 => 6
    | 2, 1, 6 => 5
    | 2, 4, 3 => 5
    | 1, 2, 1 => 12
    | _, _, _ => 0

theorem tight :
    row projection 2 1 [2] [0,1] = 0 ∧
    row projection 6 1 [8] [0,4] = 0 ∧
    row projection 9 1 [10] [0,5] = 0 ∧
    row projection 0 5 [] [1,7,8] = 0 ∧
    row projection 3 3 [0,2,9] [] = 0 ∧
    row projection 2 2 [0,6] [5] = 0 ∧
    row projection 0 3 [0,1,4] [] = 0 ∧
    row projection 2 5 [] [0,3,9] = 0 ∧
    row projection 0 5 [1,7,8] [] = 0 ∧
    residual projection = 0 ∧ projection.quad 1 3 2 = 0 ∧
    13 * projection.a = 5 * projection.mass ∧
    53 * projection.mass < 138 * projection.a := by decide

#print axioms identity
#print axioms obstruction
#print axioms upper
#print axioms seven_equal
#print axioms tight
end SA3Five

namespace SA3Five
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
def globalCert (w : Profile) : Int :=
  268 * row w 0 15 [] [12,14,18] +
  800 * row w 1 3 [4] [0,8] +
  452 * row w 0 5 [1,7,8] [] +
  380 * row w 0 9 [0,6,8] [] +
  170 * row w 5 2 [7] [0,14] +
  452 * row w 0 5 [] [1,7,8] +
  890 * row w 5 1 [6] [0,12] +
  464 * row w 0 3 [0,1,4] [] +
  1286 * row w 0 1 [0] [4,8] +
  340 * row w 1 4 [] [0,6,8] +
  7764 * row w 0 1 [2] [3,4] +
  156 * row w 0 1 [0,3] [9] +
  142 * row w 2 3 [5] [0,10] +
  1116 * row w 2 5 [] [0,3,9] +
  14 * row w 0 2 [4,5,12] [] +
  200 * row w 0 6 [] [3,5,9] +
  340 * row w 0 3 [0,2,8] [] +
  408 * row w 0 1 [0,6] [4] +
  636 * row w 0 3 [] [8,9,12] +
  340 * row w 0 1 [0,6,8] [] +
  636 * row w 0 3 [3,4,12] [] +
  636 * row w 0 2 [0] [9,18] +
  256 * row w 0 3 [0,4,9] [] +
  14 * row w 0 6 [0] [7,14] +
  1540 * row w 0 3 [0,2,9] [] +
  224 * row w 0 9 [0,6] [2] +
  14 * row w 0 11 [] [2,6,8] +
  14 * row w 0 11 [] [4,12,16] +
  28 * row w 0 5 [0] [8,16] +
  7 * row w 4 3 [7] [0,14] +
  28 * row w 0 3 [0] [7,14] +
  28 * row w 0 3 [6] [10,14] +
  28 * row w 0 11 [0,14,16] [] +
  14 * row w 3 4 [7] [0,14] +
  28 * row w 0 13 [] [4,10,12] +
  28 * row w 0 10 [] [4,6,9]

theorem evalRow0 (w : Profile) : row w 0 15 [] [12,14,18] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 1 3 - w.tri 1 3))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - 0 - w.tri 1 2)) - ((2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 8) - (2 * w.tri 1 2 - w.quad 2 1 6 - 0 - w.quad 1 2 6)))) := by rfl

theorem evalRow1 (w : Profile) : row w 1 3 [4] [0,8] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 3 4 - w.b - w.tri 1 3)) - ((2 * w.b - w.tri 1 3 - w.b - w.tri 3 4) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow2 (w : Profile) : row w 0 5 [1,7,8] [] =
    (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6) := by rfl

theorem evalRow3 (w : Profile) : row w 0 9 [0,6,8] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 2 6 - w.quad 3 1 5) := by rfl

theorem evalRow4 (w : Profile) : row w 5 2 [7] [0,14] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 2 7 - w.b - w.tri 2 5)) - ((2 * w.b - w.tri 2 5 - w.b - w.tri 2 7) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow5 (w : Profile) : row w 0 5 [] [1,7,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 4 - w.tri 2 7)) - ((2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6)))) := by rfl

theorem evalRow6 (w : Profile) : row w 5 1 [6] [0,12] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 1 6 - w.b - w.tri 1 5)) - ((2 * w.b - w.tri 1 5 - w.b - w.tri 1 6) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow7 (w : Profile) : row w 0 3 [0,1,4] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 2 1 - w.quad 1 3 2) := by rfl

theorem evalRow8 (w : Profile) : row w 0 1 [0] [4,8] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 1 7 - w.tri 1 3)) - ((2 * w.b - w.b - w.tri 1 3 - 0) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow9 (w : Profile) : row w 1 4 [] [0,6,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 5 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 5 - w.tri 1 8)) - ((2 * w.b - w.tri 1 5 - w.tri 1 5 - w.tri 1 2) - (2 * w.tri 1 3 - w.quad 1 5 2 - w.quad 2 1 5 - w.quad 1 2 6)))) := by rfl

theorem evalRow10 (w : Profile) : row w 0 1 [2] [3,4] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - 0 - w.tri 1 2 - w.b)) - ((2 * w.b - w.tri 1 2 - 0 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow11 (w : Profile) : row w 0 1 [0,3] [9] =
    ((2 * w.b - w.b - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 2 - w.tri 1 2 - w.quad 1 2 6 - w.quad 2 1 6)) := by rfl

theorem evalRow12 (w : Profile) : row w 2 3 [5] [0,10] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 3 5 - w.b - w.tri 2 3)) - ((2 * w.b - w.tri 2 3 - w.b - w.tri 3 5) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow13 (w : Profile) : row w 2 5 [] [0,3,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 2 7 - w.tri 1 3)) - ((2 * w.b - w.tri 1 2 - w.tri 3 4 - w.tri 1 3) - (2 * w.tri 1 2 - w.quad 2 1 6 - w.quad 2 4 3 - w.quad 1 2 1)))) := by rfl

theorem evalRow14 (w : Profile) : row w 0 2 [4,5,12] [] =
    (2 * w.tri 1 7 - w.quad 4 1 7 - w.quad 2 1 7 - w.tri 1 7) := by rfl

theorem evalRow15 (w : Profile) : row w 0 6 [] [3,5,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 4 5 - w.tri 1 3 - w.tri 3 4))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - 0 - w.tri 1 2)) - ((2 * w.b - w.tri 2 3 - w.tri 1 2 - w.tri 2 7) - (2 * w.tri 1 2 - w.quad 3 2 4 - 0 - w.quad 2 4 3)))) := by rfl

theorem evalRow16 (w : Profile) : row w 0 3 [0,2,8] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 2 1 5 - w.quad 1 2 1) := by rfl

theorem evalRow17 (w : Profile) : row w 0 1 [0,6] [4] =
    ((2 * w.b - w.b - w.tri 1 5 - w.tri 1 2) - (2 * w.tri 1 2 - w.tri 1 2 - w.quad 1 3 2 - 0)) := by rfl

theorem evalRow18 (w : Profile) : row w 0 3 [] [8,9,12] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 1 2 - 0))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 4 5 - w.tri 1 2)) - ((2 * w.b - w.tri 1 8 - w.tri 1 5 - w.tri 1 2) - (2 * w.tri 1 3 - w.quad 3 1 8 - w.quad 3 1 5 - 0)))) := by rfl

theorem evalRow19 (w : Profile) : row w 0 1 [0,6,8] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 5 2 - w.quad 1 2 1) := by rfl

theorem evalRow20 (w : Profile) : row w 0 3 [3,4,12] [] =
    (2 * w.tri 1 8 - w.quad 3 1 8 - w.tri 1 8 - w.quad 1 2 6) := by rfl

theorem evalRow21 (w : Profile) : row w 0 2 [0] [9,18] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 1 8 - w.tri 2 7)) - ((2 * w.b - w.b - w.tri 2 7 - w.tri 4 5) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow22 (w : Profile) : row w 0 3 [0,4,9] [] =
    (2 * w.tri 4 5 - w.tri 4 5 - w.quad 3 1 5 - w.quad 3 2 4) := by rfl

theorem evalRow23 (w : Profile) : row w 0 6 [0] [7,14] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 3 4 - w.tri 1 6)) - ((2 * w.b - w.b - w.tri 1 6 - w.tri 5 7) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow24 (w : Profile) : row w 0 3 [0,2,9] [] =
    (2 * w.tri 2 7 - w.tri 2 7 - w.quad 2 1 6 - w.quad 2 4 3) := by rfl

theorem evalRow25 (w : Profile) : row w 0 9 [0,6] [2] =
    ((2 * w.b - w.b - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 2 - w.tri 1 2 - w.quad 2 4 3 - w.quad 1 2 6)) := by rfl

theorem evalRow26 (w : Profile) : row w 0 11 [] [2,6,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 2 3 - w.tri 1 7))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 1 2 - w.tri 3 7)) - ((2 * w.b - w.tri 1 2 - w.tri 4 5 - w.tri 1 4) - (2 * w.tri 1 2 - w.quad 1 2 1 - w.quad 3 2 4 - w.quad 2 1 7)))) := by rfl

theorem evalRow27 (w : Profile) : row w 0 11 [] [4,12,16] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 1 4 - w.tri 2 3))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 5 7 - w.tri 1 2)) - ((2 * w.b - w.tri 1 2 - w.tri 1 7 - w.tri 4 5) - (2 * w.tri 1 2 - w.quad 1 2 1 - w.quad 4 1 7 - w.quad 3 2 4)))) := by rfl

theorem evalRow28 (w : Profile) : row w 0 5 [0] [8,16] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 5 11 - w.tri 3 5)) - ((2 * w.b - w.b - w.tri 3 5 - w.tri 1 4) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow29 (w : Profile) : row w 4 3 [7] [0,14] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 3 7 - w.b - w.tri 3 4)) - ((2 * w.b - w.tri 3 4 - w.b - w.tri 3 7) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow30 (w : Profile) : row w 0 3 [0] [7,14] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 3 11 - w.tri 3 4)) - ((2 * w.b - w.b - w.tri 3 4 - w.tri 1 6) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow31 (w : Profile) : row w 0 3 [6] [10,14] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - w.tri 3 4 - w.tri 3 8 - w.b)) - ((2 * w.b - w.tri 2 3 - w.tri 3 4 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow32 (w : Profile) : row w 0 11 [0,14,16] [] =
    (2 * w.tri 1 7 - w.tri 1 7 - w.quad 2 3 11 - w.quad 3 1 7) := by rfl

theorem evalRow33 (w : Profile) : row w 3 4 [7] [0,14] =
    (((2 * w.a - w.b - w.a - w.b) - (2 * w.b - w.tri 4 7 - w.b - w.tri 3 4)) - ((2 * w.b - w.tri 3 4 - w.b - w.tri 4 7) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem evalRow34 (w : Profile) : row w 0 13 [] [4,10,12] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 5 - w.tri 1 2 - w.tri 1 7))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 8 - w.tri 4 7)) - ((2 * w.b - w.tri 2 3 - w.tri 1 2 - w.tri 3 8) - (2 * w.tri 1 3 - w.quad 1 3 2 - w.quad 1 2 6 - w.quad 3 1 7)))) := by rfl

theorem evalRow35 (w : Profile) : row w 0 10 [] [4,6,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 3 - w.tri 3 11))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 4 5 - w.tri 1 5 - w.tri 5 11)) - ((2 * w.b - w.tri 1 2 - w.tri 1 2 - w.tri 1 7) - (2 * w.tri 2 3 - w.quad 3 2 4 - w.quad 1 3 2 - w.quad 2 3 11)))) := by rfl

theorem cancelAll (w : Profile) :
    globalCert w = 6192 * w.mass - 16057 * w.a := by
  unfold globalCert
  rw [evalRow0, evalRow1, evalRow2, evalRow3, evalRow4, evalRow5]
  rw [evalRow6, evalRow7, evalRow8, evalRow9, evalRow10, evalRow11]
  rw [evalRow12, evalRow13, evalRow14, evalRow15, evalRow16, evalRow17]
  rw [evalRow18, evalRow19, evalRow20, evalRow21, evalRow22, evalRow23]
  rw [evalRow24, evalRow25, evalRow26, evalRow27, evalRow28, evalRow29]
  rw [evalRow30, evalRow31, evalRow32, evalRow33, evalRow34, evalRow35]
  omega

theorem nonnegative (w : Profile) (N : Nat) (hN : 31 ≤ N) (h : Rows N w) :
    0 ≤ globalCert w := by
  have h0 := h 0 15 [] [12,14,18] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h1 := h 1 3 [4] [0,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h2 := h 0 5 [1,7,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h3 := h 0 9 [0,6,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h4 := h 5 2 [7] [0,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h5 := h 0 5 [] [1,7,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h6 := h 5 1 [6] [0,12] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h7 := h 0 3 [0,1,4] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h8 := h 0 1 [0] [4,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h9 := h 1 4 [] [0,6,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h10 := h 0 1 [2] [3,4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h11 := h 0 1 [0,3] [9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h12 := h 2 3 [5] [0,10] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h13 := h 2 5 [] [0,3,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h14 := h 0 2 [4,5,12] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h15 := h 0 6 [] [3,5,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h16 := h 0 3 [0,2,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h17 := h 0 1 [0,6] [4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h18 := h 0 3 [] [8,9,12] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h19 := h 0 1 [0,6,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h20 := h 0 3 [3,4,12] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h21 := h 0 2 [0] [9,18] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h22 := h 0 3 [0,4,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h23 := h 0 6 [0] [7,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h24 := h 0 3 [0,2,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h25 := h 0 9 [0,6] [2] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h26 := h 0 11 [] [2,6,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h27 := h 0 11 [] [4,12,16] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h28 := h 0 5 [0] [8,16] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h29 := h 4 3 [7] [0,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h30 := h 0 3 [0] [7,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h31 := h 0 3 [6] [10,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h32 := h 0 11 [0,14,16] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h33 := h 3 4 [7] [0,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h34 := h 0 13 [] [4,10,12] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h35 := h 0 10 [] [4,6,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 268) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 800) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 452) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 380) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 170) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 452) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 890) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 464) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1286) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 340) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 7764) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 156) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 142) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1116) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 200) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 340) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 408) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 636) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 340) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 636) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 636) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 256) h22)
  have s23 := Int.add_nonneg s22 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h23)
  have s24 := Int.add_nonneg s23 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1540) h24)
  have s25 := Int.add_nonneg s24 (Int.mul_nonneg (by decide : (0 : Int) ≤ 224) h25)
  have s26 := Int.add_nonneg s25 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h26)
  have s27 := Int.add_nonneg s26 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h27)
  have s28 := Int.add_nonneg s27 (Int.mul_nonneg (by decide : (0 : Int) ≤ 28) h28)
  have s29 := Int.add_nonneg s28 (Int.mul_nonneg (by decide : (0 : Int) ≤ 7) h29)
  have s30 := Int.add_nonneg s29 (Int.mul_nonneg (by decide : (0 : Int) ≤ 28) h30)
  have s31 := Int.add_nonneg s30 (Int.mul_nonneg (by decide : (0 : Int) ≤ 28) h31)
  have s32 := Int.add_nonneg s31 (Int.mul_nonneg (by decide : (0 : Int) ≤ 28) h32)
  have s33 := Int.add_nonneg s32 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h33)
  have s34 := Int.add_nonneg s33 (Int.mul_nonneg (by decide : (0 : Int) ≤ 28) h34)
  have s35 := Int.add_nonneg s34 (Int.mul_nonneg (by decide : (0 : Int) ≤ 28) h35)
  exact s35

theorem affineUpper (w : Profile) (N : Nat) (hN : 31 ≤ N) (h : Rows N w) :
    16057 * w.a ≤ 6192 * w.mass := by
  have hp := nonnegative w N hN h
  rw [cancelAll] at hp
  omega

theorem window :
    8 * 13 < 5 * 21 ∧ 53 * 13 < 5 * 138 ∧
    6192 * 487 < 188 * 16057 ∧
    6192 * 13 = 5 * 16057 + 211 := by decide

#print axioms cancelAll
#print axioms nonnegative
#print axioms affineUpper
#print axioms window
end SA3Five
