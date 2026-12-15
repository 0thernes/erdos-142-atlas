-- Standalone file, SA2 algebra, interval SA3 identities and prime dual arithmetic.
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

namespace IntervalSix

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

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

def imbalance (w : Profile) : Int :=
  158*w.tri 1 8 + 152*w.tri 4 5 + 112*(w.tri 5 7 + w.tri 3 11)
  - 252*w.tri 1 5 - 120*w.tri 2 5 - 122*w.tri 3 5 - 24*w.tri 2 3
  - 8*(w.tri 2 9 + w.tri 5 22)
  + 8*(w.quad 5 4 6 + w.quad 5 4 18 - 2*w.quad 1 5 3)

def sixCert (w : Profile) : Int :=
  122 * row w 0 1 [0,6,8] [] +
  92 * row w 0 5 [] [1,7,8] +
  306 * row w 0 2 [0] [1,8] +
  16 * row w 0 3 [0,8,9] [] +
  106 * row w 6 3 [0,8,9] [] +
  122 * row w 0 4 [] [1,3,9] +
  2 * row w 5 2 [5] [0,6] +
  168 * row w 0 2 [0] [9,18] +
  8 * row w 3 3 [0,4,9] [] +
  112 * row w 0 3 [0] [7,14] +
  92 * row w 0 5 [1,7,8] [] +
  112 * row w 0 6 [0] [7,14] +
  8 * row w 3 12 [] [0,5,9] +
  96 * row w 6 3 [8,12] [0] +
  244 * row w 0 3 [0,2,9] [] +
  1109 * row w 0 1 [2] [3,4] +
  10 * row w 0 3 [] [8,9,12] +
  244 * row w 2 5 [] [0,3,9] +
  122 * row w 2 3 [0,6,8] []

theorem expand0 (w : Profile) : row w 0 1 [0,6,8] [] =
    (2 * w.tri 1 3 - w.tri 1 3 - w.quad 1 5 2 - w.quad 1 2 1) := by rfl

theorem expand1 (w : Profile) : row w 0 5 [] [1,7,8] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 7 - w.tri 3 4 - w.tri 2 7)) - ((2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2) - (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6)))) := by rfl

theorem expand2 (w : Profile) : row w 0 2 [0] [1,8] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 1 3 - 0)) - ((2 * w.b - w.b - 0 - w.tri 1 3) - (2 * w.tri 1 7 - w.tri 1 7 - 0 - 0))) := by rfl

theorem expand3 (w : Profile) : row w 0 3 [0,8,9] [] =
    (2 * w.tri 1 8 - w.tri 1 8 - w.quad 1 5 3 - w.quad 1 2 6) := by rfl

theorem expand4 (w : Profile) : row w 6 3 [0,8,9] [] =
    (2 * w.tri 1 8 - w.quad 1 2 6 - w.tri 1 8 - w.quad 3 1 8) := by rfl

theorem expand5 (w : Profile) : row w 0 4 [] [1,3,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 1 5 - w.tri 1 5))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 8 - w.tri 3 5 - w.tri 1 7)) - ((2 * w.b - w.tri 1 2 - w.tri 1 2 - w.tri 2 5) - (2 * w.tri 1 3 - w.quad 1 2 6 - w.quad 2 1 5 - w.quad 1 5 2)))) := by rfl

theorem expand6 (w : Profile) : row w 5 2 [5] [0,6] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - 0 - w.tri 1 3)) - ((2 * w.b - w.b - w.tri 2 5 - w.tri 4 5) - (2 * w.tri 1 5 - w.tri 1 5 - 0 - w.quad 3 1 5))) := by rfl

theorem expand7 (w : Profile) : row w 0 2 [0] [9,18] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 1 8 - w.tri 2 7)) - ((2 * w.b - w.b - w.tri 2 7 - w.tri 4 5) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand8 (w : Profile) : row w 3 3 [0,4,9] [] =
    (2 * w.tri 4 5 - w.quad 3 1 5 - w.quad 3 2 4 - w.tri 4 5) := by rfl

theorem expand9 (w : Profile) : row w 0 3 [0] [7,14] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 3 11 - w.tri 3 4)) - ((2 * w.b - w.b - w.tri 3 4 - w.tri 1 6) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand10 (w : Profile) : row w 0 5 [1,7,8] [] =
    (2 * w.tri 1 6 - w.quad 1 6 1 - w.quad 1 2 4 - w.quad 2 1 6) := by rfl

theorem expand11 (w : Profile) : row w 0 6 [0] [7,14] =
    (((2 * w.a - w.a - w.b - w.b) - (2 * w.b - w.b - w.tri 3 4 - w.tri 1 6)) - ((2 * w.b - w.b - w.tri 1 6 - w.tri 5 7) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand12 (w : Profile) : row w 3 12 [] [0,5,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 2 3 - w.tri 2 9))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 2 3 - w.tri 1 2)) - ((2 * w.b - w.tri 2 3 - w.tri 1 2 - w.tri 5 22) - (2 * w.tri 4 5 - w.quad 3 2 4 - w.quad 5 4 6 - w.quad 5 4 18)))) := by rfl

theorem expand13 (w : Profile) : row w 6 3 [8,12] [0] =
    ((2 * w.b - w.tri 1 2 - w.tri 1 3 - w.b) - (2 * w.tri 1 2 - 0 - w.quad 3 1 8 - w.tri 1 2)) := by rfl

theorem expand14 (w : Profile) : row w 0 3 [0,2,9] [] =
    (2 * w.tri 2 7 - w.tri 2 7 - w.quad 2 1 6 - w.quad 2 4 3) := by rfl

theorem expand15 (w : Profile) : row w 0 1 [2] [3,4] =
    (((2 * w.a - w.b - w.b - w.a) - (2 * w.b - 0 - w.tri 1 2 - w.b)) - ((2 * w.b - w.tri 1 2 - 0 - w.b) - (2 * 0 - 0 - 0 - 0))) := by rfl

theorem expand16 (w : Profile) : row w 0 3 [] [8,9,12] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 3 - w.tri 1 2 - 0))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 2 - w.tri 4 5 - w.tri 1 2)) - ((2 * w.b - w.tri 1 8 - w.tri 1 5 - w.tri 1 2) - (2 * w.tri 1 3 - w.quad 3 1 8 - w.quad 3 1 5 - 0)))) := by rfl

theorem expand17 (w : Profile) : row w 2 5 [] [0,3,9] =
    ((((2 * w.mass - w.a - w.a - w.a) - (2 * w.a - w.b - w.b - w.b)) - ((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 1 6 - w.tri 1 2 - w.tri 1 2))) - (((2 * w.a - w.b - w.b - w.b) - (2 * w.b - w.tri 2 7 - w.tri 2 7 - w.tri 1 3)) - ((2 * w.b - w.tri 1 2 - w.tri 3 4 - w.tri 1 3) - (2 * w.tri 1 2 - w.quad 2 1 6 - w.quad 2 4 3 - w.quad 1 2 1)))) := by rfl

theorem expand18 (w : Profile) : row w 2 3 [0,6,8] [] =
    (2 * w.tri 1 3 - w.quad 1 2 1 - w.quad 2 1 5 - w.tri 1 3) := by rfl

theorem balance (w : Profile) :
    sixCert w = 952 * w.mass - 2475 * w.a + imbalance w := by
  unfold sixCert imbalance
  rw [expand0, expand1, expand2, expand3, expand4]
  rw [expand5, expand6, expand7, expand8, expand9]
  rw [expand10, expand11, expand12, expand13, expand14]
  rw [expand15, expand16, expand17, expand18]
  omega

theorem constrained (w : Profile) (N : Nat) (hN : 28 ≤ N) (h : Rows N w) :
    2475 * w.a ≤ 952 * w.mass + imbalance w := by
  have h0 := h 0 1 [0,6,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h1 := h 0 5 [] [1,7,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h2 := h 0 2 [0] [1,8] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h3 := h 0 3 [0,8,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h4 := h 6 3 [0,8,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h5 := h 0 4 [] [1,3,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h6 := h 5 2 [5] [0,6] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h7 := h 0 2 [0] [9,18] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h8 := h 3 3 [0,4,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h9 := h 0 3 [0] [7,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h10 := h 0 5 [1,7,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h11 := h 0 6 [0] [7,14] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h12 := h 3 12 [] [0,5,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h13 := h 6 3 [8,12] [0] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h14 := h 0 3 [0,2,9] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h15 := h 0 1 [2] [3,4] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h16 := h 0 3 [] [8,9,12] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h17 := h 2 5 [] [0,3,9] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have h18 := h 2 3 [0,6,8] [] (by decide) (by omega) (by decide)
    (by intro i hi; simp at hi; omega)
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 122) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 92) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 306) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 106) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 122) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 168) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 112) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 92) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 112) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 96) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 244) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1109) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 10) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 244) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 122) h18)
  have hp : 0 ≤ sixCert w := s18
  rw [balance] at hp
  omega

theorem exactClassUpper (w : Profile) (N : Nat) (hN : 28 ≤ N)
    (h : Rows N w) (hz : imbalance w ≤ 0) :
    2475 * w.a ≤ 952 * w.mass := by
  have hu := constrained w N hN h
  omega

theorem balancedShapes (w : Profile) (c q : Int)
    (h1 : w.tri 1 8 = c) (h2 : w.tri 4 5 = c)
    (h3 : w.tri 5 7 = c) (h4 : w.tri 3 11 = c)
    (h5 : w.tri 1 5 = c) (h6 : w.tri 2 5 = c)
    (h7 : w.tri 3 5 = c) (h8 : w.tri 2 3 = c)
    (h9 : w.tri 2 9 = c) (h10 : w.tri 5 22 = c)
    (h11 : w.quad 5 4 6 = q) (h12 : w.quad 5 4 18 = q)
    (h13 : w.quad 1 5 3 = q) : imbalance w = 0 := by
  unfold imbalance
  omega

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
    952 * 13 = 5 * 2475 + 1 ∧
    6192 * 487 < 188 * 16057 ∧
    6192 * 2475 = 952 * 16057 + 38936 ∧
    19040 * 2475 = 952 * 49500 := by decide

#print axioms balance
#print axioms constrained
#print axioms exactClassUpper
#print axioms balancedShapes
#print axioms cancelAll
#print axioms affineUpper
#print axioms window
end IntervalSix

/- Prime cyclic upper bounds. Each hypothesis is a specific expanded linear
   inequality in the orbit coordinates emitted by PrimeCycles.mjs.
   This is the arithmetic phase. The orbit reduction and lower certificate
   are checked separately and are not assumptions hidden in this file. -/
namespace PrimeDual
set_option autoImplicit false
set_option maxHeartbeats 20000000

theorem upper5 (M a b : Int)
    (h0 : 0 ≤ 1 * a - 4 * b)
    (h1 : 0 ≤ 2 * M - 8 * a + 12 * b)
    : 5 * a ≤ 2 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 3) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h1)
  have eqn :
    3 * (1 * a - 4 * b) +
    1 * (2 * M - 8 * a + 12 * b) =
      -5 * a + 2 * M := by omega
  rw [eqn] at s1
  omega
#print axioms upper5

theorem upper7 (M a b t3 : Int)
    (h0 : 0 ≤ 1 * b - 2 * t3)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3)
    (h2 : 0 ≤ 2 * a - 7 * b + 2 * t3)
    : 7 * a ≤ 3 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 13) h2)
  have eqn :
    1 * (1 * b - 2 * t3) +
    6 * (2 * M - 9 * a + 15 * b - 4 * t3) +
    13 * (2 * a - 7 * b + 2 * t3) =
      12 * M - 28 * a := by omega
  rw [eqn] at s2
  omega
#print axioms upper7

theorem upper11 (M a b q37 t3 : Int)
    (h0 : 0 ≤ 1 * t3 - 2 * q37)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 9 * t3 + 1 * q37)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 7 * t3)
    (h3 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 45) h3)
  have eqn :
    2 * (1 * t3 - 2 * q37) +
    4 * (2 * M - 9 * a + 15 * b - 9 * t3 + 1 * q37) +
    8 * (2 * M - 9 * a + 15 * b - 7 * t3) +
    45 * (1 * a - 4 * b + 2 * t3) =
      24 * M - 63 * a := by omega
  rw [eqn] at s3
  omega
#print axioms upper11

theorem upper13 (M a b q43 q48 q50 t3 t4 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 3 * t4 + 1 * q43)
    (h1 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h2 : 0 ≤ 1 * t4 - 2 * q43)
    (h3 : 0 ≤ 1 * t3 - 1 * q50 - 1 * q48)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 9 * t3 - 1 * t4 + 1 * q48 + 1 * q50)
    (nnt4 : 0 ≤ t4)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 30) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h4)
  have eqn :
    2 * (2 * M - 9 * a + 15 * b - 6 * t3 - 3 * t4 + 1 * q43) +
    30 * (1 * a - 4 * b + 2 * t3) +
    1 * (1 * t4 - 2 * q43) +
    6 * (1 * t3 - 1 * q50 - 1 * q48) +
    6 * (2 * M - 9 * a + 15 * b - 9 * t3 - 1 * t4 + 1 * q48 + 1 * q50) =
      16 * M - 42 * a - 11 * t4 := by omega
  rw [eqn] at s4
  omega
#print axioms upper13

theorem upper17 (M a b q58 q62 q66 q73 t3 t4 : Int)
    (h0 : 0 ≤ 1 * t4 - 1 * q66 - 1 * q73)
    (h1 : 0 ≤ 1 * a - 4 * b + 1 * t3 + 3 * t4 - 1 * q62)
    (h2 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h3 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t4 - 7 * t3 + 1 * q62 + 1 * q58 + 1 * q66)
    (h4 : 0 ≤ 1 * t3 - 2 * q58)
    (nnq73 : 0 ≤ q73)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 11) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h4)
  have eqn :
    4 * (1 * t4 - 1 * q66 - 1 * q73) +
    4 * (1 * a - 4 * b + 1 * t3 + 3 * t4 - 1 * q62) +
    11 * (1 * a - 4 * b + 2 * t3) +
    4 * (2 * M - 9 * a + 15 * b - 4 * t4 - 7 * t3 + 1 * q62 + 1 * q58 + 1 * q66) +
    2 * (1 * t3 - 2 * q58) =
      -4 * q73 - 21 * a + 8 * M := by omega
  rw [eqn] at s4
  omega
#print axioms upper17

theorem upper19 (M a b q61 q64 q65 q69 q71 q81 t3 t4 t8 : Int)
    (h0 : 0 ≤ 1 * a - 4 * b + 2 * t4 + 1 * t8 + 2 * t3 - 1 * q71 - 1 * q65)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 8 * t3 - 1 * t8 - 2 * t4 + 2 * q64 + 1 * q65)
    (h2 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h3 : 0 ≤ 1 * t8 - 1 * q65 - 1 * q69)
    (h4 : 0 ≤ 2 * t4 - 1 * q64 - 1 * q61 - 1 * q81)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 5 * t4 + 2 * q71 + 1 * q61)
    (h6 : 0 ≤ 1 * t4 - 1 * q64 - 1 * q71)
    (nnq71 : 0 ≤ q71)
    (nnq69 : 0 ≤ q69)
    (nnq81 : 0 ≤ q81)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 3) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 13) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) h6)
  have eqn :
    2 * (1 * a - 4 * b + 2 * t4 + 1 * t8 + 2 * t3 - 1 * q71 - 1 * q65) +
    3 * (2 * M - 9 * a + 15 * b - 8 * t3 - 1 * t8 - 2 * t4 + 2 * q64 + 1 * q65) +
    13 * (1 * a - 4 * b + 2 * t3) +
    1 * (1 * t8 - 1 * q65 - 1 * q69) +
    1 * (2 * t4 - 1 * q64 - 1 * q61 - 1 * q81) +
    1 * (2 * M - 9 * a + 15 * b - 6 * t3 - 5 * t4 + 2 * q71 + 1 * q61) +
    5 * (1 * t4 - 1 * q64 - 1 * q71) =
      -21 * a - 5 * q71 + 8 * M - 1 * q69 - 1 * q81 := by omega
  rw [eqn] at s6
  omega
#print axioms upper19

theorem upper23 (M a b q76 q77 q79 q84 q88 q90 t3 t4 t5 : Int)
    (h0 : 0 ≤ 1 * a - 4 * b + 3 * t4 + 1 * t3 - 1 * q77)
    (h1 : 0 ≤ 2 * t5 - 1 * q79 - 1 * q76 - 1 * q90)
    (h2 : 0 ≤ 1 * t3 - 2 * q79)
    (h3 : 0 ≤ 2 * t5 - 2 * q88 - 1 * q90)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t5 - 5 * t3 + 1 * q88 + 2 * q76)
    (h5 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 1 * t4 - 4 * t5 + 1 * q90 + 1 * q79 + 1 * q84)
    (h7 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t5 - 2 * t4 + 2 * q88 + 1 * q79)
    (h8 : 0 ≤ 1 * a - 4 * b + 3 * t5 + 1 * t4 - 1 * q84)
    (nnq77 : 0 ≤ q77)
    (nnq76 : 0 ≤ q76)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 192) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 24) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 40) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 743) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 216) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 216) h8)
  have eqn :
    16 * (1 * a - 4 * b + 3 * t4 + 1 * t3 - 1 * q77) +
    192 * (2 * t5 - 1 * q79 - 1 * q76 - 1 * q90) +
    14 * (1 * t3 - 2 * q79) +
    24 * (2 * t5 - 2 * q88 - 1 * q90) +
    40 * (2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t5 - 5 * t3 + 1 * q88 + 2 * q76) +
    743 * (1 * a - 4 * b + 2 * t3) +
    216 * (2 * M - 9 * a + 15 * b - 6 * t3 - 1 * t4 - 4 * t5 + 1 * q90 + 1 * q79 + 1 * q84) +
    4 * (2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t5 - 2 * t4 + 2 * q88 + 1 * q79) +
    216 * (1 * a - 4 * b + 3 * t5 + 1 * t4 - 1 * q84) =
      -1365 * a - 16 * q77 - 112 * q76 + 520 * M := by omega
  rw [eqn] at s8
  omega
#print axioms upper23

theorem upper29 (M a b q100 q107 q109 q111 q112 q91 q94 q95 q96 q98 q99 t3 t4 t5 t9 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t9 - 1 * t4 - 3 * t5 + 1 * q98 + 1 * q94 + 1 * q100)
    (h1 : 0 ≤ 1 * a - 4 * b + 3 * t4)
    (h2 : 0 ≤ 1 * a - 4 * b + 4 * t9)
    (h3 : 0 ≤ 1 * t4 - 1 * q111 - 1 * q91)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t9 + 1 * q99 + 1 * q95 + 1 * q91)
    (h5 : 0 ≤ 1 * t5 - 1 * q100 - 1 * q112)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t4 - 3 * t9 - 5 * t3 - 1 * t5 + 1 * q99 + 1 * q112 + 1 * q96)
    (h7 : 0 ≤ 1 * t9 - 1 * q99 - 1 * q100)
    (h8 : 0 ≤ 1 * t9 - 1 * q96 - 1 * q95)
    (h9 : 0 ≤ 1 * t5 - 1 * q109 - 1 * q94)
    (h10 : 0 ≤ 1 * t4 - 1 * q99 - 1 * q107)
    (h11 : 0 ≤ 1 * a - 4 * b + 2 * t5 + 1 * t9 + 1 * t4 - 1 * q98)
    (h12 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t9 - 2 * t5 + 1 * q109 + 1 * q111 + 1 * q107)
    (h13 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h14 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t9 - 4 * t4 + 2 * q96 + 1 * q95)
    (h15 : 0 ≤ 1 * a - 4 * b + 4 * t5)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 12) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 37) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h15)
  have eqn :
    4 * (2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t9 - 1 * t4 - 3 * t5 + 1 * q98 + 1 * q94 + 1 * q100) +
    12 * (1 * a - 4 * b + 3 * t4) +
    5 * (1 * a - 4 * b + 4 * t9) +
    4 * (1 * t4 - 1 * q111 - 1 * q91) +
    4 * (2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t9 + 1 * q99 + 1 * q95 + 1 * q91) +
    2 * (1 * t5 - 1 * q100 - 1 * q112) +
    2 * (2 * M - 9 * a + 15 * b - 2 * t4 - 3 * t9 - 5 * t3 - 1 * t5 + 1 * q99 + 1 * q112 + 1 * q96) +
    2 * (1 * t9 - 1 * q99 - 1 * q100) +
    6 * (1 * t9 - 1 * q96 - 1 * q95) +
    4 * (1 * t5 - 1 * q109 - 1 * q94) +
    4 * (1 * t4 - 1 * q99 - 1 * q107) +
    4 * (1 * a - 4 * b + 2 * t5 + 1 * t9 + 1 * t4 - 1 * q98) +
    4 * (2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t9 - 2 * t5 + 1 * q109 + 1 * q111 + 1 * q107) +
    37 * (1 * a - 4 * b + 2 * t3) +
    2 * (2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t9 - 4 * t4 + 2 * q96 + 1 * q95) +
    2 * (1 * a - 4 * b + 4 * t5) =
      32 * M - 84 * a := by omega
  rw [eqn] at s15
  omega
#print axioms upper29

theorem upper31 (M a b q100 q101 q102 q103 q105 q111 q112 q113 q117 q119 q97 t12 t3 t4 t5 t6 : Int)
    (h0 : 0 ≤ 1 * t4 - 1 * q97 - 1 * q111)
    (h1 : 0 ≤ 1 * t12 - 1 * q103 - 1 * q105)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t12 - 3 * t4 + 1 * q97 + 1 * q101 + 1 * q105)
    (h3 : 0 ≤ 1 * t5 - 1 * q113 - 1 * q100)
    (h4 : 0 ≤ 1 * t5 - 1 * q112 - 1 * q117)
    (h5 : 0 ≤ 1 * t5 - 1 * q102 - 1 * q117)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t4 - 1 * t5 - 1 * t6 - 2 * t12 + 1 * q113 + 1 * q105 + 1 * q119)
    (h7 : 0 ≤ 1 * t12 - 1 * q101 - 1 * q119)
    (h8 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t5 + 1 * q117 + 1 * q97 + 1 * q102)
    (h9 : 0 ≤ 1 * a - 4 * b + 4 * t12)
    (h10 : 0 ≤ 1 * a - 4 * b + 2 * t5 + 2 * t6)
    (h11 : 0 ≤ 1 * a - 4 * b + 3 * t4)
    (h12 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t6 - 2 * t12 + 1 * q105 + 1 * q111 + 1 * q103)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t5 - 1 * t12 - 4 * t3 - 5 * t4 + 1 * q117 + 1 * q103 + 1 * q97)
    (h14 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t12 - 4 * t5 - 1 * t4 + 1 * q102 + 1 * q112 + 1 * q100)
    (h15 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 10) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 26) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 10) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 53) h15)
  have eqn :
    10 * (1 * t4 - 1 * q97 - 1 * q111) +
    14 * (1 * t12 - 1 * q103 - 1 * q105) +
    2 * (2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t12 - 3 * t4 + 1 * q97 + 1 * q101 + 1 * q105) +
    2 * (1 * t5 - 1 * q113 - 1 * q100) +
    2 * (1 * t5 - 1 * q112 - 1 * q117) +
    6 * (1 * t5 - 1 * q102 - 1 * q117) +
    2 * (2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t4 - 1 * t5 - 1 * t6 - 2 * t12 + 1 * q113 + 1 * q105 + 1 * q119) +
    2 * (1 * t12 - 1 * q101 - 1 * q119) +
    4 * (2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t5 + 1 * q117 + 1 * q97 + 1 * q102) +
    5 * (1 * a - 4 * b + 4 * t12) +
    6 * (1 * a - 4 * b + 2 * t5 + 2 * t6) +
    26 * (1 * a - 4 * b + 3 * t4) +
    10 * (2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t6 - 2 * t12 + 1 * q105 + 1 * q111 + 1 * q103) +
    4 * (2 * M - 9 * a + 15 * b - 1 * t5 - 1 * t12 - 4 * t3 - 5 * t4 + 1 * q117 + 1 * q103 + 1 * q97) +
    2 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t12 - 4 * t5 - 1 * t4 + 1 * q102 + 1 * q112 + 1 * q100) +
    53 * (1 * a - 4 * b + 2 * t3) =
      48 * M - 126 * a := by omega
  rw [eqn] at s15
  omega
#print axioms upper31

theorem upper37 (M a b q115 q118 q120 q121 q125 q134 q137 q146 q182 t11 t3 t4 t5 t6 t8 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t5 + 1 * q115 + 1 * q121 + 1 * q120)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 2 * t6 - 1 * t5 - 2 * t11 + 2 * q118 + 1 * q134)
    (h2 : 0 ≤ 1 * t4 - 1 * q115 - 1 * q182)
    (h3 : 0 ≤ 1 * t5 - 1 * q120 - 1 * q121)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 6 * t3 - 5 * t8 + 1 * q146 + 2 * q125)
    (h5 : 0 ≤ 2 * t8 - 1 * q146 - 2 * q125)
    (h6 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    (h7 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h8 : 0 ≤ 1 * a - 4 * b + 2 * t6 + 1 * t4 + 1 * t8 - 1 * q137)
    (h9 : 0 ≤ 1 * a - 4 * b + 3 * t5 + 1 * t8)
    (h10 : 0 ≤ 2 * t11 - 2 * q118 - 1 * q134)
    (nnq182 : 0 ≤ q182)
    (nnq137 : 0 ≤ q137)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 147) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 12) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) h10)
  have eqn :
    18 * (2 * M - 9 * a + 15 * b - 5 * t3 - 4 * t4 - 2 * t5 + 1 * q115 + 1 * q121 + 1 * q120) +
    18 * (2 * M - 9 * a + 15 * b - 6 * t3 - 2 * t6 - 1 * t5 - 2 * t11 + 2 * q118 + 1 * q134) +
    18 * (1 * t4 - 1 * q115 - 1 * q182) +
    18 * (1 * t5 - 1 * q120 - 1 * q121) +
    16 * (2 * M - 9 * a + 15 * b - 6 * t3 - 5 * t8 + 1 * q146 + 2 * q125) +
    16 * (2 * t8 - 1 * q146 - 2 * q125) +
    18 * (1 * a - 4 * b + 1 * t8 + 2 * t4) +
    147 * (1 * a - 4 * b + 2 * t3) +
    18 * (1 * a - 4 * b + 2 * t6 + 1 * t4 + 1 * t8 - 1 * q137) +
    12 * (1 * a - 4 * b + 3 * t5 + 1 * t8) +
    18 * (2 * t11 - 2 * q118 - 1 * q134) =
      104 * M - 273 * a - 18 * q182 - 18 * q137 := by omega
  rw [eqn] at s10
  omega
#print axioms upper37

theorem upper41 (M a b q127 q132 q134 q138 q142 q147 q155 q159 t12 t13 t3 t4 t5 t6 : Int)
    (h0 : 0 ≤ 1 * a - 4 * b + 4 * t5)
    (h1 : 0 ≤ 1 * a - 4 * b + 1 * t6 + 2 * t4)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t6 - 1 * t5 - 1 * t12 + 1 * q127 + 1 * q134 + 1 * q159)
    (h3 : 0 ≤ 1 * t5 - 1 * q132 - 1 * q134)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t4 - 1 * t6 - 1 * t13 - 2 * t5 + 1 * q142 + 1 * q132 + 1 * q155)
    (h5 : 0 ≤ 1 * t5 - 1 * q155 - 1 * q147)
    (h6 : 0 ≤ 1 * t4 - 1 * q159 - 1 * q127)
    (h7 : 0 ≤ 2 * M - 9 * a + 15 * b - 2 * t6 - 4 * t3 - 2 * t4 - 1 * t12 - 2 * t5 + 1 * q138 + 1 * q132 + 1 * q147)
    (h8 : 0 ≤ 1 * a - 4 * b + 2 * t12 + 2 * t13)
    (h9 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h10 : 0 ≤ 1 * t5 - 1 * q138 - 1 * q142)
    (h11 : 0 ≤ 2 * t5 - 1 * q142 - 1 * q132 - 1 * q155)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 1) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 14) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 3) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 27) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h11)
  have eqn :
    1 * (1 * a - 4 * b + 4 * t5) +
    14 * (1 * a - 4 * b + 1 * t6 + 2 * t4) +
    4 * (2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 1 * t6 - 1 * t5 - 1 * t12 + 1 * q127 + 1 * q134 + 1 * q159) +
    4 * (1 * t5 - 1 * q132 - 1 * q134) +
    6 * (2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t4 - 1 * t6 - 1 * t13 - 2 * t5 + 1 * q142 + 1 * q132 + 1 * q155) +
    2 * (1 * t5 - 1 * q155 - 1 * q147) +
    4 * (1 * t4 - 1 * q159 - 1 * q127) +
    2 * (2 * M - 9 * a + 15 * b - 2 * t6 - 4 * t3 - 2 * t4 - 1 * t12 - 2 * t5 + 1 * q138 + 1 * q132 + 1 * q147) +
    3 * (1 * a - 4 * b + 2 * t12 + 2 * t13) +
    27 * (1 * a - 4 * b + 2 * t3) +
    2 * (1 * t5 - 1 * q138 - 1 * q142) +
    4 * (2 * t5 - 1 * q142 - 1 * q132 - 1 * q155) =
      -63 * a + 24 * M := by omega
  rw [eqn] at s11
  omega
#print axioms upper41

theorem upper43 (M a b q133 q138 q140 q144 q146 q153 q154 q159 q161 q162 q163 q167 t10 t3 t4 t5 t6 t7 t9 : Int)
    (h0 : 0 ≤ 1 * t10 - 1 * q163 - 1 * q159)
    (h1 : 0 ≤ 2 * M - 9 * a + 15 * b - 3 * t5 - 5 * t3 - 1 * t10 - 2 * t7 + 2 * q144 + 1 * q154)
    (h2 : 0 ≤ 1 * a - 4 * b + 1 * t6 + 2 * t4)
    (h3 : 0 ≤ 1 * t9 - 1 * q138 - 1 * q162)
    (h4 : 0 ≤ 1 * a - 4 * b + 2 * t9 + 2 * t10)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t9 - 5 * t3 - 3 * t4 - 2 * t5 + 1 * q138 + 1 * q140 + 1 * q133)
    (h6 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t5 - 1 * t10 - 2 * t7 + 1 * q161 + 2 * q144)
    (h7 : 0 ≤ 1 * b - 1 * t4 - 2 * t3 + 1 * q162)
    (h8 : 0 ≤ 1 * a - 4 * b + 1 * t4 + 2 * t7 + 1 * t10)
    (h9 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h10 : 0 ≤ 1 * t4 - 1 * q133 - 1 * q153)
    (h11 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t9 - 4 * t3 - 4 * t4 - 1 * t6 - 1 * t10 + 1 * q162 + 1 * q159 + 1 * q133)
    (h12 : 0 ≤ 1 * t7 - 1 * q154 - 1 * q161)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 2 * t6 - 1 * t9 + 1 * q133 + 1 * q167 + 1 * q138)
    (h14 : 0 ≤ 1 * t4 - 1 * q167 - 1 * q133)
    (h15 : 0 ≤ 1 * t5 - 2 * q140)
    (h16 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t6 - 2 * t4 - 3 * t3 - 1 * t10 - 1 * t9 + 1 * q146 + 1 * q167 + 1 * q163)
    (h17 : 0 ≤ 1 * t9 - 1 * q146 - 1 * q138)
    (h18 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t9 - 1 * t6 - 3 * t4 + 1 * q138 + 1 * q162 + 1 * q153)
    (h19 : 0 ≤ 1 * t7 - 2 * q144)
    (h20 : 0 ≤ 1 * a - 4 * b + 2 * t9 + 2 * t5)
    : 739 * a ≤ 282 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 238) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 60) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1828) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 717) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 164) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 424) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 60) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 55) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 30) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 3310) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 424) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 238) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 60) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 107) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 345) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 212) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 238) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 238) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 424) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 120) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 498) h20)
  have eqn :
    238 * (1 * t10 - 1 * q163 - 1 * q159) +
    60 * (2 * M - 9 * a + 15 * b - 3 * t5 - 5 * t3 - 1 * t10 - 2 * t7 + 2 * q144 + 1 * q154) +
    1828 * (1 * a - 4 * b + 1 * t6 + 2 * t4) +
    717 * (1 * t9 - 1 * q138 - 1 * q162) +
    164 * (1 * a - 4 * b + 2 * t9 + 2 * t10) +
    424 * (2 * M - 9 * a + 15 * b - 1 * t9 - 5 * t3 - 3 * t4 - 2 * t5 + 1 * q138 + 1 * q140 + 1 * q133) +
    60 * (2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t5 - 1 * t10 - 2 * t7 + 1 * q161 + 2 * q144) +
    55 * (1 * b - 1 * t4 - 2 * t3 + 1 * q162) +
    30 * (1 * a - 4 * b + 1 * t4 + 2 * t7 + 1 * t10) +
    3310 * (1 * a - 4 * b + 2 * t3) +
    424 * (1 * t4 - 1 * q133 - 1 * q153) +
    238 * (2 * M - 9 * a + 15 * b - 1 * t9 - 4 * t3 - 4 * t4 - 1 * t6 - 1 * t10 + 1 * q162 + 1 * q159 + 1 * q133) +
    60 * (1 * t7 - 1 * q154 - 1 * q161) +
    107 * (2 * M - 9 * a + 15 * b - 4 * t3 - 4 * t4 - 2 * t6 - 1 * t9 + 1 * q133 + 1 * q167 + 1 * q138) +
    345 * (1 * t4 - 1 * q167 - 1 * q133) +
    212 * (1 * t5 - 2 * q140) +
    238 * (2 * M - 9 * a + 15 * b - 4 * t6 - 2 * t4 - 3 * t3 - 1 * t10 - 1 * t9 + 1 * q146 + 1 * q167 + 1 * q163) +
    238 * (1 * t9 - 1 * q146 - 1 * q138) +
    424 * (2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t9 - 1 * t6 - 3 * t4 + 1 * q138 + 1 * q162 + 1 * q153) +
    120 * (1 * t7 - 2 * q144) +
    498 * (1 * a - 4 * b + 2 * t9 + 2 * t5) =
      3102 * M - 8129 * a := by omega
  rw [eqn] at s20
  omega
#print axioms upper43

theorem upper47 (M a b q148 q150 q173 q177 t11 t3 t4 t6 t7 : Int)
    (h0 : 0 ≤ 1 * t7 - 1 * q177 - 1 * q148)
    (h1 : 0 ≤ 1 * t7 - 1 * q173 - 1 * q150)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 3 * t7 - 4 * t4 - 4 * t3 + 2 * q150 + 1 * q177)
    (h3 : 0 ≤ 1 * a - 4 * b + 1 * t6 + 2 * t4)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t7 - 2 * t6 - 1 * t11 + 1 * q148 + 2 * q173)
    (h5 : 0 ≤ 1 * a - 4 * b + 1 * t11 + 3 * t7)
    (h6 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    : 21 * a ≤ 8 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 9) h6)
  have eqn :
    2 * (1 * t7 - 1 * q177 - 1 * q148) +
    4 * (1 * t7 - 1 * q173 - 1 * q150) +
    2 * (2 * M - 9 * a + 15 * b - 3 * t7 - 4 * t4 - 4 * t3 + 2 * q150 + 1 * q177) +
    4 * (1 * a - 4 * b + 1 * t6 + 2 * t4) +
    2 * (2 * M - 9 * a + 15 * b - 5 * t3 - 3 * t7 - 2 * t6 - 1 * t11 + 1 * q148 + 2 * q173) +
    2 * (1 * a - 4 * b + 1 * t11 + 3 * t7) +
    9 * (1 * a - 4 * b + 2 * t3) =
      8 * M - 21 * a := by omega
  rw [eqn] at s6
  omega
#print axioms upper47

theorem upper53 (M a b q166 q168 q173 q175 q178 q179 q182 q184 q195 q198 q199 q201 q208 t11 t12 t3 t4 t5 t6 t7 t8 : Int)
    (h0 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 2 * t6 - 1 * t12 - 3 * t4 - 1 * t8 + 1 * q199 + 1 * q173 + 1 * q168)
    (h1 : 0 ≤ 1 * a - 4 * b + 2 * t3)
    (h2 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t7 - 1 * t4 - 1 * t8 - 2 * t12 + 1 * q195 + 1 * q175 + 1 * q201)
    (h3 : 0 ≤ 1 * a - 4 * b + 1 * t7 + 2 * t5 + 1 * t11)
    (h4 : 0 ≤ 2 * M - 9 * a + 15 * b - 4 * t4 - 1 * t5 - 2 * t6 - 3 * t3 - 1 * t8 + 2 * q173 + 1 * q198)
    (h5 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t7 - 2 * t11 - 4 * t3 - 1 * t6 - 1 * t4 - 2 * t12 + 1 * q195 + 1 * q182 + 1 * q178)
    (h6 : 0 ≤ 1 * t7 - 1 * q201 - 1 * q166)
    (h7 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t12 - 2 * t8 - 2 * t7 + 1 * q166 + 1 * q179 + 1 * q195)
    (h8 : 0 ≤ 1 * t8 - 1 * q179 - 1 * q198)
    (h9 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t12 - 2 * t4 - 1 * t7 - 1 * t6 + 1 * q195 + 1 * q168)
    (h10 : 0 ≤ 1 * t12 - 1 * q175 - 1 * q199)
    (h11 : 0 ≤ 1 * t6 - 1 * q168 - 1 * q173)
    (h12 : 0 ≤ 1 * a - 4 * b + 2 * t6 + 2 * t7)
    (h13 : 0 ≤ 2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t8 - 1 * t11 - 1 * t7 - 1 * t5 - 2 * t12 + 1 * q195 + 1 * q208 + 1 * q184)
    (h14 : 0 ≤ 1 * b - 1 * t4 - 2 * t3 + 1 * q173)
    (h15 : 0 ≤ 1 * a - 4 * b + 1 * t8 + 2 * t4)
    (h16 : 0 ≤ 1 * t12 - 1 * q184 - 1 * q182)
    (h17 : 0 ≤ 1 * a - 4 * b + 4 * t12)
    (h18 : 0 ≤ 1 * t12 - 1 * q178 - 1 * q184)
    (h19 : 0 ≤ 1 * t12 - 1 * q179 - 1 * q195)
    (h20 : 0 ≤ 1 * t8 - 1 * q166 - 1 * q208)
    (h21 : 0 ≤ 2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t3 - 2 * t8 - 2 * t12 - 1 * t6 + 1 * q168 + 2 * q179)
    (h22 : 0 ≤ 1 * a - 4 * b + 2 * t7 + 2 * t11)
    : 15059 * a ≤ 5756 * M := by
  have s0 := Int.mul_nonneg (by decide : (0 : Int) ≤ 128) h0
  have s1 := Int.add_nonneg s0 (Int.mul_nonneg (by decide : (0 : Int) ≤ 6631) h1)
  have s2 := Int.add_nonneg s1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 128) h2)
  have s3 := Int.add_nonneg s2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 400) h3)
  have s4 := Int.add_nonneg s3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 584) h4)
  have s5 := Int.add_nonneg s4 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h5)
  have s6 := Int.add_nonneg s5 (Int.mul_nonneg (by decide : (0 : Int) ≤ 128) h6)
  have s7 := Int.add_nonneg s6 (Int.mul_nonneg (by decide : (0 : Int) ≤ 344) h7)
  have s8 := Int.add_nonneg s7 (Int.mul_nonneg (by decide : (0 : Int) ≤ 584) h8)
  have s9 := Int.add_nonneg s8 (Int.mul_nonneg (by decide : (0 : Int) ≤ 568) h9)
  have s10 := Int.add_nonneg s9 (Int.mul_nonneg (by decide : (0 : Int) ≤ 128) h10)
  have s11 := Int.add_nonneg s10 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1498) h11)
  have s12 := Int.add_nonneg s11 (Int.mul_nonneg (by decide : (0 : Int) ≤ 702) h12)
  have s13 := Int.add_nonneg s12 (Int.mul_nonneg (by decide : (0 : Int) ≤ 216) h13)
  have s14 := Int.add_nonneg s13 (Int.mul_nonneg (by decide : (0 : Int) ≤ 202) h14)
  have s15 := Int.add_nonneg s14 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2548) h15)
  have s16 := Int.add_nonneg s15 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h16)
  have s17 := Int.add_nonneg s16 (Int.mul_nonneg (by decide : (0 : Int) ≤ 546) h17)
  have s18 := Int.add_nonneg s17 (Int.mul_nonneg (by decide : (0 : Int) ≤ 108) h18)
  have s19 := Int.add_nonneg s18 (Int.mul_nonneg (by decide : (0 : Int) ≤ 1364) h19)
  have s20 := Int.add_nonneg s19 (Int.mul_nonneg (by decide : (0 : Int) ≤ 216) h20)
  have s21 := Int.add_nonneg s20 (Int.mul_nonneg (by decide : (0 : Int) ≤ 802) h21)
  have s22 := Int.add_nonneg s21 (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) h22)
  have eqn :
    128 * (2 * M - 9 * a + 15 * b - 4 * t3 - 2 * t6 - 1 * t12 - 3 * t4 - 1 * t8 + 1 * q199 + 1 * q173 + 1 * q168) +
    6631 * (1 * a - 4 * b + 2 * t3) +
    128 * (2 * M - 9 * a + 15 * b - 4 * t3 - 3 * t7 - 1 * t4 - 1 * t8 - 2 * t12 + 1 * q195 + 1 * q175 + 1 * q201) +
    400 * (1 * a - 4 * b + 1 * t7 + 2 * t5 + 1 * t11) +
    584 * (2 * M - 9 * a + 15 * b - 4 * t4 - 1 * t5 - 2 * t6 - 3 * t3 - 1 * t8 + 2 * q173 + 1 * q198) +
    108 * (2 * M - 9 * a + 15 * b - 1 * t7 - 2 * t11 - 4 * t3 - 1 * t6 - 1 * t4 - 2 * t12 + 1 * q195 + 1 * q182 + 1 * q178) +
    128 * (1 * t7 - 1 * q201 - 1 * q166) +
    344 * (2 * M - 9 * a + 15 * b - 5 * t3 - 2 * t12 - 2 * t8 - 2 * t7 + 1 * q166 + 1 * q179 + 1 * q195) +
    584 * (1 * t8 - 1 * q179 - 1 * q198) +
    568 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t12 - 2 * t4 - 1 * t7 - 1 * t6 + 1 * q195 + 1 * q168) +
    128 * (1 * t12 - 1 * q175 - 1 * q199) +
    1498 * (1 * t6 - 1 * q168 - 1 * q173) +
    702 * (1 * a - 4 * b + 2 * t6 + 2 * t7) +
    216 * (2 * M - 9 * a + 15 * b - 5 * t3 - 1 * t8 - 1 * t11 - 1 * t7 - 1 * t5 - 2 * t12 + 1 * q195 + 1 * q208 + 1 * q184) +
    202 * (1 * b - 1 * t4 - 2 * t3 + 1 * q173) +
    2548 * (1 * a - 4 * b + 1 * t8 + 2 * t4) +
    108 * (1 * t12 - 1 * q184 - 1 * q182) +
    546 * (1 * a - 4 * b + 4 * t12) +
    108 * (1 * t12 - 1 * q178 - 1 * q184) +
    1364 * (1 * t12 - 1 * q179 - 1 * q195) +
    216 * (1 * t8 - 1 * q166 - 1 * q208) +
    802 * (2 * M - 9 * a + 15 * b - 1 * t4 - 5 * t3 - 2 * t8 - 2 * t12 - 1 * t6 + 1 * q168 + 2 * q179) +
    16 * (1 * a - 4 * b + 2 * t7 + 2 * t11) =
      5756 * M - 15059 * a := by omega
  rw [eqn] at s22
  omega
#print axioms upper53

theorem primeComparison : 8 * 739 < 21 * 282 ∧ 8 * 15059 < 21 * 5756 := by decide
end PrimeDual
