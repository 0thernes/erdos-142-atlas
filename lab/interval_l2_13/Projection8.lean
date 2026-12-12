/-!
# Pair moments in an affine eight-site window

Use the sites -3 to 4. Index 0 denotes the singleton row u = x_0.
Any other index i denotes the pair row p_i = x_0 x_i. The Gram
entries are moments of unions. Scale all entries by the same positive
integer so that the argument can use just the Lean prelude.

The theorem needs only these seven rows. It uses two affine coincidences
of triples, both by reflection in 1/2. It allows signed third moments.
-/
namespace Projection8

abbrev Term := Int × Int
abbrev Gram := Int → Int → Int

/-- A row of the upper triangular part, excluding the diagonal. -/
def cross (G : Gram) (i : Int) : List Term → Int
  | [] => 0
  | (j, d) :: ts => d * G i j + cross G i ts

/-- A quadratic form in sparse coordinates (row, coefficient).
    For symmetric G this is the full double sum. -/
def quad (G : Gram) : List Term → Int
  | [] => 0
  | (i, c) :: ts =>
    c * c * G i i + (2 * c) * cross G i ts + quad G ts

def inWindow (i : Int) : Prop := -3 ≤ i ∧ i ≤ 4

def PSD (G : Gram) : Prop :=
  ∀ ts : List Term, (∀ t ∈ ts, inWindow t.1) → 0 ≤ quad G ts

/-- The union of the singleton and a pair is that pair. The four
    zero entries use the triples {0,1,2}, {-2,0,2}, {0,2,4},
    and {-3,0,3}. The reflected supports remain in the window. -/
structure AffineRows (G : Gram) (a b : Int) : Prop where
  singleton : G 0 0 = a
  pair : ∀ i, inWindow i → i ≠ 0 → G i i = b ∧ G i 0 = b ∧ G 0 i = b
  ap12 : G 1 2 = 0
  apm2 : G (-2) 2 = 0
  ap42 : G 4 2 = 0
  ap33 : G 3 (-3) = 0
  reflected3 : G 3 1 = G 1 (-2)
  reflected4 : G (-3) 1 = G 1 4

def first (j : Int) : List Term := [(1, 3), (j, 3), (0, -5), (2, 5)]
def last : List Term := [(3, 3), (-3, 3), (1, -2), (0, -2)]

set_option maxHeartbeats 2000000 in
theorem squares (G : Gram) (a b : Int) (h : AffineRows G a b) :
    2 * (quad G (first (-2)) + quad G (first 4)) + 3 * quad G last =
    112 * a - 250 * b := by
  have h1 := h.pair 1 (by simp [inWindow]) (by decide)
  have h2 := h.pair 2 (by simp [inWindow]) (by decide)
  have h3 := h.pair 3 (by simp [inWindow]) (by decide)
  have h4 := h.pair 4 (by simp [inWindow]) (by decide)
  have hm2 := h.pair (-2) (by simp [inWindow]) (by decide)
  have hm3 := h.pair (-3) (by simp [inWindow]) (by decide)
  simp only [first, last, quad, cross, h.singleton, h.ap12, h.apm2, h.ap42,
    h.ap33, h.reflected3, h.reflected4, h1.1, h1.2.1, h2.1, h2.2.2,
    h3.1, h3.2.1, h4.1, h4.2.1, hm2.1, hm2.2.1, hm3.1, hm3.2.1]
  omega

theorem pair_bound (G : Gram) (a b : Int) (h : AffineRows G a b) (p : PSD G) :
    125 * b ≤ 56 * a := by
  have hA := p (first (-2)) (by simp [first, inWindow])
  have hB := p (first 4) (by simp [first, inWindow])
  have hC := p last (by simp [last, inWindow])
  have hS := squares G a b h
  omega

/-- The upper verifier uses Q = scale squared and t = pair coefficient
    plus the absolute residual on higher moments. No division is needed. -/
theorem refined (a b D c Q r t : Int)
    (hb : 0 ≤ b) (proj : 125 * b ≤ 56 * a)
    (expansion : Q * a ≤ c * D + r * a + t * b) :
    (125 * (Q - r) - 56 * (max 0 t)) * a ≤ 125 * c * D := by
  have aux : 125 * (t * b) ≤ 56 * (max 0 t * a) := by
    have hm : 0 ≤ max 0 t := by omega
    have hstep := Int.mul_le_mul_of_nonneg_left proj hm
    rw [Int.mul_left_comm (max 0 t) 125, Int.mul_left_comm (max 0 t) 56] at hstep
    have hk := Int.mul_le_mul_of_nonneg_right (show t ≤ max 0 t by omega) hb
    omega
  rw [Int.sub_mul, Int.mul_assoc, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
  omega

#print axioms squares
#print axioms pair_bound
#print axioms refined
end Projection8
