/-!
Affine orbit bounds for order-two Boolean moment matrices.
Lean 4.35, standard library only. All quantities have common integer scales.
The identities grouping concrete row unions, and the construction of the
averaging measure, are external obligations. No numerical optimization is used
in the following implication.
-/
namespace AffineInterval

def mag (c : Int) := if c < 0 then -c else c

theorem term_le (c x D : Int) (lo : -D ≤ x) (hi : x ≤ D) :
    c * x ≤ mag c * D := by
  unfold mag
  split
  · next h =>
      have h' := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ -c by omega)
      rw [Int.neg_mul, Int.mul_neg, Int.neg_mul] at h'
      rw [Int.neg_mul]
      omega
  · next h => exact Int.mul_le_mul_of_nonneg_left hi (by omega)

-- Each term is the coefficient and the ungrouped, scaled moment.
abbrev Term := Int × Int

def weight : List Term → Int
  | [] => 0
  | t :: ts => t.1 + weight ts

def mass : List Term → Int
  | [] => 0
  | t :: ts => mag t.1 + mass ts

def evaluate : List Term → Int
  | [] => 0
  | t :: ts => t.1 * t.2 + evaluate ts

theorem collapse (ts : List Term) (v E : Int)
    (near : ∀ t ∈ ts, -E ≤ t.2 - v ∧ t.2 - v ≤ E) :
    evaluate ts ≤ weight ts * v + mass ts * E := by
  induction ts with
  | nil => simp [evaluate, weight, mass]
  | cons t ts ih =>
    have h := near t (by simp)
    have ht := term_le t.1 (t.2 - v) E h.1 h.2
    rw [Int.mul_sub] at ht
    have hr := ih (fun s hs => near s (List.mem_cons_of_mem _ hs))
    simp only [evaluate, weight, mass, Int.add_mul]
    omega

structure Orbit where
  center : Int
  terms : List Term

def Valid (o : Orbit) (D E : Int) : Prop :=
  (-D ≤ o.center ∧ o.center ≤ D) ∧
  ∀ t ∈ o.terms, -E ≤ t.2 - o.center ∧ t.2 - o.center ≤ E

def residual : List Orbit → Int
  | [] => 0
  | o :: os => mag (weight o.terms) + residual os

def variation : List Orbit → Int
  | [] => 0
  | o :: os => mass o.terms + variation os

def total : List Orbit → Int
  | [] => 0
  | o :: os => evaluate o.terms + total os

theorem orbit_bound (os : List Orbit) (D E : Int)
    (valid : ∀ o ∈ os, Valid o D E) :
    total os ≤ residual os * D + variation os * E := by
  induction os with
  | nil => simp [total, residual, variation]
  | cons o os ih =>
    have h := valid o (by simp)
    have he := collapse o.terms o.center E h.2
    have hc := term_le (weight o.terms) o.center D h.1.1 h.1.2
    have hr := ih (fun s hs => valid s (List.mem_cons_of_mem _ hs))
    simp only [total, residual, variation, Int.add_mul]
    omega

variable {ι : Type}
def quadratic (rows : List ι) (M : ι → ι → Int) (h : ι → Int) : Int :=
  (rows.map fun i => (rows.map fun j => h i * h j * M i j).sum).sum

def PSD (rows : List ι) (M : ι → ι → Int) : Prop :=
  ∀ h, 0 ≤ quadratic rows M h

theorem gram_nonneg (rows : List ι) (M : ι → ι → Int) (psd : PSD rows M)
    (cols : List (ι → Int)) : 0 ≤ (cols.map (quadratic rows M)).sum := by
  induction cols with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (psd h) ih

/-- With E = 0 this is the affine-invariant dual bound. Otherwise the
    additional term is the error from grouping nearby moments. -/
theorem affine_gram_sound (rows : List ι) (M : ι → ι → Int) (psd : PSD rows M)
    (cols : List (ι → Int)) (os : List Orbit) (D E Q obj c : Int)
    (valid : ∀ o ∈ os, Valid o D E)
    (expand : Q * obj + (cols.map (quadratic rows M)).sum = c * D + total os) :
    Q * obj ≤ (c + residual os) * D + variation os * E := by
  have hg := gram_nonneg rows M psd cols
  have hb := orbit_bound os D E valid
  rw [Int.add_mul]
  omega

/-- For exact identities the nonconstant terms vanish identically. -/
theorem exact_bound (rows : List ι) (M : ι → ι → Int) (psd : PSD rows M)
    (cols : List (ι → Int)) (D Q obj : Int)
    (expand : Q * obj + (cols.map (quadratic rows M)).sum = Q * (8 * D))
    (pos : 0 < Q) : obj ≤ 8 * D := by
  have hg := gram_nonneg rows M psd cols
  exact Int.le_of_mul_le_mul_left (by omega : Q * obj ≤ Q * (8 * D)) pos

#print axioms affine_gram_sound
#print axioms exact_bound
end AffineInterval
