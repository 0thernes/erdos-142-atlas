import Std
namespace DyadicSingular

/-- Exact dyadic integer grid: every nonnegative multiple of a period
    preserves a periodic score. This is the discrete aliasing component,
    not the measure-theoretic averaging theorem. -/
theorem period_mul (f : Int → Int) (p : Int) (h : ∀ x, f (x+p)=f x)
    (x : Int) (n : Nat) : f (x+(n:Int)*p)=f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x+((n+1:Nat):Int)*p = (x+(n:Int)*p)+p := by
      push_cast
      grind [Int.add_mul]
    rw [he, h, ih]

/-- The negative shift follows from the positive shift. -/
theorem period_mul_neg (f : Int → Int) (p : Int) (h : ∀ x, f (x+p)=f x)
    (x : Int) (n : Nat) : f (x-(n:Int)*p)=f x := by
  have hp := period_mul f p h (x-(n:Int)*p) n
  rw [Int.sub_add_cancel] at hp
  exact hp.symm

/-- At an integer-grid shift which is a period multiple, the symmetric
    midpoint defect of any periodic score vanishes exactly. -/
theorem period_defect_zero (f : Int → Int) (p : Int) (h : ∀ x, f (x+p)=f x)
    (x : Int) (n : Nat) : f (x+(n:Int)*p)+f (x-(n:Int)*p)-2*f x=0 := by
  rw [period_mul f p h x n, period_mul_neg f p h x n]
  omega

/-- Fine dyadic scales alias exactly on a dyadic grid; factorization remains
    true for every pair of scales, without finite enumeration. -/
theorem dyadic_multiple (j m : Nat) (h : m≤j) :
    2^j=2^(j-m)*2^m := by
  rw [← Nat.pow_add, Nat.sub_add_cancel h]

#print axioms period_mul
#print axioms period_mul_neg
#print axioms period_defect_zero
#print axioms dyadic_multiple
end DyadicSingular
