import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace BinaryFlags
abbrev B := ZMod 2

theorem binary_double (x : B) : x + x = 0 := by
  fin_cases x <;> decide

/-- The two linear combinations of the free-row matrix have the same
bilinear sum; characteristic two cancels it. This is the full block
orthogonality identity, not a fixed-dimensional table. -/
theorem dual_block_orthogonal {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → B) (u : I → B) (v : J → B) :
    (∑ i, u i * ∑ j, M i j * v j) +
    (∑ j, (∑ i, u i * M i j) * v j) = 0 := by
  have h : (∑ i, u i * ∑ j, M i j * v j) =
      (∑ j, (∑ i, u i * M i j) * v j) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [h]
  exact binary_double _

/-- Actual common-lower residual relation for three cyclic words; all
coordinates cancel, even across arbitrary ambient dimension. -/
theorem lower_cycle {I : Type*} (a b c : I → B) :
    ∀ i, (a i + b i) + (b i + c i) + (c i + a i) = 0 := by
  intro i
  calc
    _ = (a i + a i) + (b i + b i) + (c i + c i) := by ring
    _ = 0 := by simp [binary_double]

/-- At the common upper endpoint work on the pivot row space modulo
the common columns. The two coordinate basis vectors span the
two-dimensional quotient. For a cyclic triple the three induced
functionals add to zero on this entire quotient. -/
theorem upper_cycle {V : Type*} [AddCommGroup V] [Module B V]
    (u v : V) (f g h : V →ₗ[B] B)
    (span : ∀ x : V, ∃ a b : B, x = a • u + b • v)
    (fu : f u = 1) (fv : f v = 0)
    (gv : g v = 1) (gw : g (u + v) = 0)
    (hu : h u = 0) (hw : h (u + v) = 1) :
    ∀ x : V, f x + g x + h x = 0 := by
  have gu : g u = 1 := by
    rw [map_add, gv] at gw
    have := congrArg (fun x : B => x + 1) gw
    simpa [add_assoc, binary_double] using this
  have hv : h v = 1 := by simpa [map_add, hu] using hw
  intro x
  obtain ⟨a,b,rfl⟩ := span x
  simp only [map_add,map_smul, fu, fv, gu, gv, hu, hv,
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  calc
    _ = (a + a) + (b + b) := by ring
    _ = 0 := by simp [binary_double]

/-- In the L mixed case the two residual columns have coordinates
(1,c) and (1,1+c), in basis rows a,b. The normalized functionals
annihilate one and read one on the other. -/
theorem l_mixed_dual (c : B) :
    c + c = 0 ∧ c + (1+c) = 1 ∧
    (1+c) + c = 1 ∧ (1+c) + (1+c) = 0 ∧ c ≠ 1+c := by
  refine ⟨binary_double _, ?_, ?_, binary_double _, ?_⟩
  · calc c+(1+c) = 1+(c+c) := by ring
         _ = 1 := by simp [binary_double]
  · calc (1+c)+c = 1+(c+c) := by ring
         _ = 1 := by simp [binary_double]
  · intro he
    simp [add_comm] at he

/-- Adding the same other reading (whether from ell or v) preserves
opposite binary labels. -/
theorem opposite_after_shared (c d : B) : c+d ≠ (1+c)+d := by
  fin_cases c <;> fin_cases d <;> decide

/-- Row-wise constant offsets commute with taking the min of three columns.
This is the exact compression used by the independent 371-profile replay. -/
def min3 (a b c : Nat) : Nat := min (min a b) c
theorem min3_shift (a b c d : Nat) :
    min3 (a+d) (b+d) (c+d) = min3 a b c + d := by
  unfold min3
  omega

def rowMin (M : Fin 3 → Fin 3 → Nat) (r : Fin 3) : Nat :=
  min3 (M r 0) (M r 1) (M r 2)

def tableMin (M : Fin 3 → Fin 3 → Nat) : Nat :=
  min3 (rowMin M 0) (rowMin M 1) (rowMin M 2)

theorem table_row_offset (M : Fin 3 → Fin 3 → Nat) (c : Fin 3 → Nat) :
    tableMin (fun r h => M r h + c r) =
      min3 (rowMin M 0+c 0) (rowMin M 1+c 1) (rowMin M 2+c 2) := by
  unfold tableMin rowMin
  simp only [min3_shift]

theorem profile_exponent_bound (S F T : Nat) (h : S+F+T ≤ 12) (ht : T ≤ 5) :
    S+2*F+5*T ≤ 39 := by omega

theorem exact_denominator_no_wrap : 3^39 < 2^64 := by decide +kernel

end BinaryFlags
#print axioms BinaryFlags.binary_double
#print axioms BinaryFlags.dual_block_orthogonal
#print axioms BinaryFlags.lower_cycle
#print axioms BinaryFlags.upper_cycle
#print axioms BinaryFlags.l_mixed_dual
#print axioms BinaryFlags.opposite_after_shared

#print axioms BinaryFlags.min3_shift
#print axioms BinaryFlags.table_row_offset
#print axioms BinaryFlags.profile_exponent_bound
#print axioms BinaryFlags.exact_denominator_no_wrap
