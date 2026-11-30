import Std

/-! Small kernel-reduced witnesses for three-term progressions at specified steps.
    Bits 0 through q-1 correspond to the q consecutive sites of a window. -/

namespace SparseSteps

def weight (mask width : Nat) : Nat :=
  ((List.range width).filter fun i => mask.testBit i).length

def hasTriple (mask start step : Nat) : Bool :=
  mask.testBit start && mask.testBit (start + step) && mask.testBit (start + 2 * step)

def freeInWindow (mask width : Nat) (steps : List Nat) : Bool :=
  steps.all fun d => (List.range (width - 2 * d)).all fun a => !(hasTriple mask a d)

def cyclicFree (mask period : Nat) (steps : List Nat) : Bool :=
  steps.all fun d => (List.range period).all fun a =>
    !(mask.testBit a && mask.testBit ((a + d) % period) && mask.testBit ((a + 2*d) % period))

/-- Any admissible seven-site window contains at most four occupied sites. -/
theorem sevenWindow :
    ∀ m : Fin 128, freeInWindow m.val 7 [1, 3] = true → weight m.val 7 ≤ 4 := by decide

/-- The four occupied residues 0,2,3,5 modulo seven match the window bound. -/
theorem sevenPeriodic :
    cyclicFree 45 7 [1, 3] = true ∧ weight 45 7 = 4 := by decide

/-- An initially proposed four-site mask contains the wrapped triple 1,4,0. -/
theorem rejectedMask : cyclicFree 51 7 [1, 3] = false := by decide

/-- Residues 0,1,3,4 modulo nine avoid every nonzero step modulo nine. -/
theorem ninePeriodic :
    cyclicFree 27 9 [1, 2, 3, 4, 5, 6, 7, 8] = true ∧ weight 27 9 = 4 := by decide

#print axioms sevenWindow
#print axioms sevenPeriodic
#print axioms rejectedMask
#print axioms ninePeriodic

end SparseSteps
