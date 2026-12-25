import Lean
-- Exact scalar checks for the rational dichotomy and balancing exponents.
theorem runThreshold : 126^2 * 59 < 125^2 * 60 := by decide
theorem strengthenedThreshold : 126^2 * 170 < 125^2 * 173 := by decide
theorem exponentBalance : 2 * 17 * 6 + 11 * 2 * 3 = 15 * 3 * 6 := by decide
theorem pairExponent : 2 * 19 * 17 = 173 * 2 + 15 * 20 := by decide
#print axioms runThreshold
#print axioms strengthenedThreshold
#print axioms exponentBalance
#print axioms pairExponent
