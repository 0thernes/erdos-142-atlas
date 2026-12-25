import Lean

theorem square_nonneg (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · have hn : 0≤ -x := by omega
    have hh := Int.mul_nonneg hn hn
    simpa [Int.mul_neg, Int.neg_mul] using hh

theorem scaled_partial_deficit (X M : Int) :
    4161600*(1040400*X*X-586790*X*M+82901*M*M)
      = (2080800*X-586790*M)*(2080800*X-586790*M)+678297500*M*M := by
  grind

theorem positive_partial_deficit (X M : Int) (hm : 0<M) :
    0 < 1040400*X*X-586790*X*M+82901*M*M := by
  have h := scaled_partial_deficit X M
  have hsq := square_nonneg (2080800*X-586790*M)
  have hpos := Int.mul_pos (show 0<678297500*M by omega) hm
  omega

-- Integer identities for the three pieces of the exact affine-weight row
-- integral, with L,H,A in a common arbitrary denominator M.
theorem row_mass_identity (L H A M : Int) :
    (L+H)*M+(L-2*H)*A+L*L-2*H*H
       = L*(M+A+L)+H*(M-2*A-2*H) := by grind

-- Scale all coordinates by 6M; for a full row L=3M,H=3M/2
-- use common scaling 12M, so L=6M,H=3M.
theorem full_row_cancels (A M : Int) :
    (6*M+3*M)*(12*M)+(6*M-2*(3*M))*A+(6*M)*(6*M)-2*(3*M)*(3*M)
      = 126*M*M := by grind

-- Convex quadratic 2v^2 has nonnegative chord gap, denominator common.
theorem convex_chord_gap (L R T : Int) :
    (R-T)*(2*L*L)+(T-L)*(2*R*R)-(R-L)*(2*T*T)
      = 2*(R-L)*(T-L)*(R-T) := by grind

theorem convex_chord_nonnegative (L R T : Int) (hl : L≤T) (hr : T≤R) :
    0≤(R-T)*(2*L*L)+(T-L)*(2*R*R)-(R-L)*(2*T*T) := by
  rw [convex_chord_gap]
  have h1 : 0≤2*(R-L) := by omega
  have h2 := Int.mul_nonneg h1 (show 0≤T-L by omega)
  exact Int.mul_nonneg h2 (show 0≤R-T by omega)

-- Cross-multiplied exact rational bounds; denominators are positive.
theorem slope_gu_bounds :
    (113 : Nat)*418609 ≤ 481056*100 ∧
    768*100 ≤ 119*647 ∧
    129*2930263 ≤ 1932144*200 ∧
    3072*25 ≤ 17*4529 := by decide

theorem slope_lewis_bounds :
    (113 : Nat)*10351 ≤ 12288*100 ∧
    12288*100 ≤ 119*10351 ∧
    129*74976433400 ≤ 48735470471*200 ∧
    24576*25 ≤ 17*36217 := by decide

theorem scalar_case_checks :
    (881 : Nat)*20 < 13*1500 ∧ 119*20 < 13*200 ∧
    7*13600 < 8*11947 ∧ 3577*20 < 13*6000 ∧
    892363*6450 < 4121*1500000 ∧ 169<200 := by decide

#print axioms scaled_partial_deficit
#print axioms positive_partial_deficit
#print axioms row_mass_identity
#print axioms full_row_cancels
#print axioms convex_chord_nonnegative
#print axioms slope_gu_bounds
#print axioms slope_lewis_bounds
#print axioms scalar_case_checks
