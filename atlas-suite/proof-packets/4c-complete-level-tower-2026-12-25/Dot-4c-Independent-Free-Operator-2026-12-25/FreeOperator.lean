import Lean

theorem square_gap (A L M : Int) :
    (16*A*A+40*A*M+17*M*M) -
    (48*A*M+16*M*M-16*L*M+64*A*L-64*L*L)
      =(8*L-4*A+M)*(8*L-4*A+M) := by
  grind

theorem square_nonneg (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · have hn : 0≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    simpa [Int.mul_neg, Int.neg_mul] using hm

theorem polynomial_upper (A L M : Int) :
    48*A*M+16*M*M-16*L*M+64*A*L-64*L*L
      ≤16*A*A+40*A*M+17*M*M := by
  have h := square_gap A L M
  have hs := square_nonneg (8*L-4*A+M)
  omega

theorem rate_gap (A M : Int) :
    289*128*M*M-784*(16*A*A+40*A*M+17*M*M)
      = (17*M-28*A)*(448*A+1392*M) := by
  grind

theorem monotone_ceiling (A L M : Int)
    (ha : 0≤A) (hm : 0≤M) (hcap : 28*A≤17*M) :
    784*(48*A*M+16*M*M-16*L*M+64*A*L-64*L*L)
       ≤289*128*M*M := by
  have h1 := polynomial_upper A L M
  have h2 := rate_gap A M
  have hnon := Int.mul_nonneg (show 0≤17*M-28*A by omega)
    (show 0≤448*A+1392*M by omega)
  omega

#print axioms square_gap
#print axioms polynomial_upper
#print axioms rate_gap
#print axioms monotone_ceiling

theorem paired_before (M H L Q : Int)
    (hH : H≤M) (hQ : 4*Q≤M-4*L) :
    8*Q*(M-H)≤2*(M-H)*(M-4*L) := by
  have hm := Int.mul_le_mul_of_nonneg_left (show 8*Q≤2*(M-4*L) by omega) (show 0≤M-H by omega)
  have h1 : (M-H)*(8*Q)=8*Q*(M-H) := by grind
  have h2 : (M-H)*(2*(M-4*L))=2*(M-H)*(M-4*L) := by grind
  omega

theorem paired_after (M H L Q : Int)
    (hH : 0≤H) (hQ : M-4*L≤4*Q) :
    8*Q*(M-H)-2*M*(4*L-M+4*Q)≤2*(M-H)*(M-4*L) := by
  have hnon := Int.mul_nonneg (show 0≤2*H by omega) (show 0≤4*L-M+4*Q by omega)
  have he : 2*(M-H)*(M-4*L) -
      (8*Q*(M-H)-2*M*(4*L-M+4*Q))=(2*H)*(4*L-M+4*Q) := by grind
  omega

theorem arbitrary_cut_scalar (M A H : Int)
    (hm : 0≤M) (ha : 4*A≤3*M) (hh : 2*H≤M) :
    2*A+2*H+M≤ 8*M := by omega

theorem nonmonotone_rational_ceiling (M A H : Int)
    (hm : 0≤M) (ha : 1000*A≤641*M) (hh : 2*H≤M) :
    1000000*(2*A+2*H+M) ≤ 8*641*641*M := by omega

#print axioms paired_before
#print axioms paired_after
#print axioms nonmonotone_rational_ceiling
