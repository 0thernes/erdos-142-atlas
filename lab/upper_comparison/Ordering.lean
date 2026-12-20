-- Exact comparisons of exponents only. No analytic hypothesis is discharged here.
namespace ExponentAudit

theorem increasing :
    17 < 3*6 ∧ 3*11 < 2*17 ∧ 2*5 < 11 ∧ 4 < 5 ∧
    74257 < 4*20000 ∧ 20000*3712825 < 1000000*74257 ∧
    3712817 < 3712825 ∧ 1000000*297 < 80*3712817 ∧ 80*100 < 27*297 := by
  decide +kernel

theorem gaps :
    2*17 - 3*11 = 1 ∧
    80*3712817 - 297*1000000 = 6340*4 ∧
    297*3712817 = 1102706649 ∧
    27*297 - 80*100 = 19 := by
  decide +kernel

-- Fixed-exponent thresholds for Mixed and Conditional columns.
theorem latest :
    80*928121 < 250000*297 ∧
    250000*37109 < 10000*928121 ∧
    10000*928121 - 250000*37109 = 3960000 ∧
    37109*928121 = 34441642189 ∧
    10000*308 < 83*37109 ∧ 83*100 < 27*308 := by
  decide +kernel

-- Cross multiplication of the interpolation identity in Compression, Section 2.
theorem interpolation (r l b v : Int) :
    ((r*l-1)*v+(1-l)*(b-r*v))*(r+1)-(r-1)*l*b =
      (r+1-2*r*l)*(b-(r+1)*v) := by
  grind

end ExponentAudit
#print axioms ExponentAudit.increasing
#print axioms ExponentAudit.gaps
#print axioms ExponentAudit.latest
#print axioms ExponentAudit.interpolation
