namespace IntervalNumerics
theorem positive_denominator :
    0 < 125 * ((10:Int)^24 - (-2366365270702230988)) - 56 * max 0 ((-105040200077761138035) + 4150953059057550074530) := by decide +kernel
theorem numerical_upper :
    100000000 * (125 * (275742449958682440084083 : Int)) <
    27624251 * (125 * (10^24 - (-2366365270702230988)) - 56 * max 0 ((-105040200077761138035) + 4150953059057550074530)) := by decide +kernel
theorem perturbation_constants :
    4 * 60 - 5 * 17 > 2 * 4 * 17 ∧
    (72 * 3 + 6 * 22 + 18 * 2) * 3 ≤ 384 * 3 ∧
    384 * 7 > 2687 := by decide +kernel
#print axioms numerical_upper
end IntervalNumerics
