import Squares23

open Lasserre3CyclicSOS Angle16.Anchor Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel23

theorem cycleCheck : shape 23 2 inv reps W 94875586135 bs = true := by decide +kernel
theorem signCheck : targets 23 reps 94875586135 13750022385 bs = true := by decide +kernel
theorem checkedRow0 : [g0].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow1 : [g1].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow2 : [g2].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow3 : [g3].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow4 : [g4].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow5 : [g5].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow6 : [g6].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow7 : [g7].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow8 : [g8].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow9 : [g9].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow10 : [g10].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow11 : [g11].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow12 : [g12].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow13 : [g13].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow14 : [g14].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow15 : [g15].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow16 : [g16].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow17 : [g17].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow18 : [g18].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow19 : [g19].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow20 : [g20].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow21 : [g21].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow22 : [g22].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow23 : [g23].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem checkedRow24 : [g24].all (checkRow 23 inv reps W cs) = true := by decide +kernel
theorem orbitRows : bs.all (checkRow 23 inv reps W cs) = true :=
  (combine (combine (combine (combine checkedRow0 (combine checkedRow1 checkedRow2)) (combine checkedRow3 (combine checkedRow4 checkedRow5))) (combine (combine checkedRow6 (combine checkedRow7 checkedRow8)) (combine checkedRow9 (combine checkedRow10 checkedRow11)))) (combine (combine (combine checkedRow12 (combine checkedRow13 checkedRow14)) (combine checkedRow15 (combine checkedRow16 checkedRow17))) (combine (combine checkedRow18 (combine checkedRow19 checkedRow20)) (combine (combine checkedRow21 checkedRow22) (combine checkedRow23 checkedRow24)))))

theorem upper_bound (D : Int) (μ : Nat → Int) (hm : CyclicLasserrePos 23 3 D μ) :
    13750022385 * sumList (List.range 23) (fun i => μ (1 <<< i)) ≤ 94875586135 * D :=
  Angle16.Anchor.upper cycleCheck signCheck orbitRows D μ hm

end Kernel23
