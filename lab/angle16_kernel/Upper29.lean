import Squares29

open Lasserre3CyclicSOS Angle16.Anchor Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel29

theorem cycleCheck : shape 29 7 inv reps W 146822797541 bs = true := by decide +kernel
theorem signCheck : targets 29 reps 146822797541 17499266953 bs = true := by decide +kernel
theorem checkedRow0 : [g0].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow1 : [g1].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow2 : [g2].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow3 : [g3].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow4 : [g4].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow5 : [g5].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow6 : [g6].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow7 : [g7].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow8 : [g8].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow9 : [g9].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow10 : [g10].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow11 : [g11].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow12 : [g12].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow13 : [g13].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow14 : [g14].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow15 : [g15].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow16 : [g16].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow17 : [g17].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow18 : [g18].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow19 : [g19].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow20 : [g20].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow21 : [g21].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow22 : [g22].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow23 : [g23].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow24 : [g24].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow25 : [g25].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow26 : [g26].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow27 : [g27].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow28 : [g28].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow29 : [g29].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow30 : [g30].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow31 : [g31].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow32 : [g32].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow33 : [g33].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow34 : [g34].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow35 : [g35].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow36 : [g36].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow37 : [g37].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow38 : [g38].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow39 : [g39].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow40 : [g40].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow41 : [g41].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow42 : [g42].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow43 : [g43].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow44 : [g44].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow45 : [g45].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow46 : [g46].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow47 : [g47].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow48 : [g48].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow49 : [g49].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow50 : [g50].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow51 : [g51].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow52 : [g52].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow53 : [g53].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow54 : [g54].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow55 : [g55].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow56 : [g56].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow57 : [g57].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem checkedRow58 : [g58].all (checkRow 29 inv reps W cs) = true := by decide +kernel
theorem orbitRows : bs.all (checkRow 29 inv reps W cs) = true :=
  (combine (combine (combine (combine (combine checkedRow0 (combine checkedRow1 checkedRow2)) (combine (combine checkedRow3 checkedRow4) (combine checkedRow5 checkedRow6))) (combine (combine checkedRow7 (combine checkedRow8 checkedRow9)) (combine (combine checkedRow10 checkedRow11) (combine checkedRow12 checkedRow13)))) (combine (combine (combine checkedRow14 (combine checkedRow15 checkedRow16)) (combine (combine checkedRow17 checkedRow18) (combine checkedRow19 checkedRow20))) (combine (combine (combine checkedRow21 checkedRow22) (combine checkedRow23 checkedRow24)) (combine (combine checkedRow25 checkedRow26) (combine checkedRow27 checkedRow28))))) (combine (combine (combine (combine checkedRow29 (combine checkedRow30 checkedRow31)) (combine (combine checkedRow32 checkedRow33) (combine checkedRow34 checkedRow35))) (combine (combine (combine checkedRow36 checkedRow37) (combine checkedRow38 checkedRow39)) (combine (combine checkedRow40 checkedRow41) (combine checkedRow42 checkedRow43)))) (combine (combine (combine checkedRow44 (combine checkedRow45 checkedRow46)) (combine (combine checkedRow47 checkedRow48) (combine checkedRow49 checkedRow50))) (combine (combine (combine checkedRow51 checkedRow52) (combine checkedRow53 checkedRow54)) (combine (combine checkedRow55 checkedRow56) (combine checkedRow57 checkedRow58))))))

theorem upper_bound (D : Int) (μ : Nat → Int) (hm : CyclicLasserrePos 29 3 D μ) :
    17499266953 * sumList (List.range 29) (fun i => μ (1 <<< i)) ≤ 146822797541 * D :=
  Angle16.Anchor.upper cycleCheck signCheck orbitRows D μ hm

end Kernel29
