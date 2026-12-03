/-
  Challenge.lean — Literal public statement contract (Palomar format) for
  NeonSpectralSos headline theorems (zero sorry in Solution.lean; this file
  is a specification mirror only and is NOT imported by NeonSpectralSos).
-/

import NeonSpectralSos.Lasserre2CyclicCore
import NeonSpectralSos.Lasserre2BernoulliBarrier
import NeonSpectralSos.PositionalGames
import NeonSpectralSos.Order64AndN104

namespace NeonSpectralSos.Challenge

abbrev Cap3ExactP19Spec : Prop :=
  (∃ S : Fin 19 → Bool, Cyclic3APFree 19 S ∧ cyclicCard 19 S = 6) ∧
  (∀ S : Fin 19 → Bool, Cyclic3APFree 19 S → cyclicCard 19 S ≤ 6)

abbrev Cap3ExactP37Spec : Prop :=
  (∃ S : Fin 37 → Bool, Cyclic3APFree 37 S ∧ cyclicCard 37 S = 10) ∧
  (∀ S : Fin 37 → Bool, Cyclic3APFree 37 S → cyclicCard 37 S ≤ 10)

abbrev Lasserre2CubicBarrierSpec : Prop :=
  ∀ {N : Nat}, 1000 ≤ N →
    ∃ D : Nat, ∃ μ : List Nat → Int,
      FeasibleL2Interval N D μ ∧
      (N : Int) * (N : Int) * ((D : Int) * (D : Int) * (D : Int)) ≤
        8 * (sumObjInterval N μ * sumObjInterval N μ * sumObjInterval N μ)

abbrev MB4MakerFirstThresholdSpec : Prop :=
  ∀ N : Nat, MakerWins N 4 0 0 false ↔ 13 ≤ N

abbrev AE3ParadoxAvoiderFirstSpec : Prop :=
  EnforcerWins 5 3 0 0 false ∧ AvoiderWins 6 3 0 0 false ∧ EnforcerWins 7 3 0 0 false

abbrev AE3ParadoxEnforcerFirstSpec : Prop :=
  AvoiderWins 5 3 0 0 true ∧ EnforcerWins 6 3 0 0 true ∧
  AvoiderWins 7 3 0 0 true ∧ EnforcerWins 8 3 0 0 true

abbrev H4NonAbelianExp8WitnessSpec : Prop :=
  Order64AndN104.h4Mul 16 4 ≠ Order64AndN104.h4Mul 4 16 ∧
  (Order64AndN104.h4Pow 20 4 ≠ 0 ∧ Order64AndN104.h4Pow 20 8 = 0) ∧
  Order64AndN104.witnessH4_32.length = 32

abbrev A104CrystalAndFailSpec : Prop :=
  Order64AndN104.A104.length = 28 ∧
  Order64AndN104.A104.map (fun x => 103 - x) = Order64AndN104.A104.reverse ∧
  268 * 268 < 76618 * 1

end NeonSpectralSos.Challenge
