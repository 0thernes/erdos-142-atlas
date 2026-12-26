import C07LiteralScalarRanges
import C07LiteralGainRemaining
set_option autoImplicit false
set_option warningAsError true
namespace C07LiteralFinalReduction
open Set MeasureTheory TowerCarry TowerActualGeometry TowerConcreteCarry TowerConcreteSelector
open TowerVolumeStep TowerEnergyRate TowerRateTransfer RowMemoryBehrend C07LiteralProfile C07LiteralRateAssembly
open C07LiteralScalarRanges C07LiteralWRangeBind C07LiteralGainRemaining C07LiteralOrdinaryGain
open C07LiteralGainCases C07LiteralUpperCases C07LiteralShiftActual
open scoped ENNReal
noncomputable section

theorem literal_v65_from_remaining
    (hBase : ∀ s, Reachable s → nonOrd s=false → zEff s < z1 →
       oldBase s+cutGain s ≤ kernel s.x 0)
    (hPlus : ∀ s, Reachable s → nonOrd s=false → zEff s < z1 → 0 ≤ s.h →
       ENNReal.ofReal oldV65*F s+removedMass s ≤ oldBase s)
    (hMinus : ∀ s, Reachable s → nonOrd s=false → zEff s < z1 → s.h ≤ 0 →
       ENNReal.ofReal oldV65*F s ≤ oldBase s+addedMass s)
    (hPre : ∀ s, Reachable s → z1 ≤ zEff s → zEff s ≤ 1/2 →
      ENNReal.ofReal oldV65*F s+ENNReal.ofReal gapPre ≤ volumeOp f s)
    (hMark : ∀ s, Reachable s → 1/2 < zEff s →
      ENNReal.ofReal oldV65*F s+ENNReal.ofReal gapMark ≤ volumeOp f s)
    (hRows : ∀ s, Reachable s →
       (muV65-oldV65)*rowUpper s+muV65*height s ≤ rowGain s+(C07ActualRow.rowIncoming s).toReal) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      (N:ℝ)*(2:ℝ)^(-cV65*Real.sqrt (Real.logb 2 (N:ℝ))) ≤
        (rothNumberNat N:ℝ) := by
  apply literal_v65_of_rows literal_row_upper_unconditional
    (fun s _=>rowUpper_nonneg s)
    (fun s _=>rowUpper_le s (by unfold C07LiteralProfile.unit; exact_mod_cast wmax9_cap (C07ActualRow.bin s).val))
    (literal_gain_remaining hBase hPlus hMinus hPre hMark)
    (fun s _=>rowGain_nonneg s)
    hRows

#print axioms literal_v65_from_remaining
end
end C07LiteralFinalReduction
