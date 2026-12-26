# Literal C07 all-six mathematical theorem assembly

26 December 2026 UTC. Private, no canonical repository update, no release or
registry action. Assembly.tex/PDF is the proof companion with exact hypotheses,
continued analytic proof, actual transfer and scope boundaries.

**Mathematical result:** all six explicit assumptions of the exact, locally
compiled C07LiteralFinalReduction.literal_v65_from_remaining have a source-bound
mathematical proof/certificate and an independent review/replay. The assembled
mathematical inequality is, for some natural N0 and every natural N≥N0,

    N * 2^(-C * sqrt(log_2 N)) ≤ rothNumberNat N,
    C = 25053318842698252/10^16.

This is an upper bound on the asymptotic 4c loss coefficient, not an upper bound
on AP-free cardinality and not an exact value. No global #142 closure.
**Formal result:** the conditional six-premise theorem locally compiled; the six
formal proof terms are not all supplied and joined. No fresh complete kernel,
no external acceptance, no claim of public record or priority. Earlier fresh
recursive tower check was guarded/stopped, not passed. The exact source interfaces
are supplied by mathematical arguments, not by bypassed Lean proof obligations.

## Crosswalk (relative sibling packet names)

All domains are EVERY source Reachable state satisfying displayed restrictions;
the finite rows are exact canonical bin/class rows, not sampling of continuous
operators.

| Source parameter | Exact quantifiers/restrictions | Mathematical source packet | Independent review |
|---|---|---|---|
| hBase | nonOrd=false, zEff ＜ z1 | Dot-C07-LiteralHBaseDirect-2026-12-26 | Dot-C07-LiteralOrdinaryGain-IndependentReview-2026-12-26 |
| hPlus | nonOrd=false, zEff ＜ z1, 0≤h | Dot-C07-LiteralSignedGainDirect-2026-12-26 | same ordinary review |
| hMinus | nonOrd=false, zEff ＜ z1, h≤0 | same signed packet | same ordinary review |
| hPre | z1≤zEff≤1/2 | Dot-C07-LiteralHighGainDirect-2026-12-26 | Dot-C07-LiteralHighGain-IndependentReview-2026-12-26 |
| hMark | 1/2 ＜ zEff, including saturated t=min(T,zEff-1/2) | same high packet | same high review |
| hRows | every Reachable state | Dot-C07-DirectedSemanticDirect-2026-12-26 | Dot-C07-DirectedSemanticIndependent-2026-12-26 |

Exact premises are reproduced in Assembly.tex and verified textually by verify.py
against the actual Lean source.  The high-gain proof explicitly reuses preceding
source integral identities and primitive enclosures, not just numerical table
samples; this assembly does not regenerate all those symbolic engines. Prior
independent ordinary and high and directed reviews reran the actual verifiers.

The local checked conclusion is assembled through:
* C07LiteralOrdinaryGain.ordinary_gain_from_signed_corrections
* C07LiteralGainCases.literal_gain_from_cases and C07LiteralRPComplete.literal_row_RP_lower
* C07LiteralGainRemaining.literal_gain_remaining
* C07LiteralScalarRanges.literal_row_upper_unconditional (no extra upper premise)
* C07LiteralRateAssembly.literal_row_rate and literal_v65_of_rows
* TowerVolumeStep.v65_roth_reachable_bounded and volume_ge_reachable
* TowerEnergyRate.v65_roth_of_actual_tower_volume (compact trim loses up to half;
  normalized tower prefactor W(root)/3 becomes lattice-block prefactor W(root)/6)
* TowerRateTransfer.v65_roth_conditional and v65_real_conversion.

The exact rate is mu=580518528116805469013/10^21, with r*=mu-10^-21.
No truncation to a shorter decimal. The strict logarithm/exponent conversion
is independently recomputed in verify.py using Fraction, as in the actual
Lean source, including the upper remainder and exact positive rational margin
for the square-root comparison.

Reproduce manifest and exact join with:
    py -3.12 -B verify.py --compare result.json
All 19 packet manifests and 345 manifest member entries matched exactly; source
signatures: six assumptions plus final all-N conclusion. Math verification
scoped to this join; it is not a rerun of the prior dependency proof terms
or full original symbolic certificate engines. The receipt stores exact packet
hashes, local conditional theorem source SHA, and rational numbers. The 5-page
PDF built with no TeX box errors; the tool emitted a benign fontconfig warning.
The original construction credit and source pins are in the earlier receipts.
