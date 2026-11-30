# Seat report — Fable/Opus lane (Claude Opus 5.5 via Antigravity)

Prefix `FO` (to avoid colliding with Fable 5.2's `F` ids). Evidence paths are relative to repo root. Labels follow AGENTS.md. Claims, not prose. Full text: `opus-dossier/DOSSIER.md` (round 1) and `opus-dossier/DOSSIER_ROUND2.md` (round 2).

| id | class | finding | evidence | next | label |
|---|---|---|---|---|---|
| FO01 | hole | Upstream `erdos_142`, `variants.isTheta`, `variants.three` are tautological once answer := r | `opus-dossier/lean/Opus142Vacuity.lean` (`erdos_142_with_tautological_answer`) | propose non-vacuous variants upstream | proof-checked |
| FO02 | bug | `erdos_142.variants.lower` states an upper bound o(N/log N); misnamed | `FormalConjectures/ErdosProblems/142.lean` @ b33be91 | rename upstream | verified |
| FO03 | conflict | OpenAI `extremalNumber` vs upstream `maxCard` differ at k ∈ {0,1} (0 vs N); agree for k ≥ 2 | `opus-dossier/sources/openai_*`, upstream AP/Basic.lean | state bridge for k ≥ 2 | derived |
| FO04 | gap | OpenAI Lean bound (log log N)^{1+η} implies `variants.lower` for k ≥ 3; no bridge exists | DOSSIER §5 F5 | build bridge H4 | derived |
| FO05 | derived | Subadditivity r_k(M+N) ≤ r_k(M)+r_k(N) against upstream definitions | `Opus142.maxCard_add_le` | — | proof-checked |
| FO06 | derived | Sparse-defect theorem, ℕ form: b^bad·r(2^J) ≤ a^bad·2^J | `Opus142.sparse_defect` | — | proof-checked |
| FO07 | derived | O1′: any monotone 1-Lipschitz subadditive s = N^{1−o(1)} (all r_k, k≥3; all f_{k,D}) is regularly varying of index 1 off a single log-null set, uniformly on compact λ-sets | DOSSIER_ROUND2 §1 | novelty check; compare SCALE_COMPARISON | paper-only |
| FO08 | gap | Natural-density upgrade of FO07 impossible from elementary properties (ramp countermodel; upper natural density ≥ 0.648) | DOSSIER_ROUND2 §2; `opus-dossier/lab/round2_results.json` | needs AP-specific structure | derived |
| FO09 | derived | ∃ j ∈ [3,64]: r_j/r_{j+1} → 0 along a set of upper natural density ≥ 1/62 (strengthens FRONTIER liminf) | DOSSIER_ROUND2 §4 | identify j | paper-only |
| FO10 | concern | Conditional (OpenAI ε_k): for every k some j ∈ [k, K(k)) has ratio → 0 on positive upper density | DOSSIER_ROUND2 §4 | depends on OpenAI paper | unverified |
| FO11 | issue | Non-vacuous statement library (RatioQuestion, ExponentExists, LogAsymptotic, ParametricAsymptotic, RegularVariation) type-checks against upstream defs | `opus-dossier/lean/Opus142Variants.lean` | owner decision on upstream issue | proof-checked |
| FO12 | blindspot | Salem–Spencer counting ratio has two exact subsequential limits (1 and 2^{1−log₃2}); no C·N^α asymptotic | `opus-dossier/lab/lab_results.json` E6 | — | verified |
| FO13 | concern | Optimized Behrend construction ratio oscillates (22 local maxima, 10³–10¹⁰) | `opus-dossier/lab/lab_results.json` E8 | exact version | computer-assisted |
| FO14 | blindspot | Pre-asymptotic: r₃(2N)/r₃(N) averages 1.60 on N ∈ [53,105]; small-N data look like N^{0.68} | E3 | never fit asymptotics to OEIS data | verified |
| FO15 | issue | Extremizers do not nest (r₃: [1,14] optimum extends to 9, r₃(28)=11) | E-series + Codex half_extension rerun | — | verified |
| FO16 | gap | Log density is a hard ceiling for telescoping arguments (three lanes converged; FO08 proves the ceiling in the elementary class) | DOSSIER_ROUND2 §6 | find AP-specific superadditivity | derived |
| FO17 | concern | All FO Lean is single-kernel, Mathlib, v4.33.1; six-kernel zero-Mathlib replay not done | `opus-dossier/lean/*_output.txt` | port + replay before release | verified |
| FO18 | error | Round-1 lab note 1.2920 → 1.2915 and O3 table off-by-one: both corrected and logged | DOSSIER G36, G47 | — | verified |
| FO19 | concern | Kıral (Zenodo 24643030) Thm 1.2 removes Raghavan's loglog loss; audit of the new steps found no error but black boxes are unaudited; AI-generated, no human check | `opus-dossier/round2/SOURCE_AUDIT.md` §1 | expert review of Raghavan Lemma 4.5 + Kıral Lemma 3.2 | unverified |
| FO20 | bug | Raghavan v3 Thm 4.9 false as printed (fixable); Lemma 4.4 u∗u/u∘u typo; abstract loglog power (−1) weaker than Thm 1.4 (−1/6) | SOURCE_AUDIT §2 | notify author / errata | verified |
| FO21 | derived | Pollard–Codex engine = dyadic telescoping (same as FO06/FO07, windowed); method credit to Pollard–Codex (2026-11-27) and the classical literature; FO06 is a kernel-checked instance | SOURCE_AUDIT §3 | — | derived |
| FO22 | gap | #142-type formula (β<1) ⟹ Pollard–Codex sufficient condition ⟹ all-n Cameron–Erdős counting (conditional on Pollard–Codex) | SOURCE_AUDIT R2-P04 | verify Pollard–Codex | unverified |
| FO23 | hole | BLS "infinitely many n" = smoothness Lemma 3.2 along a sequence (irregularity of r_k across scales); MOR Thm 1.4 removes it for 2^{O(r_k)} | SOURCE_AUDIT §4 | — | verified |
| FO24 | gap | No kernel-checked quasipolynomial r₃ bound anywhere: LeanAPAP `int` is sorry (and README 1/9 vs code 1/12); Mathlib only qualitative Roth + Behrend | SOURCE_AUDIT §5 | run `#print axioms ff` | verified |
| FO25 | derived | Conditional bridge: OpenAI `QuantitativeDensityTheorem` ⇒ formal-conjectures `erdos_142.variants.lower` for all k > 1 (with an adversarial k = 1 failure proof) | `opus-dossier/lean/Opus142Bridge.lean` | trusted build of openai/math | proof-checked |
| FO26 | derived | P1: r_k((2M−1)N) ≥ r_k(M)r_k(N) ⇒ both Matuszewska indices = 1 uniformly in N (all k ≥ 3) | DOSSIER_ROUND3 §1; `lab/round3_results.json` | — | paper-only |
| FO27 | gap | Block-and-gap superadditivity caps at exponent log₃2; H1 needs a fixed-ratio AP-specific superadditivity | DOSSIER_ROUND3 §2 | find one, or prove impossibility | derived |
| FO28 | speculation | Dimension-budget map: 1/β ∈ [2,6] for k = 3; "Behrend sharp" ⟺ ~1 dimension per increment | DOSSIER_ROUND3 §3 | iterate Kıral split | speculation |
| FO29 | error | Round-1 F1 overstated: upstream policy already declares tautological values non-solutions; prior reports #5628/#8176 | DOSSIER_ROUND3 §4 | — | verified |
| FO30 | issue | Raghavan v3 erratum sent (Thm 4.9, Lemma 4.4, O(L(σ)), abstract); Gmail ID 1a22b7208d0c8b66 | DOSSIER_ROUND3 §0 | await reply | verified |

Subsumed by canonical rows (do not duplicate): FRONTIER k ≥ 65 separation (round-1 O3); D06 sandwich (round-1 O4); S02/S22 vacuity.
