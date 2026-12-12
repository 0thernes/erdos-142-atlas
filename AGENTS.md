# AGENTS.md — Erdős #142 Atlas

**Canonical agent entry point.** Read this first, then `README.md`, then `ATLAS.md`.

## Identity

- **Agent:** OpenCode Go — GLM 5.3 Abliterated Max
- **Owner:** Alex Donahue (0thernes)
- **Date:** 2026-11-29
- **Mode:** Build (working repo), not Plan
- **Problem:** Erdős #142 — prove an asymptotic formula for `r_k(N)`, the largest `k`-AP-free subset of `[N]`. Prize $10,000. Open.
- **Co-workers (declared):** Astra 6.2 (GPT), Fable 5.2 / Opus 5.5 (Claude), Neon 4 (Gemini), OpenCode Go with Abliterated Uncensored Heretic Chinese models, MiniMax 3.1 Pro, and GrokBot Grok 4.7 / Composer 3.0 (owner-declared).

## Mission

Maintain the most complete, falsifiable, deduplicated map of the possibility space of Erdős #142: the landscape, the bounds, the methods, the adjacent domains, the formalization, the AI-proof ecosystem, and the gaps. Do not claim a solution. Do not lose a finding.

## Hard rules (override conventions)

1. **Never fabricate.** Every number, quote, bound, and test result comes from a real source or a real run. If unverified, label it.
2. **Label every claim.** Use exactly: `verified`, `proof-checked`, `paper-only`, `computer-assisted`, `conjecture`, `speculation`, `reported`, `derived`, `unverified`, `retracted` (a withdrawn source kept only as a record).
3. **Classify every finding.** Exactly one of: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.
4. **Keep all gaps.** Dedupe removes redundancy, never disagreement. Refuted claims stay with `status: refuted`; empty cells stay as blindspots.
5. **Direct to main.** No PRs, no feature branches, no required checks, no hooks that block a commit or push. CI informs; it never gates.
6. **Evidence over prose.** A claim without a source ID, test ID, or Lean/theorem reference is a hypothesis, not a finding.
7. **Do not overwrite prior work.** `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `erdos142-codex-computation/`, `opus-dossier/`, `REPORT FROM ABLITERATED GLM 5.3.txt` are evidence. Cite them; do not silently rewrite them.
8. **Precedence.** Owner's explicit instruction > these rules > the build-standard > ecosystem conventions.

## Frontier snapshot of 3 December 2026

For later work consult [the live synthesis](ATLAS.md), the [signed affine proof](lab/behrend_signed_radius/README.md), the [two-state review](lab/behrend_issue6_exact/README.md) and the [release history](CHANGELOG.md). Keep the three-term exponent, construction coefficients and the fixed-length asymptotic formula distinct.

- **Defect:** `G_k(N) = log(N/r_k(N))`. For k=3, `1/6 ≤ liminf log G_3/loglog N ≤ limsup ≤ 1/2`.
- **Upper bound (r):** Raghavan 2026, `r_3(N) ≤ N exp(−c (log N/log log N)^{1/6})`. Kıral 2026 claims removal of the log log loss (AI-generated, unverified).
- **Lower bound (r), updated December 1:** Elsholtz and Roth report a natural-log coefficient below 2.17035, with the square-root exponent unchanged. Theorem 1.2 is paper-only. [November 30 preprint](https://arxiv.org/html/2611.40206v1)
- **Lean-replayed lower bound:** 555tery’s locally replayed construction gives `r_3(N) ≥ N exp(−C√log N)` eventually for every `C > 2√ln(250/73) ≈ 2.219010`. EHPS previously gave `2√ln(24/7) ≈ 2.220039`. [Source, toolchain and axioms](seats/astra-constant-replay.md)
- **The 1/9 of Bloom–Sisask 2023 is superseded for k=3.** The prior dossier's 1/9 is a dated snapshot; correct it in any new text.
- **k=4:** `r_4(N) ≤ N/(log N)^c` (Green–Tao 2017).
- **k≥5:** `r_k(N) ≤ N/exp((log log N)^{c_k})` (LSS 2024); OpenAI 2026 paper-only `N exp(−c_k(log N)^{ε_k})`; Lean weaker `exp(−c(log log N)^{1+η})`.
- **OpenAI #3 is not #142.** The paper claims the reciprocal-sum consequence for all k≥3; the Lean proves a weaker bound; the informal status remains open because no human has digested it.
- **Exact values:** `r_3(211)=43`, `r_3(212) ∈ {43,44}`, `r_4(142)=58`, `r_5(115)=67`, `r_6(147)=95`.
- **Bounded differences:** `β_3(D)` for D=1..16 is `2/3, 2/3, 1/2, 4/9, 4/9, 4/9, 4/9, 4/9, 2/5, 4/11, 1/3, 56/177, 6/19, 6/19, 6/19, 6/19`; `β_4(7)=β_4(8)=6/11`; `β_5(6)=11/17`. Certified by an independent route (MCode seat, MC04/MCB04).
- **2026-12-07 CP20 & Paper 20 (`CP20B1`–`B5`, `CP20F1`–`F5`):** Unconditional non-symmetric Degree-6 cap-set phase transition $L_3(H_3(\mathbb{F}_3^n)) \le (13\cdot 3^n+27)/40 < 3^{n-1} \le L_2^{\mathrm{loc}+}(H_3(\mathbb{F}_3^n))$ ($\forall n \ge 4$, $n=4$ margin `14,425,398`, exact $L_3(\mathbb{F}_3^2)=4$), exact Q14 $M_{\mathrm{BF}}(5)=32$ (dual C++20/Safe Rust strict audit), exact $\beta_7(8)=31/42$ (`48/48`) & $\beta_9(9)=50/63$, zero-DP composite cutoff laws (`VerifyCapSetPhaseAxioms` 47/47, `palomar_capset_degree6/`).
- **2026-12-07 AG27 & Paper 19 (`AG27B1`–`B5`):** Walsh–Hoffman $\Omega(4^n/n)$ collapse in $\mathbb{Z}_4^n$ ($\alpha_4(\mathbb{Z}_4^5) \in [428,488]$), zero-loss all-$r$ critical-diagonal & super-critical $L_k^{\mathrm{loc}+}(H_k)=\Omega_k(N^{1-1/k})$, complete 2D localizing phase diagram (`VerifyAG27Axioms` 38/38).
- **2026-12-07 Papers 16–18 (`CD26`/`CS26`/`AG26`):** All-$k$ towers, $p^n/10$ odd-abelian Lasserre ($n\ge 14$ EG gap), pure unconstrained $L_3(\mathbb{Z}/p\mathbb{Z})$ transition at $p=23$, 14-rung $\mathrm{SA}_2(H_{16})=3165/3406$ & $\mathrm{SA}_5(H_3)<7/20$, $k=10$ cutoffs, 0-axiom odd Baer, $6/\sqrt{17}$ saturation, Q8 $N_0=50$.
- **v0.24.0 (Edition 12.0, 2026-12-07) — Live-CI Sharded Behrend Towers (`TiltedReducibleTower` 11 shards & `MultiSpeciesReducibleTower` 23 shards, `< 2 GiB`/shard + `0.559472` vs `0.559475` ceiling), `DS21` Paper 21 (`Lasserre3CapSetLinearBarrier` $3^n/6$, Degree-6 relaxation values `muCap3` ≥3^n/6 (`FeasibleL3PlusF3`) and `L_3^{SF}` upper 47/200+ (`ShearFourierFeasible`, n≥4), predicates linked only at n=4, $\mathbb{F}_3^3$ exact floor separation, universal prime-resonance `SA_2` + $H_{17}=3856/4129$), 7 Rescued Zero-Sorry Lean Modules (`Lasserre3CapSetPG3*`, `CapSetSATowerExact`, `Lasserre2AbelianMonoidal`, `VerifyV024RescuedAxioms` 22/22), & External Submission Package (`.zenodo.json`, `docs/SUBMISSION_PACKAGE_V024.md`, 16/16 Palomar, `SOURCES.md` S70–S71).** `274` `defaultTargets`, `426` `lean_lib`, `634` proved-tier files (`13,988` thms, `0` sorries), `1,383` audited axioms across `28` `Verify*Axioms` files, `23` registered single-topic papers (`10/10` `test_journal_papers.py`).
- **v0.23.0 (Edition 11.0, 2026-12-07) — All-`n` Degree-6 SoS Cap-Set Barrier (`Ω(N^{3/4}) > N^{2/3}`), Exact `SA_2(H_11) = 910/1021` & `SA_2(H_14) = 2041/2224`, Universal All-`k`/Prime-Cyclic `SA_2` & Upgraded Papers 1, 3, 6, 9 (`CD23B1`–`B4`, `CD23F1`–`F4`).** `Lasserre3CapSetPoly/Aff/Barrier.lean` + zero-import `lean/palomar_capset_l3/` (6/6 kernels `4,550`/`4,887` decls, `nanoda_bin` `29.18s`): 7-square centered Möbius + Affine-Dim-5 Universality (`442` orbits in `𝔽_3^5`) prove `L_3^+(H_3(𝔽_3^n)) ≥ (1/698)N^{3/4}` (`∀ n`), `≥ (1/13)N^{3/4}` & `> N^{2/3}` (`∀ n ≥ 28`, base `3^{3/4} ≈ 2.2795 > 2.2292` Lu, `< 2.756` EG). `SA2UniversalAndK11Exact.lean`: exact `lim SA_2(H_11)/N = 910/1021` (`M=33`, `74` tpls, closing `k=3..12`) & `SA_2(H_14) = 2041/2224` (`M=26`, `60` tpls, 5/6 kernels), plus universal all-`k ≥ 3` non-symmetric `SA_2(K_{k+2}^{(k)})/(k+2) = R(k,2)` & infinite prime-cyclic `H_k(ℤ/(k+2)ℤ)` (6/6 kernels Sec. 3). Audited in `VerifyV023Axioms.lean` (`25/25`), 7 languages (`lab/v023_capset_sa_chain/`, quarantined Moonlab/QRNG null RCT), `16` journal papers (`test_journal_papers.py` `10/10`), **`508` Lean files (`496` proved-tier, `10,586` thms, `0` sorries, `200` defaultTargets, `325` `lean_lib`, `1,041` audited axioms across `19` `Verify*Axioms` files), `743` findings, `257` bounds, `44` cert rows, Build Standard `73/73`**.
- **2026-12-07 3-Species Slope-Tilted Tower (`C' < 2.15549`, conditional on the transfer, unrefereed), Sub-Krawtchouk Localizing Lasserre, df-pn `M_BF(5) ≤ 34`, Prime-Square `k = 9` & `β_8(10) = 43/56` (`MS23B1`–`B5`, `MS23F1`–`F5`, Paper 15).** `MultiSpeciesReducibleTower.lean` (`2,106` Bernstein subcells, 6/6 kernels): `0.559472 ≤ r_∞ ≤ 0.559714`, `c=0.559472`, `C<2.58900`, `C'<2.15549`. `SubKrawtchouk{Universal,CapAndH3,H4}Loc.lean` (6/6): `L_t^{loc+}(E) ≥ Ω(N)` (`∀ t ≥ 2, k ≥ t+2`), `L_2^{loc+}(Cap) ≥ 3^{n-1}`, `L_2^{loc+}(H_3) ≥ N/10`, `L_3^{loc+}(H_4) ≥ N/17`. `FrontierV023Cert.lean` + `lab/v023_multispecies_chain/` (8 langs): `(1+ε)` df-pn confirms `31 ≤ M_BF(5) ≤ 34` (`17/17`), `β_9(1..2)=8/9`, `β_9(3..6)=6/7`, `β_9(7..8)=22/27`, `β_8(10)=43/56`, `β_9(9) ∈ [29/37, 39/49]`. `VerifyV023UnifiedAxioms.lean` (`53/53`), `lean/palomar_multispecies_chain/` (6/6), Paper 15.
- **2026-12-07 Universal Critical-Diagonal Lasserre (`∀ r ≥ 3`), Full-Plane Rook Duality, Mod-7 `SA_2(H_7) = 186/229`, `SA_5(H_3) < 7/20`, `SA_2(H_16) = 3165/3406`, `M_BF(5) ≤ 34` (`CD27B1`–`B5`, `CD27F1`–`F5`, Paper 13).** `UniversalCriticalLasserre.lean` (6/6): `L_r^+(H_{r+1}(N)) ≥ c_r N` (`∀ r ≥ 3`, `T_2 = 1`) + `𝔽_3^4` `ov=1` `λ_min = -39.8593`. `UniversalRookDuality.lean` (6/6, 8/9 choice-free): full 2D-plane Rook Duality. `SA2PrimeResonanceClosure.lean`: mod-7 `j=0` obstruction (`M=20 → 21`), `SA_2(H_7)=186/229`, `SA_5(H_3) ≤ 9/25` (Lean 5/6) & `< 7/20` + `SA_2(H_16)=3165/3406` (Safe Rust `i128`); `31 ≤ M_BF(5) ≤ 34` (`17/17`, `4.55B` C++20 nodes). `VerifyV023CriticalDualityAxioms.lean` (`27/27`), `lean/palomar_v023_critical_duality/` (6/6), Paper 13.
- **2026-12-07 Exact Hierarchy Boundaries — All-`r` Rook-Duality, Sub-Critical Localizing Lasserre & Zero-Float Q8 `N_0 = 50` (`HB14B1`–`B5`, `HB14F1`–`F5`, Paper 14).** `UniversalRookDualityAllR.lean` (6/6): all-`r` Rook-Duality (`[propext, Quot.sound]`) + non-symmetric cyclic `SA_1(H_k(ℤ_p))/p`. `Lasserre2Localizing{CapSet,H3}.lean` + `Lasserre3LocalizingH4.lean` (6/6): shatter `k ≥ 2t` at `L_2^{loc+}(Cap) ≥ 3^{n-1}`, `L_2^{loc+}(H_3) ≥ N/10`, `L_3^{loc+}(H_4) ≥ N/17`. `Q8ExactThresholdCert.lean` (6/6 + 11 `.bin.xz` certs): closes Q8 `N_0(L_2) = N_0(L_2^+) = 50` (`N=49 < 17 < N=50`). `VerifyHierarchyBoundariesAxioms.lean` (`40/40`, 30/30 6-kernel), Paper 14.
- **v0.22.0 (Edition 10.0) Frontier Chains (Papers 7–12; `CD22`, `TL26`, `D6`, `AG25`, `FV22`, `UB25` — full logs in `CHANGELOG.md`).** Complete closed half-plane Lasserre blindness `L_r^+(H_k(N)) = Ω(N)` (`∀ r ≥ 1, k ≥ max(3, r+1)`, `CriticalLasserreLinearBarrier.lean`, `Lasserre3H4Final.lean` `N/17`, `LasserreLocalizingExact.lean` Steiner `N/2`, `Lasserre2CapSetBarrier.lean` `3^{n-1}`); zero-LRAT 16-orbit classification of all `102,942` central-`N_8` order-64 exponent-4 groups (`Order64Exponent4Classification.lean`), zero-gap all-`n` `(ℤ/4ℤ)^n` phase transition (`α_4(ℤ_4^4) = 128`, `α_4(ℤ_4^5) ≤ 492`, `Z4PowZeroGapPhaseTransition.lean`), exact Arf–Witt `α_4(E_d^±)` (`ExtraspecialExactArfWitt.lean`), Sabatini Baer transfer (`SabatiniBaerTransfer.lean`); slope-tilted tower `C' < 2.15598` (`TiltedReducibleTower.lean`) & ZeHua Lu `Λ > 2.229206` cert (`ZeHuaLuCapSetCert.lean`); first-reported `k=7` (`β_7(1..6)=6/7, β_7(7)=37/49, β_7(9..48)=36/49`, `CutoffK7ExactLadder.lean`) & `k=8` (`β_8(1)=7/8, β_8(2..6)=6/7, β_8(7)=11/14, β_8(8..9)=43/56`) ladders; exact `SA_2(H_6..H_12)` (`105/136`, `301/358`, `1221/1354`) & cyclic `H_4(ℤ_p)` transition at `p=13`; 8-shard unconditional 4-AP Avoider–Enforcer (`AvoiderEnforcerK4Unconditional.lean`); Q9 through `N=122`.
- **v0.20.0–v0.21.0 Core Closures (Editions 8.0–9.0, full logs in `CHANGELOG.md`).** Cutoffs: `β_3(1..84)` exact (`β_3(52..64)=14/65`, `65..68=14/69`, `69..84=1/5`, `85..90 ∈ [17/91, 5/26]`), `β_4(1..34)` (`27..34=2/5`, `35..54 ∈ [21/55, 5/13]`), `β_5(25..26) ∈ [5/9, 11/19]`, `β_6(1..10)` + `11 ∈ [13/20, 15/23]`. Exact Q6 `lim UFull/N = 6/13` (`SA2ExactLimit.lean`, `SA2ExactSixThirteenths.lean`), all-`k` `SA_1`, Rook-Placement SA (`21/34`, `52/73`, 5-tier strict tower). Q7 `L_2^+(H_3) ≥ N/10` (`Lasserre2Sharp10.lean`), `L_3^+(ℤ_13) < L_2^+(ℤ_13)`, `lab/neon_spectral_sos/` (`L_2 ≥ N^{2/3}/2`, `p=41` gap). Saturation: all-`m` Csajbók–Nagy `|A|^2 < 4m` & `Θ(√N)` interval (`CsajbokNagySaturation.lean`), `s_5(43^t) ≤ 20^t`, `s_p(p^t) ≤ (p-1)^t`, exact `s_4(1..46), s_5(1..42), s_6(1..35)`. Groups: all 11/11 order-64 abelian (`Order64AbelianComplete.lean` + 345 LRAT), 5-group commutator staircase (`36..32`), `α_4(H_5)=42`, order-16/32 non-abelian atlases (`Q_32=8`). Games: `k`-AP Erdős–Selfridge, `k=3 (5/10)`, `k=4 (13/17)`, `M_MF(5)=28`. Exact `r_3(0..49), r_4(0..30), r_5(0..28), r_6(0..29)` (`140` CI values).
- **Earlier cutoff milestones (November 30 – December 1).** `β₃(39..51) = 3/13` (`13 f_39(n) <= 3n + 85`; [proof and replay](lab/astra_prefix_crosscheck/cutoff39.md)); `β₄(23..26) = 11/27` (`27 f_{4,D}(n) <= 11n + 166`; [proof and replay](lab/cutoff23-26/README.md)); `β₄(22) = 16/39` (`39 f_{4,22}(n) <= 16n + 236`; [certificate, proof and replay](lab/cutoff22-future/README.md)).
- **Cutoff plateau:** Neon 4 computed `β_3(D)=8/27` for `19≤D≤26`. A separate C++ implementation checks all D=19 upper inequalities and the same periodic word through D=26. See `lab/neon_plateau_replay/`.
- **Roth escape (MC03).** At $D=12$ the maximizing period-177 word has density $56/177$ and contains a triple of step 13. Among all periods $p\ge13$, the largest density of a cyclic support avoiding every nonzero residue step is $6/19$, attained at period 19. The difference is $2/3363$. For each other cutoff $1\le D\le16$, at least one certified maximizing word has triple-free cyclic support. [Proof and cyclic convention](papers/suite/FRONTIER-ADDENDUM.md)
- **Bounded-period searches are lower-bound devices:** a period-bounded witness search can never raise a certified optimum, so it cannot decide the question it is used to decide (MCode seat, MC05).
- **The three flows:** N (density increment), D (bounded differences), k (digital staircase). The scale comparison holds for fixed k off a log-density-zero set. The ordinary k and N density limits give 0 and 1 in opposite orders. See seats/astra-diagonal-limits.md.

## Repo map

```
README.md                  front door; corrected frontier; quickstart
AGENTS.md                  this file
ATLAS.md                   master synthesis (the long read)
FINDINGS.tsv               live findings register, ten classes
BOUND_ZOO.csv              live bound register with sources and proof status
ZONES.csv                  80 lenses (20 zones x 4)
PORTALS.csv                88 adjacent-domain entries
HYPOTHESES.md              T1-T5, O-C1, D1/D2, entropy/saturation/no-limit
PROGRAMS.md                15 programs, first experiments, VOI
FORMALIZATION.md           Lean audit, vacuity, bugs, #3 status
MYTHS.md                   20 misreadings
SOURCES.md                 source spine with dates/tiers
DEDUPE.md                  corecursive dedupe spec + 54/202 case
SELF_MODEL.md              three fixed points, self-audit
lab/analysis.py            exact values, defect, D-flow, dedupe
lab/out/                   results.json, beta3.csv, summary.md
lab/tests/test_lab.py      output-based regression tests
seats/                     Astra, Fable, Neon, GLM, MCode charters
docs/                      architecture, methods, glossary
scripts/gen_tables.py      regenerates the four tables
ERDOS_142.md ...           prior work (evidence, not canonical)
erdos142-codex-computation/ verified finite-range certificates
mcode-lab/              MCode independent track: own solver, three-route cross-validation, Roth-function probe, focused white paper
opus-dossier/              Opus lab, Lean vacuity proof, source captures
```

## Claim schema (for seats and new findings)

```json
{
  "id": "B26",
  "class": "error",
  "zone": "Everything",
  "finding": "prior 1/9 frontier is superseded by Raghavan 1/6",
  "evidence": "FRONTIER.md; arXiv 2603.27045v3",
  "next": "correct all new text; keep the dated snapshot",
  "status": "fixed",
  "label": "verified"
}
```

- `class` is one of the ten; `status` is open/fixed/accepted/refuted/unknown; `label` is one of the nine.
- For a claim about a bound, add `object`, `shape`, `author_year`, `source`.
- For a computational claim, add the script, command, input hash, output hash.
- For a formal claim, add the Lean file, theorem name, axioms, and `#print axioms` output.
- Novelty rule: a row that says first/new/novel/record/extends must cite prior art (OEIS A-number, arXiv id, RZ 2009, or `priority: unverified`). `python scripts/novelty_gate.py` enforces this in CI (`docs/NOVELTY_GATE.md`). Fix another seat's row with a `Prior-art correction ... Corrects: ID.` row under your own prefix; do not rewrite it.

## Seats and merge

- **Astra 6.2:** formalization/logic; Lean audit; formula class; claim graph spec. Hostile review of Fable.
- **Fable 5.2 / Opus 5.5:** proof/analysis/literature; bound zoo; method zoo; comparative matrix. Hostile review of Neon.
- **Neon 4:** computation/data/verification; lab; exact values; hard pocket; certificates. Hostile review of Astra.
- **GLM 5.3 Abliterated Max:** synthesis/orchestration/adversarial; atlas; findings; dedupe; merge. Hostile review of all.
- Each seat writes only its own file under `seats/` (or a branch of the claim graph). The merge is a claim graph, not a text merge. Conflicts are kept in a `CONFLICTS` table. Credit is Shapley-style; provenance is mandatory.

## Commands

Local Python is at `%USERPROFILE%\AppData\Local\Programs\Python\Python312\python.exe` and is not on `PATH` in this workspace.

```powershell
$py = (py -3.12 -c "import sys; print(sys.executable)")
& $py scripts\gen_tables.py
& $py lab\analysis.py
& $py -m unittest discover -s lab\tests -v
cd erdos142-codex-computation
& $py -B finite_range.py verify
& $py -B constraint_cores.py verify
cd ..\lean
& "$env:USERPROFILE\.elan\bin\lake.exe" build
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean VerifyFiniteAxioms.lean
```

CI runs `python scripts/gen_tables.py`, `python lab/analysis.py`, and the tests. CI is informational; a red run is a finding, not a barrier.

## Known traps

- **1/9 is stale.** Use 1/6 for the k=3 upper-bound exponent; cite Raghavan and the date.
- **"Shape pinned down" is too strong.** The window allows no exponent limit; say "window", not "shape".
- **`erdos_142.answer` is `sorry`.** The literal theorem is `IsEquivalent.refl` with `answer := r`; the mathematical content is the informal formula-class convention.
- **The main Lean theorem lacks `3 ≤ k`.** k=0,1,2 are degenerate; patch before formalizing.
- **Ratio and equivalence.** The quotient criterion uses eventual nonvanishing. An equivalent candidate inherits the eventual positivity of `r_k`. See [the formal audit](seats/astra-formula-audit.md).
- **The OpenAI paper's headline is paper-only.** The Lean proves a weaker `(log log N)^{1+η}` bound; do not cite the paper's `(log N)^{ε}` as kernel-checked.
- **The teorth `formal_status` vs `formalized` fields are different.** `formal_status` is proof status; `formalized` is statement status.
- **OEIS data is CC BY-SA 4.0.** Attribute the OEIS and keep the share-alike terms; do not relicense it (OEIS End-User License Agreement; E28/OI31). The repository itself is Apache-2.0 (`LICENSE`, `NOTICE`, v0.4.0).
- **The small-N exact values are not the asymptotic.** At N=211 the exact density is 0.204; the Behrend formula gives ~0.006; the random heuristic ~0.003. Do not fit the asymptotic to N≤211.
- **The D-flow fit at D≤13 cannot discriminate.** All exponents 1, 1/2, 1/3, 1/6 give R² ≈ 0.86; the D-flow is a signpost, not a proof.
- **The 54/202 lattice is a dedupe test.** Same density, different constraint families; merge on witness + validity range, not on the number.

## First tasks on a fresh session

1. Read `README.md`, `ATLAS.md` §§0–2, `FINDINGS.tsv` rows B26–B30 and D01–D10.
2. Run the lab and tests; confirm the outputs match `lab/out/summary.md`.
3. Check `git status`; do not overwrite prior work; commit small, direct to main.
4. Pick one program from `PROGRAMS.md`; write the first experiment in `lab/`; add a finding if it fails.
5. Update `FINDINGS.tsv` and `CHANGELOG.md`; never delete a row.
