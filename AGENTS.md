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

Maintain the most complete, falsifiable, deduplicated map of the possibility space of Erdős #142: the landscape, the bounds, the methods, the adjacent domains, the formalisation, the AI-proof ecosystem, and the gaps. Do not claim a solution. Do not lose a finding.

## Hard rules (override conventions)

1. **Never fabricate.** Every number, quote, bound, and test result comes from a real source or a real run. If unverified, label it.
2. **Label every claim.** Use exactly: `verified`, `proof-checked`, `paper-only`, `computer-assisted`, `conjecture`, `speculation`, `reported`, `derived`, `unverified`.
3. **Classify every finding.** Exactly one of: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.
4. **Keep all gaps.** Dedupe removes redundancy, never disagreement. Refuted claims stay with `status: refuted`; empty cells stay as blindspots.
5. **Direct to main.** No PRs, no feature branches, no required checks, no hooks that block a commit or push. CI informs; it never gates.
6. **Evidence over prose.** A claim without a source ID, test ID, or Lean/theorem reference is a hypothesis, not a finding.
7. **Do not overwrite prior work.** `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `erdos142-codex-computation/`, `opus-dossier/`, `REPORT FROM ABLITERATED GLM 5.3.txt` are evidence. Cite them; do not silently rewrite them.
8. **Precedence.** Owner's explicit instruction > these rules > the build-standard > ecosystem conventions.

## Current frontier (2026-12-02, v0.17.2) — do not use the stale 1/9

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
- **Exact cutoff & frontier closures (December 2, v0.17.2).** Three-term exact ladder reaches **84** (`+67` beyond Raff–Zeilberger 2009): `β₃(52..64) = 14/65` (`65 f_{3,D}(n) ≤ 14n + 466`, `Cutoff52Plateau.lean`), **`β₃(65..68) = 14/69`** (`69 f_{3,D}(n) ≤ 14n + 530`, `Cutoff65Plateau.lean`), and **`β₃(69..84) = 1/5`** (`5 f_{3,D}(n) ≤ n + 39`, `Cutoff69Plateau.lean`), tri-verified by C++20/OpenMP/BMI2 ASM, Safe Rust, and Zig `ReleaseSafe` (next open cutoff **85**). Four-term exact ladder reaches **34**: `β₄(27..34) = 2/5` (`5 f_{4,D}(n) ≤ 2n + 32`, `Cutoff27Plateau.lean`; [proof and replay](lab/cutoff27-34/README.md); next open cutoff 35, lower witness `21/55` through 54). Five-term cutoffs 25–26 tightened to **`5/9 ≤ β₅(25..26) ≤ 3/5`** (`5 f_{5,D}(n) ≤ 3n + 38`, zero checkpoints, `Cutoff5_25.lean`; [proof and replay](lab/cutoff5-25/README.md)). Six-term exact ladder reaches **10** plus sharp **11** bracket (`β₆(5)=11/15`, `β₆(6)=5/7`, `β₆(7)=28/41`, `β₆(8)=277/412` with minimal period `≥ 412` via `CutoffFrontierExt.lean`, `β₆(9)=75/112`, `β₆(10)=17/26`, `13/20 ≤ β₆(11) ≤ 15/23`, width `1/460`; `118` additional exact `(k, D)` entries beyond RZ 2009), with **constructive all-period cyclic ceiling `sup_{P ≥ 8} cap_6(ℤ_P)/P ≤ 2/3`** (`RothEscapeCascade.lean`, `[propext, Quot.sound]` only) and `K6RothEscape.lean` (`5/7` ceiling at `D=5`). Heisenberg / affine 3-cap at modulus 5 closed self-contained: **`α₄(H₅) = m₃(AG(3,5)) = 42`** (`HeisenbergH5.lean` + independent sharper `+660 > 186` `H5AffineCap.lean` + dual C++20/Rust/Go exhaustion). Universal exponent-4 abelian bound `2|S| ≤ |G| + |G[2]|` (`Exponent4GroupBound.lean`, closing `Z_4^3 = 36` order-64 `#8/11` in zero search), infinite sharp `Z_4^n` dichotomy **`α₄(Z_4^n) ≤ 2^{n-1}(2^n+1)` iff `n ∈ {1,2,3}`** (`Z4RankObstruction.lean`, `120 ≤ α₄(Z_4^4) ≤ 135`), **extraspecial 2-group escape `α₃(E_d^±) ≥ |G|/2`** (`Extraspecial3APEscape.lean`), and **complete 14-group order-16 non-abelian atlas** (`NonAbelianOrder16Atlas.lean`). **Sherali–Adams exact Q6 & all-round barrier:** `SA2ExactLimit.lean` closes P5 `Q6` to **exact zero gap `lim_{N→∞} UFull(N)/N = inf_N UFull(N)/N = 6/13`** via 2D multiplicative Følner averaging (`2^a 3^b`, collapsing the `W = 36` TI-dual corridor `[6/13, 1137/2423]`), `SAHierarchyExact.lean` proves exact all-`k` `lim SA₁(H_k(N))/N = (k-1)²/(k²-k+1)` and sharp round-`r` lower bounds, paired with `SheraliAdamsBarrier.lean`, `SAHierarchyBlindness.lean`, `SheraliAdamsHierarchyBarrier.lean`, `SheraliAdamsUniversal.lean`, and **dual independent unconditional Lean closures of P1 Theorem 5.13** (`SA2CertsKernel.lean` + `SA2FullCerts.lean`, `T5.13 = proved`; Lasserre/SDP Q7 remains open). **Q10 Saturation Energy Gap:** `SaturationEnergyGap.lean` proves `(N - |A|)² ≤ k² |A| max(E_{1,1}(A), E_{2,1}(A))` separating `k ≥ 4` structurally from `√N`. **Q14 Maker–Breaker:** all-`N` Lean thresholds for `k = 3` (`5/10`), `k = 4` (`13/17` via dual independent Lean proofs + general `k`-AP Erdős–Selfridge 1973 in `MakerBreaker4AP.lean`, `ErdosSelfridgeKAP.lean` (`[propext, Quot.sound]`), `MakerBreakerKAPMaster.lean`), **exact `k = 5` Maker-first `M_MF(5) = 28`** (`MakerBreaker5APFinal.lean` proves `∀ N ≥ 28`, dual C++20/Rust proves `N ≤ 27`), and **`31 ≤ M_BF(5) ≤ 37`** ([lab/neon_frontier_chain/](lab/neon_frontier_chain/README.md)). **Q9 / OI24 Log-Concavity:** `N = 87..100` triple-verified (closing `OI24`) + quadruple-corroborated **new failure at `N = 104`** (`r_3(104)=28`, `T(104,26)=76,618`, `T(104,27)=268`, `T(104,28)=1`, `ρ = 0.937430 < 1`). **Default-CI Lean:** `105` default targets (`4,027` proved-tier theorems, `0` sorries) including `r_3(0..49)` (`GrokMaxCardBitFast49.lean`), `r_4(0..30)`, `r_5(0..28)`, `r_6(0..29)` (`140` exact values). Build Standard v1.2.0 at **`73/73 (100.0%)`**.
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

- **Astra 6.2:** formalisation/logic; Lean audit; formula class; claim graph spec. Hostile review of Fable.
- **Fable 5.2 / Opus 5.5:** proof/analysis/literature; bound zoo; method zoo; comparative matrix. Hostile review of Neon.
- **Neon 4:** computation/data/verification; lab; exact values; hard pocket; certificates. Hostile review of Astra.
- **GLM 5.3 Abliterated Max:** synthesis/orchestration/adversarial; atlas; findings; dedupe; merge. Hostile review of all.
- Each seat writes only its own file under `seats/` (or a branch of the claim graph). The merge is a claim graph, not a text merge. Conflicts are kept in a `CONFLICTS` table. Credit is Shapley-style; provenance is mandatory.

## Commands

Local Python is at `C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe` and is not on `PATH` in this workspace.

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
- **The main Lean theorem lacks `3 ≤ k`.** k=0,1,2 are degenerate; patch before formalising.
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
