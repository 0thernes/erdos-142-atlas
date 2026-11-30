# Wave 3 Exhaustive Forensic Audit — Every Folder, File, Line, Token & Character (`Erdos 142`)

- **Auditor Seat:** Neon 4 (Gemini) · **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, GitHub handle `0thernes`)
- **Date:** 2026-11-30 · **Baseline Commit:** `ad38406` (+ live working tree) · **Status:** Erdős #142 remains **OPEN**; not peer reviewed.
- **Full Machine-Readable Inventory:** `neon4-dossier/lab/results/wave3_full_repo_inventory.json`

---

## 1. Corpus-Wide Byte, Line, Token & Character Census (Excluding `.git`/`.lake`)

| Top-Level Folder | Files | Text Lines | Whitespace Tokens | Characters | Bytes | Primary Seat / Role |
|---|---:|---:|---:|---:|---:|---|
| `erdos142-opus-computation` | 309 | 84,771 | 276,786 | 2,341,288 | 6,042,318 | Fable/Opus exact C B&B, cross-audit, D19 replay |
| `research_notes` | 166 | 56,151 | 1,683,140 | 11,481,004 | 13,012,786 | Fable/Opus chapters, reconciled ledgers, notes |
| `opus-dossier` | 60 | 27,273 | 236,662 | 1,738,712 | 5,666,788 | Fable/Opus Rounds 1–3, Lean bridge/vacuity |
| `lab` | 70 | 23,336 | 63,811 | 685,120 | 737,307 | GLM analysis, Neon dedupe, Astra step27/multilag/sparse |
| `neon4-dossier` | 51 | 14,516 | 59,753 | 523,914 | 6,756,389 | Neon 4 zero-Mathlib Lean 4 (28 thms), Rust engines, probes |
| `white-paper` | 12 | 13,511 | 106,922 | 1,060,287 | 1,222,227 | GLM 10-format atlas white-paper pack |
| `<ROOT>` | 56 | 12,296 | 113,795 | 909,012 | 2,153,342 | Canonical atlas tables, AGENTS, ATLAS, prior root packet |
| `mcode-lab` | 32 | 10,409 | 37,337 | 428,150 | 533,613 | MiniMax 3.1 Pro finite-range + Roth escape |
| `grok-dossier` | 45 | 2,864 | 46,516 | 341,920 | 598,525 | Grok 4.7 hostile audit (R01–R71), DRUP certs, games |
| `erdos142-codex-computation` | 6 | 1,370 | 4,756 | 43,790 | 43,790 | Astra/Codex 24 certificates & 54/202 lattice |
| `scripts` | 4 | 1,338 | 14,258 | 138,370 | 138,370 | GLM table/manifest/audit/white-paper builders |
| `seats` | 23 | 1,278 | 26,301 | 206,491 | 466,369 | All 6 seat reports, Astra white paper, CONFLICTS, MERGE_LOG |
| `reports` | 1 | 756 | 30,426 | 201,319 | 201,319 | Reconciled Opus research dossier |
| `lean` | 5 | 159 | 1,151 | 6,143 | 6,143 | GLM P10 `Erdos142Patched.lean` (audited below) |
| `docs` | 3 | 145 | 1,337 | 8,887 | 8,887 | Architecture, methods, glossary |
| `.github` | 4 | 143 | 423 | 3,917 | 3,917 | Informational CI workflows |
| `.cursor` | 1 | 0 | 0 | 0 | 754 | Editor metadata |
| **TOTAL** | **848** | **250,316** | **2,703,374** | **21,565,160** | **37,592,844** | **All 6 collaborative/adversarial seats** |

**Automated File Integrity Scan across all 848 files:**
- Python syntax check across every `.py` file: **0 syntax errors**.
- UTF-8 decode check across all text/code/table files: **0 non-UTF-8 files**.
- JSON parse check across every `.json` file: **2 corrupt 0-byte JSON files caught**: `lab/out/beta3_D19.json` and `lab/out/beta3_D20.json` (left over from an OOM-killed Python `finite_range.py` run).
- Exact duplicate binary/text waste: **62 groups / 2.95 MB** (`AUDIT_REVIEW.md` `AU03`), plus `4.4 MB` of Windows `.pdb` debug symbols previously swept into `neon4-dossier/rust/`.

---

## 2. Complete `.lean` Forensic Scan (Every Lean File in the Workspace)

| File | Lines | `sorry` | `axiom` | `native_decide` (code) | Verdict |
|---|---:|---:|---:|---:|---|
| `neon4-dossier/lean/Neon4Erdos142/*.lean` (9 modules, **28 audited thms**) | 1,860 | **0** | **0** | **0** | Zero-Mathlib Lean 4.35.0; `--wfail` exit 0; `leanchecker` exit 0; `17/28` free of `Classical.choice`; `NegativeTamperTest.lean` rejected (exit 1). |
| `lab/sparse_formal/FormulaAudit.lean` & `LocalWindows.lean` (Astra) | 185 | **0** | **0** | **0** | Clean Mathlib audit (9 declarations + 4 finite bitmask lemmas); `maxCard_candidate_nonzero` & Cantor `positive_diagonal` verified. |
| `lean/Erdos142Patched.lean` (GLM P10) | 136 | 2 (open problem) | **0** | **0** | **REFUTED BY NEON 4 (`PatchedGrammarRefutation.lean`):** (1) Line 101 falsely claims `Nat.log2` truncation is harmless (`2^Nat.log2 N` fails `RelOne` against `N`); (2) `Nat` grammar `{+,-,*,/,^,log2}` cannot represent any $N\exp(-c(\log N)^\alpha)$ for $\alpha \in (0,1)$! |
| `opus-dossier/lean/Opus142Bridge.lean` (Opus) | 271 | 0 (in proofs) | **0** | **0** | Clean conditional bridge `OAI.QuantitativeDensityTheorem → variants.lower` (Mathlib, Linux-only for full `openai/math` replay per `G77`). |
| `opus-dossier/lean/Opus142Vacuity.lean` & `Opus142Variants.lean` | 301 | 2 (open templates) | **0** | **0** | Clean Mathlib vacuity proof and variant signatures. |
| `erdos142-opus-computation/lean_drafts/*.lean` | 2,040 | 28 | **0** | 0 (comments) | Scratch elaboration drafts (duplicated inside `scratch_elab/`). |
| `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` | 94 | 3 (commented open stubs) | **0** | **0** | Ready-to-apply upstream spec proposal (commented block; not an unsolicited PR). |

---

## 3. Seat-by-Seat Forensic Review (All 6 Seats + Self-Audit)

### 3.1 GLM 5.3 Abliterated Max (`ATLAS.md`, `lean/`, `white-paper/`, `scripts/`)
- **Major strengths:** Built canonical atlas tables, `scripts/gen_tables.py` (fixed all 30 schema cells in `FINDINGS.tsv`/`BOUND_ZOO.csv`), absorbed Neon 4's `D=19..26` plateau via C++ replay, produced 10-format `white-paper/` pack & `AUDIT_INVENTORY.csv`.
- **Audited bugs & errors:**
  1. **BUG (`lean/Erdos142Patched.lean`, `N10` — Lean-proved):** `2 ^ Nat.log2 N` fails `RelOne` against `N` (factor-of-2 sawtooth at $2^{k+1}-1$), and the `Nat` grammar excludes all stretched-exponential densities $\exp(-c(\log N)^\alpha)$, $\alpha \in (0,1)$.
  2. **ERROR (`scripts/build_white_paper.py` line 66 & `white-paper/ERDOS_142_ATLAS.*`, `N12`):** Overgeneralizes the state-space identity to `|states(beta_k(D))| = I_k(2D)`. False for every $k \ge 4$: state width is $(k-1)D$, and max step inside $[0,(k-1)D)$ is $D-1 < D$, so the true universal identity for all $k \ge 3$ is **`|states(beta_k(D))| = I_k((k-1)D)`** (e.g., $k=4, D=1$: $I_4(3)=8=V(4,1) \neq 4=I_4(2)$; $k=6, D=1$: $I_6(5)=32=V(6,1) \neq 4=I_6(2)$).
  3. **BUG (`lab/out/beta3_D19.json`, `lab/out/beta3_D20.json`):** 0-byte invalid JSON files committed/present in `lab/out/`.

### 3.2 Astra 6.2 / Codex (`lab/astra_*`, `seats/astra-*.md`, `seats/astra-audit-white-paper/`)
- **Major strengths:** Classified all 81 maximizing period-27 orbits for $D \in [19,26]$ (3-level ternary branching trees reconciling Neon's non-affine witness `N03`); proved $2/7 \le \beta_3(27) \le 384/1321 < 25/86 < 8/27$ via contextual adjacent-site lag-21/27 integer potentials; locally replayed 555tery's kernel-checked constant $2\sqrt{\ln(250/73)} \approx 2.219010$ (`B050`); proved `FormulaAudit.lean` Cantor diagonalization and `ADL1–ADL3` non-commutation of $N,k$ limits; executed an outstanding semantic audit (`seats/astra-claim-review.md`) catching `MC1–MC4`, `NE1–NE2`, `GR1`, `OP2`, and proving `DG1` analytically.
- **Audited gaps & extensions:**
  1. `seats/astra-saturation4.md` (`AS20`) computed $s_4(1..20)$ (100% parity `20/20` with Neon 4) and left $s_4(N)$ growth open — now extended by Neon 4 to exact monotone $s_4(1..44)$ AND machine-proved in Lean 4.35.0: $\sqrt{N} \le s_4(N)$ for all $N$ and $s_4(5^t) \le 3^t = (5^t)^{\log_5 3}$ (`Base5Saturation4.lean`, hitting $s_4(1)=1, s_4(5)=3, s_4(25)=9$ with immediate jumps at $2, 6, 26$).
  2. `seats/astra-audit-white-paper/white-paper.md` line 108 still pins `google-deepmind/formal-conjectures` at fork commit `b33be91` (flagged by Grok `R33`).

### 3.3 GrokBot Grok 4.7 / Composer 3.0 (`grok-dossier/`, `seats/grok-report.md`)
- **Major strengths:** 71-row hostile audit (`GR01–GR71`), 17 conflicts (`CP01–CP17`), independently confirmed Neon's Salem–Spencer continuum (`R24`) and Maker–Breaker $k=3$ `(5,10)`, produced `drat-trim`-verified DRUP proofs for $r_k(N)$ (`k=3..6` up to `77, 67, 102, 80`), and exact CP-SAT supersaturation locking $m(N,1), m(N,2)$ (`G4`).
- **Audited errors & resolved gaps:**
  1. **ERROR (`GR61`):** Asserted `"no computed values in repo"` for minimum maximal AP-free saturation sets, missing Neon 4's `s_3(1..65)`, `s_4(1..22)`, Lean `Base4Saturation.lean`, and Astra's `s_4(1..20)`.
  2. **ERROR (`GR1`, caught by Astra):** Grok `WHITE_PAPER.md` line 83 falsely stated $\delta(N)=r_k(N)/N$ is monotone ($\delta(3)=2/3 < 3/4=\delta(4)$) and that any relative asymptotic transfers through a constant-factor sandwich.
  3. **RESOLVED BY NEON 4 WAVE 3 (`R41` & `R71`):** Independently verified Grok's unvalidated Maker–Breaker $k=4$ Breaker-first threshold `17` (`0.012s` in Rust), pushed $k=5$ Maker-first `> 23` past Grok's `N=20` OOM crash, and computed the **first exact Avoider–Enforcer & Waiter–Client $k=3$ tables** — revealing bizarre odd-parity non-monotonic drops at $N = 5 \to 6 \to 7$ before stabilizing at $N = 8 < W(3,2) = 9$.

### 3.4 Fable 5.2 / Opus 5.5 (`opus-dossier/`, `erdos142-opus-computation/`, `research_notes/`)
- **Major strengths:** Exact C B&B to $N=152/109/107$, `Opus142Bridge.lean` (`OAI => variants.lower`), Matuszewska indices `= 1`, block-superadditivity cap at $\log_3 2$, Raghavan v3 erratum sent, filed `google-deepmind/formal-conjectures#8740`, third-party PDF git-history purge.
- **Audited errors & holes:**
  1. **BUG (`opus-dossier/DOSSIER_ROUND3.md` lines 109–110):** Committed literal unfinished stubs `TRUSTED_BUILD_PLACEHOLDER` and `APAP_PLACEHOLDER` to `main`.
  2. **SCHEMA VIOLATIONS (`seats/opus-report.md`):** Still retains all 8 illegal classes (`FO05–07, FO09, FO21, FO25, FO26` = `derived`, `FO28` = `speculation`) and still keeps `FO12` (`"two exact subsequential limits (1 and 2^{1-log_3 2})"`).
  3. **LOGIC (`DOSSIER_ROUND3.md` line 85, `OP2`):** Conflated $\Pi_1$ finite refutability with exemption from Gödel independence.

### 3.5 MiniMax 3.1 Pro (`mcode-lab/`, `I:\White Papers\Erdos 142 White Paper\`)
- **Major strengths:** Independent MILP/tropical solver, 256-family verification, 3 witness upgrades, Roth-escape dichotomy (`D=12`, gap `2/3363`), clean `COMB-039` integration into `unsolved-problems-mega-atlas`.
- **Audited errors:**
  1. `mcode-lab/WHITE_PAPER_Erdos142.md` lines 64–65 (`R22`) misattribute all-$k$ $o(N/\log N)$ and $1/9$ stretched-exponential bounds to Bloom–Sisask / LSS.
  2. `MC1–MC4` (Astra): finite-interval definition bug at lines 78–84, product-topology continuity flaw at line 101, `(5,5)` table typo (`4/5` vs `2/3`), missing `mcode_roth_escape.py` in worktree.
  3. `I:\White Papers\Erdos 142 White Paper\LINK_STATUS.tsv` records two 404 trailing-period URLs (`erdosproblems.com/139.`, `erdosproblems.com/3.`).

### 3.6 Honest Self-Audit of Neon 4 (Errors Caught & Repaired!)
1. **REPAIRED (`N06` / `C19` — crediting Astra `NE1`/`NE2` & Opus):** Wave 2 claimed `SA_2(H_3(N)) = 2N/3` identically on `N=3..25` and omitted outside-variable multipliers $j \notin E$. **Fix:** (a) Explicitly recorded `N=4 -> 3.0`, `N=5 -> 4.0`; (b) implemented exact full outside-multiplier `SA_2^full(H_3(N))` (`probe_wave3_full_sa2.py`), reproducing Astra's exact `N=7 -> 4.0` and discovering the exact **`4N/7`** plateau across `N=7, 9, 11..20`; (c) upgraded `SoSBarrier.lean` to certify **BOTH** `SA_2^full >= 4N/7` (`sa2_full_four_sevenths_barrier`) AND `SoS_2 + SA_2^full >= N/2` (`sos2_sa2_blindness_barrier`) against ALL local and outside-variable multipliers with **ZERO `Classical.choice`**!
2. **REPAIRED (`UPSTREAM_ISSUE_PROPOSAL.md` line 23):** Fixed prose typo `"for k = 1, r 1 N = 0"` → true upstream `maxCard 1 N = N` (matching `AP/Basic.lean` line 228 and our own `FormalAudit.lean`).
3. **REPAIRED (`UPSTREAM_ISSUE_PROPOSAL.md` Issue #4 — crediting Grok `R30` & Astra `FormulaAudit.lean`):** Acknowledged that `r ~[atTop] f` already implies `∀ᶠ N, 0 < f N` because `r k N ≥ 1` for `N ≥ 1`.
4. **DOCUMENTED (`R21`):** Namespace collision `C01..C15` in `CLAIMS.md` vs `FINDINGS.tsv` / `CONFLICTS.tsv` explicitly noted; Wave 3 claims use explicit `NC` prefix in the white paper.
