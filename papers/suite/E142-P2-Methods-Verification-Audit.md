# Methods, Verification and Audit Dossier for the Erdős #142 Atlas: How Every Claim Was Produced, Checked, Cross-Reviewed, and Could Be Refuted

*Erdős #142 Atlas paper series, P2 (atlas release v0.24.0)*

Alexander S. Donahue (0thernes), maintainer  
Independent researcher (no institution); ORCID 0009-0006-8168-9648  
Drafted by the Grok seat (an AI system) of the multi-seat Erdős #142 atlas  
Not peer-reviewed; no human mathematician has checked the arguments it describes  
License: Apache-2.0 (repository); OEIS data CC BY-SA 4.0

7 December 2026 (US Pacific, UTC−8)

## Abstract

**In brief.** This paper explains how every result in the series was produced and checked: which programs computed it, which independent program or proof assistant re-checked it, what would refute it, and how a reader can reproduce or authenticate the files. It contains no new mathematics.

This paper documents the process behind the Erdős #142 atlas (`0thernes/erdos-142-atlas`, release v0.24.0, build commit `1cff550431a9232aa400c4fa75fb1f9cbbd16e93`) so that a reader can decide how far to trust each result reported in the main white paper [P1] without trusting any of the AI systems that produced it. It defines the evidential vocabulary precisely; in particular, **"certified" means that a machine-checkable certificate exists in the repository and an independent program re-checks it in exact arithmetic, or that the Lean kernel accepts a proof. It never means human peer review, which no result in the atlas has had.** It then describes the research process (seats, registers, merge and deduplication), the test and continuous-integration ladder, the certificate formats and the exact commands that re-check them, the cross-model and independent-implementation reviews, a falsification table that states for every headline claim what observation would refute it, the reproducibility and authentication chain (file manifests, release tags, build-provenance attestation), the threats to validity, and a full disclosure of AI use. Counts quoted from the registers are generated from the repository at build time (`papers/suite/generated/facts.json`).

**Keywords:** research integrity; verification; certificates; Lean 4; Sherali–Adams; reproducibility; provenance; AI-assisted mathematics; falsifiability.

**MSC 2020:** 68V15 (primary); 11B25, 68V20, 90C05 (secondary).

# 1 Scope and vocabulary

## 1.1 What this paper covers

\[P1\] reports results; this paper reports how they were obtained and
checked. It covers every class of evidence the atlas uses, the tools
that check each class, the people and systems that did the work, and the
known ways the process can fail. It does not restate the mathematics;
theorem numbers below refer to \[P1, §5\] and table numbers to \[P1,
§6\].

## 1.2 Evidential words, defined

The atlas uses one vocabulary everywhere. Two schemes coexist and are
cross-walked in Table 1: the register labels of `AGENTS.md` (nine
labels, used in `FINDINGS.tsv`, `BOUND_ZOO.csv` and `CLAIMS.md`) and the
paper tags K/C/P/N/R/X of \[P1\] (taken from the maintainer’s
*Defensible Independent AI Research Playbook*, edition 1.3). A third
scheme, the playbook’s six-class taxonomy, conflicts with the register’s
ten classes; the repository decided that `AGENTS.md` governs inside the
repository (conflict CP06, decided at v0.4.0;
`grok-dossier/resolutions.tsv`).

Table 1: Evidential vocabulary. “Independent” means a different program,
written separately, reading the same certificate or recomputing the same
value.

| P1 tag | register label | meaning | what checks it |
|----|----|----|----|
| K | proof-checked | a Lean 4 proof accepted by the kernel; axioms limited to the standard three (`propext`, `Classical.choice`, `Quot.sound`) | Lean kernel; `scripts/lean_sorry_fence_audit.py`; CI job `lean 4.35.0 kernel audit` |
| C | computer-assisted | an exact certificate (rational dual, periodic witness, potential function, DRAT/DRUP proof) re-checked by an independent program in exact arithmetic | the verifier commands in Table 3 |
| P | derived | a paper proof written out in \[P1\] or in a cited source | a human reader (none yet) |
| R | reported | stated in an external source and not re-derived here | the source; the reference check |
| N | (observed) | a floating-point or exploratory computation, not a certificate | nothing; it carries no evidence weight |
| X | conjecture, speculation | open | — |
| — | verified | a fact checked against a primary source (a paper, OEIS, a registry page) by a seat | the cited source |
| — | paper-only, unverified | asserted in a source whose argument nobody here has checked | — |

**“Certified”** is used only for K and C. **“Verified”** in the register
means “checked against its primary source”, not “proved”.
**“Independent”** has the narrow meaning above; two AI seats agreeing is
recorded as such and is weaker than it sounds (§8.2). **“Reviewed”** in
this series always means review by another AI seat or by a proof
checker; the atlas has had **no human peer review** (open item OI26,
owner action AX06).

## 1.3 Status of this paper

Like \[P1\], this paper was drafted by an AI seat and has not been read
line by line by the maintainer. Every count it quotes is generated from
the registers when the series is built, and the generator prints the
source of each one (`papers/suite/generated/facts.json`).

# 2 The research process

## 2.1 Seats and lanes

The atlas is a single Git repository edited by several AI research
agents (“seats”), each in its own lane, under one human maintainer who
chose the problem and the directions and owns every decision that
changes licenses, accounts or publication. The owner declares the seats
and their model labels in `README.md` and `AGENTS.md`; each artifact
records its own provenance. The seats active in this release are the
canonical OpenCode/GLM lane and the atlas owners’ scripts, Astra
(Codex), Neon 4, Fable/Opus, MCode (MiniMax), a Google-AI-search lane
and the Grok seat. A lane may edit only its own files; corrections to
another lane’s file are made as separate register rows that say
`Corrects: ID`, or as handoffs listed in the open-issues register.
Everything is committed directly to `main` (no branches or pull
requests, by the maintainer’s rule), and the history is append-only for
evidence: nothing is deleted, and refuted items stay with status
`refuted`.

## 2.2 Registers

Claims live in registers, not in prose (ADR 0002, `docs/adr/`). The main
registers at this build are:

- `FINDINGS.tsv`: 777 rows, each with an id, one of ten classes, a zone,
  the finding, evidence, next step, a status and a label. It is
  generated from `scripts/gen_tables.py` and the seat TSV files, and CI
  checks that regenerating it changes nothing (the “register fixed
  point”).
- `BOUND_ZOO.csv` (290 rows: every bound with author, type, shape, label
  and source), `ZONES.csv` (80 lenses) and `PORTALS.csv` (88 adjacent
  problems).
- `seats/CONFLICTS.tsv` and `seats/grok-google-ai-conflicts.tsv`: 53
  distinct conflicts between claims, each with both sides kept.
- `grok-dossier/errata_status.tsv`, `open_issues_sweep.tsv`,
  `alex_only.tsv`, `resolutions.tsv`: the errata, the sweep items, the
  owner-only actions and the decisions, compiled into
  `grok-dossier/OPEN_ISSUES_REGISTER.md` and analyzed in \[P5\].
- `seats/grok-results-ledger.tsv`: the Grok seat’s 53 result rows (ids
  renamed GL01–GL06 at v0.4.0 to avoid a collision with Astra’s RV rows,
  OI16).

\[P4\] gives the entity model of these registers and charts of their
contents.

## 2.3 Merge and deduplication

`lab/dedupe.py` ingests the registers, normalizes each claim into a node
(stratum, quantifiers, regime, fingerprint hash), merges duplicates only
when they agree on witness and validity range, and records cycles and
schema violations. At this build it read 824 claims, merged 0, retained
1 conflict and 1 corecursive cycle, and reported 0 schema violations
(the Fable/Opus rows that put a label in the class column, register row
GR83). Because merging requires agreement on witness and range, two
claims with the same number but different constraint families are kept
apart (the 54/202 lattice test in `PREREGISTRATION.md`).

## 2.4 Pre-registration

`PREREGISTRATION.md` states, before the computations, what the
computational programs may claim and what would refute them (for example
“the D-flow is non-increasing in D; refuted by a computed
$`\beta_k(D)>\beta_k(D+1)`$”). The falsification table of §6 extends
this to every headline claim of \[P1\].

## 2.5 Novelty search

Every “new as far as we can tell” in \[P1, §7\] is the outcome of a
logged search (arXiv, OEIS, Crossref, the erdosproblems registry and
forum, formal-conjectures) recorded next to the claim. A CI gate
(`grok-novelty-gate.yml`, `scripts/novelty_gate.py`) fails on uncited
novelty wording in the registers; `scripts/novelty_check.py` scans five
files against nine prior-art rules. Six priority claims made earlier
were wrong because a public table already held the data (E01–E05, E16);
this base rate is why \[P1\] never claims priority without the search,
and why MathSciNet and zbMATH, which were not searched, are named as a
gap.

# 3 Tests and continuous integration

## 3.1 The ladder

Table 2: The check ladder, cheapest first. “Where” is the CI job or the
command; CI is informational by the maintainer’s rule (“a red run is a
finding, not a barrier”), so a failing run is recorded and fixed, never
hidden.

| rung | what it checks | where |
|----|----|----|
| 1\. Register fixed point | regenerating `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` from their generators changes no byte | CI `lab`: `python scripts/gen_tables.py && git diff --exit-code -- …` |
| 2\. Unit and regression tests | `178` tests in `lab/tests/`, `54` in `lab/sat/`, `26` in `site/`, `10` in `neon4-dossier/sat/`, `10` in `lab/neon_spectral_sos/tests/`, `6` in `lab/affine_folner_suite/`, and `3` cross-shell checklist tests in `scripts/test_repo_checklist.py` (`287` core total: schema whitelists, golden tables, negative paths, digest regeneration, manifest content, chained-frontier checks) | `python -m unittest discover -s lab/tests` (CI `lab`, and on Ubuntu, Windows, macOS in `cross-platform`) |
| 3\. Lab re-run | the canonical lab regenerates `lab/out/` and the claim graph | CI `lab`: `python lab/analysis.py`, `python -B lab/dedupe.py` |
| 4\. Certificate verifiers | prior certificates, cutoff-28 enumeration, all-length linear relaxation, half-extension, sparse-difference certificates, both sets of second-round Sherali–Adams certificates (zero-float, `--require-below-half`) | CI `lab`, one step each; Table 3 |
| 5\. Lean | Kernel replay, axiom checks and a falsified test case. The source audit counts 13,293 theorem and lemma declarations across 608 proved-tier files, with 0 explicit `sorry` sites. The 8 designated open or draft files contain 62 such sites. Since v0.5.0, 70 further finite facts are checked by `decide +kernel` in core Lean with a tamper test (`grok-dossier/lean-core`). | CI `lean 4.35.0 kernel audit`, `scripts/lean_sorry_fence_audit.py`, optional `grok-lean-mathlib.yml` |
| 6\. Integrity evals | every registered arXiv/DOI identifier resolves with a title; no uncited novelty wording | `evals/citation_integrity.py`; `scripts/novelty_gate.py`, `scripts/novelty_check.py`; CI `novelty-gate` |
| 7\. Independent cross-check | the MCode seat’s independent probe | CI `lab` step “Independent cross-check (MCode seat)” |
| 8\. Build Standard audit | 90 items of the maintainer’s Build Standard v1.2.0 | `bash scripts/audit-repo.sh` or `pwsh scripts/Audit-Repo.ps1`; CI step (report only) |
| 9\. Manifests | SHA-256 of each tracked Git blob except the two outer manifests | `sha256sum -c MANIFEST.sha256` and the per-directory manifests (§7) |
| 10\. Release attestation | GitHub build-provenance attestation of `SHA256SUMS` for the papers and the Astra edition | CI `release hashes and attestation`, on a published release |

Since v0.4.0 every CI runner image is pinned (`ubuntu-24.04`,
`windows-2025`, `macos-15`) so that a silent image upgrade cannot change
outputs (OI19). The Build Standard v1.2.0 audit at `v0.24.0` passes **73
items**, with 0 partial, 0 failing, and 17 not applicable
(`docs/BUILD_STANDARD_COMPLIANCE.md`); the dual Build Standard +
Playbook v1.3 summary is in `docs/CHECKLIST_AUDIT.md` and the full
43-item Gold Standard Release Checklist of *Defensible Independent AI
Research Playbook* (v1.3) is scored at `v0.24.0` in
`docs/PLAYBOOK_V13_COMPLIANCE.md` (with the historical `v0.4.0`–`v0.5.0`
Grok baseline kept unchanged in `docs/GROK_COMPLIANCE_REPORT.md`).

## 3.2 What the tests do not cover

The tests check the registers, the lab and the certificates. They do not
check prose: a sentence in a seat’s Markdown file can be wrong while
every test passes, which is exactly how the residual errata of \[P5,
§3\] survived. They do not check that a formal statement means what its
English gloss says (the vacuity of the original \#142 formal statement,
\[P1, Prop. 5.19\], was found by reading, not by testing).

# 4 Certificates and how to check them

## 4.1 Formats

- **Periodic witnesses** (lower bounds for $`\beta_k(D)`$): a word of
  period $`p`$, checked for legality and density by any program.
- **Potential and strict-prefix certificates** (upper bounds for
  $`\beta_k(D)`$): a finite set of histories with maximal score $`M_D`$
  for a rational target $`p/q`$; \[P1, Lemma 5.2\] (after
  Raff–Zeilberger (Raff and Zeilberger 2009) for small $`D`$) turns them
  into $`\beta_3(D)\le p/q`$ and \[P1, Thm 5.4\] into
  $`r_3(n)\le\lfloor(pn+M_D)/q\rfloor`$.
- **Rational LP duals** (Sherali–Adams values (Sherali and Adams 1990)):
  an exact rational dual vector whose objective bounds the relaxation;
  the verifier rebuilds the constraint matrix itself and checks
  feasibility and objective in rational arithmetic, with no floating
  point. For the second linear round, Lean proves the definition-level
  facts used by the paper: subadditivity, the two base bounds and the
  embedding of any extremal 3-AP-free set as a feasible integral point.
  The full statement is `GrokU.lemma5_12` \[P1, Lemma 5.12\]. The
  numerical dual certificates have their own exact rational replay.
- **SDP rationalizations** (Lasserre (Lasserre 2001) and PSD bounds): a
  rational matrix whose positive semidefiniteness is checked exactly
  (Cholesky in rationals); the solver run that produced it is not
  bit-for-bit reproducible, the check is.
- **DRAT/DRUP proofs** (finite $`r_k`$ values): checked by `drat-trim`
  and, since v0.5.0, by the verified chain DRUP → LRAT (`drat-trim -L`)
  → `cake_lpr` (CakeML, verified in HOL4): 312 of 312 `s VERIFIED UNSAT`
  (GR206, `grok-dossier/lab/verified_sat/`). For a subset of the finite
  interval, Lean proves the equivalence between the progression clauses
  and progression avoidance for every $`k\ge 2`$. Lean also checks the
  G2 counter’s two directions for every valid threshold. Given those
  ordered clauses, the replay assigns variable numbers and recovers all
  312 archived DIMACS hashes. The general correctness of numbering and
  serialization remains open (\[P1, §11\]). The logical prefix-counter
  encoding in the separate $`r_3(212)`$ search has its own Lean
  equivalence (\[P1, §4\]).
- **Lean proofs**: checked by the Lean 4 kernel, with axiom lists
  printed and a tamper test that must fail.

**December 1 replay (computer-assisted).** The verifier regenerated all
312 finite-interval formulas and proofs and checked them with
`cake_lpr`. The DIMACS inputs, DRUP traces and LRAT proofs matched the
archived digests. In a separate four-term calculation at cutoff 22, all
26 cyclic cases, one for each period from 23 to 48, also reproduced
their archived LRAT digests and passed the checker. Each cyclic result
excludes the weight threshold stated for its own period. [Finite
interval
receipts](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/grok-dossier/lab/verified_sat/replay-2026-12-01/README.md)
· [Cyclic
receipts](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/grok-dossier/certs/cyclic_k4_d22/independent-replay/README.md)

## 4.2 Commands

Table 3: Verifier commands, run from the repository root. CI runs the
Sherali–Adams, Lean, fence-audit, encoding and $`\beta_3`$-ladder checks
on every push; the others were last run on the box on 30 November (US
Pacific) or 1 December 2026 (Manila). “Expected” is what a correct
checkout prints.

| claim in \[P1\] | command | expected |
|----|----|----|
| second-round SA certificates (Table 5) | `python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json` | `VERIFIED` for every file |
| $`\beta_3`$ ladder, $`D\le38`$ (Table 1) | `python -B grok-dossier/beta_ladder/verify.py` | agrees with `ladder.json` |
| $`\beta_k`$, $`k\ge4`$ (Table 2) | `python -B grok-dossier/beta_ladder/verify_k.py` | agrees with `k_ladder.json` |
| cutoffs 39–51 | `lab/astra_prefix_crosscheck/check.cpp`, `layers39.cpp` (README there) | `cutoff39.tsv`, `receipt.tsv` |
| finite $`r_k`$ proofs | `just verify` (Codex `finite_range.py verify`, `constraint_cores.py verify`) | pass |
| 312 SAT proofs | Astra’s replay (`docs/research/SCIENTIFIC_REVIEW.md`); `python grok-dossier/lab/verified_sat/lrat_replay.py` | 312 hashes match; `drat-trim` accepts; `cake_lpr` prints `s VERIFIED UNSAT` 312 times |
| $`\beta_4(22)=16/39`$ (Table 2) | [Periodic witness and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff22-lower/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff22-future/README.md) | Lean checks admissibility of all prefixes of the period-78 word and their lower counts. An independent C++ reader reconstructed 811,806,470 visits from 1,130,075 checkpoints for the matching upper bound. A 34-site witness attains the additive constant 236. |
| Lean, kernel-checked finite facts | `bash grok-dossier/lean-core/run.sh` (required CI job `grok-lean-core.yml`) | 70 theorems; `TamperMustFail.lean` rejected |
| Lean coverage table | `python grok-dossier/lean-coverage/lean_coverage.py` | `LEANCOV_OK`; no dangling Lean reference |
| Lean, zero-Mathlib library | CI job `lean 4.35.0 kernel audit` (`neon4-dossier/lean`) | builds; axioms within the standard three; tamper test rejected |
| Lean, Mathlib drafts & proofs | `grok-dossier/lean-ci/run_all.sh` | 33 files in 5 dependency waves (incl. `GrokProp58`, `GrokProp516`, `GrokThm513`, `BehrendRounding`, `GrokProp515`, `GrokThm517`, `GrokSaturation`, `GrokConstants`, `GrokProp57`) compile; `TamperMustFail.lean` fails |
| Lean 4.35.0 zero-Mathlib kernel suite | `cd lean && lake build && lake env leanchecker SA2ExactLimit SA2ExactSixThirteenths SAHierarchyExact RookFolnerSA PrimeBaseSaturation SaturationEnergyGap SaturationK4Exact Lasserre3CyclicSOS Extraspecial3APEscape NonAbelianInfiniteAP4 NonAbelianOrder16Atlas NonAbelianOrder32Splitting Order64CommutatorStaircase ErdosSelfridgeKAP MakerBreakerKAPMaster MakerBreaker4AP MakerBreaker5APFinal AvoiderEnforcerOscillation Cutoff69Plateau RothEscapeCascade SheraliAdamsHierarchyBarrier` | zero errors, zero `sorry`, zero `native_decide`, standard axioms only (`126` default targets, `325` `.lean` files / `313` proved-tier, `5,619` proved-tier theorems, `411 + 39` audited axioms across 4 Lake projects, `leanchecker` exit 0) |
| stdlib CDCL + RUP/DRAT/LRAT & cross-verifier | `python -B lab/sat/certified_proofs.py --verify && python -B -m unittest discover -s lab/sat` | 23/23 receipts verified; all `test_sat_kit`, `test_rup_verifier`, `test_lrat_bridge`, and `test_cross_verifier` (differential `verify_rup.py` versus `drup.py`) tests pass |
| order-64 abelian census & $`\mathbb{Z}_{64}=24`$ | `python -B lab/z64_control/verify_order64_census.py --verify` | all 11 abelian groups + $`H_4`$ verified; 6 base RUP + 78 $`\mathrm{AGL}(1,\mathbb{Z}_{32})`$ RUP proofs accepted by `verify_rup.py` |
| fence audit | `python scripts/lean_sorry_fence_audit.py` | 0 violations |
| top-coefficient rows (Table 6), counter 1 | `grok-dossier/tsotchke-lab/c/lc_scan2.sh` | `results/c_lc_*.out` |
| top-coefficient rows, counters 2–4 | `neon4-dossier/tsotchke-bridge/tail_logconcavity_70_92_omp.cpp`, `lab/logconcavity_zig/lc_counter.zig`, `lab/neon_frontier_chain/logconcavity_rust.rs` | bit-for-bit agreement on `N=70..100` (closing `OI24`) and `N=104` `FAIL_TOP` (`76,618 / 268 / 1`) |
| interval CNF encoding | `python lab/astra_audit/verify_grok_encoding.py` | the reconstructed CNF matches the Grok logs |
| register, errata, open issues | `python grok-dossier/tools/make_open_issues.py --check` | no stale file |

The cutoff-23 certificate uses 154,591 checkpoints. Coordinate-based
replay visited 1,072,566,147 nodes and checked 187,904 block leaves. The
largest score $`27s-11n`$ for admissible words of length $`n`$ and
weight $`s`$ was 166. At cutoffs 24–26, admissibility implies cutoff-23
admissibility. The same upper bound and Neon’s period-27 witness of
weight 11 give the four exact densities. [Cutoff-23 certificate and
plateau
proof](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff23-26/README.md)
· [Lean
statements](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lean/Cutoff23Plateau.lean)

The earlier $`23/55`$ upper certificate has its own replay record. Grok
produced the dump. Neon’s enlarged-table checker and a native Lean
executable each recovered 94,724,059 histories, 95,095,130 verified
edges and maximum surplus 318. The latter checks the complete instance
outside the kernel. Lean proves the symbolic induction from closure to
the inequality for all admissible words. The sharper $`16/39`$ upper
certificate uses a separate checkpoint file and verifier. [Earlier dump,
hashes and
replay](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff22-23-55/README.md)
· [Upper certificate and independent
replay](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff22-future/README.md)

## 4.3 Lean coverage

Every numbered statement and every mathematical erratum of \[P1\] has a
row below saying how much of it the Lean kernel checks. The table is
generated and its Lean references are checked for existence on every
build.

Rows: 41 (one row groups the 29 non-mathematical errata). Before v0.5.0:
proved 10, partial 4, statement 1, open 18, not formalizable now 4, not
formalizable 2. Current: proved 24, decide 6, partial 7, statement 1,
not formalizable now 1, not formalizable 2.

| id | statement | Lean status | where | note |
|----|----|----|----|----|
| L5.1 | Lemma 5.1, existence of $`\beta_k(D)`$ (subadditivity, Fekete) | proved | `grok-dossier/lean-ci/proofs/GrokStatements.lean: GrokStmt.f_subadditive, GrokStmt.tendsto_beta, GrokStmt.beta_le_div` | Mathlib; CI job grok-lean-ci |
| L5.2 | Lemma 5.2, strict-prefix reduction | proved | `lean/StrictPrefixReduction.lean: StrictPrefixReduction.strict_prefix_reduction, affine_bound_of_strict_prefix, density_le_of_strict_prefix, nonvacuity_strict_prefix; lab/atlas_review_20261130/StrictPrefix28.lean; FiveTermCutoffs.lean` | Unconditionally proved for arbitrary k, D, p, q, M in zero-Mathlib Lean 4.35.0 (purely constructive, axioms \[propext, Quot.sound\] only, zero Classical.choice; leanchecker-verified). |
| T5.3 | Theorem 5.3, the sandwich bounds for $`\beta_3(D)`$ in terms of $`r_3`$ | proved | `GrokStmt.thm5_3 (both halves: GrokStmt.sandwich_lower, GrokStmt.sandwich_upper)` | lower half by the periodic block construction; axioms propext, Classical.choice, Quot.sound |
| T5.4 | Theorem 5.4, finite certificate inequality $`q\,f_{k,D}(n)\le pn+M`$ | partial | `lean/StrictPrefixReduction.lean: StrictPrefixReduction.r_bound_of_strict_prefix, r_le_div_of_strict_prefix; lean/GeneralCompression.lean: GeneralCompression.step_compress_all_k, legal_iff_not_blocked_all_k, k3_blocked_shift_formula, compressed_potential_sound_all_k; GrokStmt.Stmt_Cert; StrictPrefix28.cutoff28_interval; FiveTermCutoffs.cutoff7_interval` | General k, D, p, q, M finite certificate inequality (`StrictPrefixReduction`) and uniform all-k lossless `(recent_{(k-2)D}, blocked_D)` state-compression potential soundness (`GeneralCompression`, 5-kernel verified, `[propext, Quot.sound]` only) proved in zero-Mathlib Lean 4.35.0; the large cutoff-graph enumerations themselves are checked by dual-language C++/Zig/Rust/Go verifiers. |
| T5.5 | Theorem 5.5, no power law: $`\log(1/\beta_3(D))=o(\log D)`$ | proved | `GrokStmt.thm5_5 (from GrokStmt.beta_three_lower, GrokStmt.beta_three_le_one, GrokStmt.sandwich_lower, behrend_maxCard_three)` | The limit is proved. The Behrend estimate gives the upper bound on $`\log(1/\beta_3(D))`$ with $`C=4`$. P1 proves the growing lower bound on paper. |
| T5.6 | Theorem 5.6, certified ladder of $`\beta_3(D)`$ | partial | `lean/StrictPrefixCertEngine.lean: StrictPrefixCertEngine.affine_bound_of_bst; lean/RothEscapeD13.lean: RothEscapeD13.density_D13_to_D18; lean/RothEscapeD12.lean: RothEscapeD12.beta3_ladder_1_to_18; lean/Cutoff52Plateau.lean: Cutoff52Plateau.triple52_of_checkpoints; lean/Cutoff65Plateau.lean: Cutoff65Plateau.exact_of_checkpoints; lean/Cutoff69Plateau.lean: Cutoff69Plateau.exact_of_checkpoints; lean/Cutoff27Plateau.lean: Cutoff27Plateau.exact_of_checkpoints; lean/Cutoff5_25.lean: Cutoff5_25.bracket_25_26; lean/K6RothEscape.lean: K6RothEscape.k6_d5_roth_escape; lean/RothEscapeCascade.lean: RothEscapeCascade.cyclic6_ceiling_all_ge_8; lean/HigherCutoffsFrontier.lean: HigherCutoffsFrontier.beta6_10_isDensity; lean/CutoffFrontierExt.lean: CutoffFrontierExt.period_ge_412_of_density_277_412; grok-dossier/lean-ci/proofs/GrokBeta3Upper.lean: GrokBeta3Upper.occupancy_of_potential; lean/FiniteFrontier.lean: period28_free_27, period52_free_51; GrokFinite.beta3_52_lower, beta3_52_bracket (decide); CyclicDensity.word19_free; StrictPrefix28; GrokBeta3.word52_density` | Zero-Mathlib Lean 4.35.0 (`StrictPrefixCertEngine`, `RothEscapeD13`, `RothEscapeD12`) proves exact `IsDensity 3 D p q` for `1 ≤ D ≤ 18`. Five/six-kernel verified Lean (`Cutoff52/65/69Plateau`, `Cutoff27Plateau`, `Cutoff5_25`, `K6RothEscape`, `RothEscapeCascade`, `HigherCutoffsFrontier`, `CutoffFrontierExt`) proves compression, block/tree induction, periodic witnesses, sharp intercepts (`466, 530, 39, 32, 38`), exact `β_3(52..64) = 14/65`, `β_3(65..68) = 14/69` (`3.79B` transitions), `β_3(69..84) = 1/5` (`5.88B` transitions; tri-verified C++20/Safe Rust/Zig), `β_4(27..34) = 2/5`, `5/9 ≤ β_5(25..26) ≤ 3/5` (`cp=0`; 4-language corroborated `≤ 11/18` in `lab/hpc_cutoffs/`), unconditional `β_6(1..6)` + `5/7` ceiling + `D=5` escape `2/105`, constructive all-period cyclic ceiling `≤ 2/3` (`[propext, Quot.sound]` only), and `β_6(7..10) = 28/41, 277/412` (minimal period `≥ 412`), `75/112, 17/26` + `β_6(11) ∈ [13/20, 15/23]` (dual Zig/Rust 127.66M edges), plus `GrokBeta3Upper` potential schema. |
| P5.7 | Proposition 5.7, the D=12 Roth escape | proved | `lean/StrictPrefixCertEngine.lean: StrictPrefixCertEngine.affine_bound_of_bst, StrictPrefixCertEngine.density_D1..density_D11; lean/RothEscapeD13.lean: RothEscapeD13.upper_D13, RothEscapeD13.density_D13_to_D18, RothEscapeD13.cap3_Z13_le_4, RothEscapeD13.max_cyclic_density_ge_13; lean/RothEscapeD12.lean: RothEscapeD12.upper_D12, RothEscapeD12.density_D12, RothEscapeD12.pat177_free_D12, RothEscapeD12.pat177_has_step13_triple, RothEscapeD12.beta3_ladder_1_to_18, RothEscapeD12.cyclic_attained_except_12, RothEscapeD12.prop_5_7_roth_escape; lean/RothEscape.lean: RothEscape.periodic_prefix_lower, RothEscape.word177_free_12, RothEscape.word177_step13_triple, RothEscape.roth_escape_margin_exact, RothEscape.cap3_Z13_upper..cap3_Z19_upper, RothEscape.word56_free_11, RothEscape.word140_free_13, RothEscape.word30_free_5; grok-dossier/lean-ci/proofs/GrokProp57.lean: GrokStmt.prop5_7_roth_escape; lab/atlas_review_20261130/CyclicDensity.lean: CyclicDensity.sharp_over_all_periods; GrokFinite.roth_escape_margin` | Complete UNCONDITIONAL zero-Mathlib Lean 4.35.0 kernel proof (`lean/RothEscapeD12.lean: prop_5_7_roth_escape`, `leanchecker`-verified, standard axioms only, zero external certificates): proves all-length `D=12` upper bound `177 * ones ≤ 56 * len + 632` (18,940-state closed strict-prefix BST) giving `β_3(12) = 56/177`, all-length `D=13` upper bound `19 * ones ≤ 6 * len + 68` (9,453-state BST) giving `β_3(13..18) = 6/19`, exhaustive `cap_3(Z_13) ≤ 4`, unconditional all-period cyclic optimum `max_{p ≥ 13} \|A\|/p = 6/19` (`max_cyclic_density_ge_13`), exact gap `2/3363`, explicit step-13 triple `{9,22,35}` in the period-177 witness, and cyclic attainment for every other `1 ≤ D ≤ 16` (`cyclic_attained_except_12`); independently corroborated by `lean/RothEscape.lean` and Mathlib `GrokProp57.lean`. |
| P5.8 | Proposition 5.8, $`r_3/r_m\to0`$ for $`m\ge65`$ under Raghavan’s bound | proved | `grok-dossier/lean-ci/proofs/GrokProp58.lean: GrokStmt.prop5_8_general, GrokStmt.prop5_8_raghavan, GrokStmt.prop5_8_bloom_sisask, GrokStmt.prop5_8_kelley_meka, GrokStmt.cor5_9_raghavan` | Proved in Lean 4.33.1 + Mathlib from the explicitly supplied analytic bounds (general subpolynomial loss L(N) = (log N)^{o(1)}, plus Raghavan m≥65 → Stmt_Prop5_8 and Stmt_Cor5_9, Bloom–Sisask m≥513, Kelley–Meka m≥4097; axioms propext, Classical.choice, Quot.sound). |
| C5.9 | Corollary 5.9, pointwise minimum, fixed-index liminf and upper-density estimate | proved | `GrokStmt.cor5_9_pointwise, GrokStmt.cor5_9_of_prop5_8, GrokStmt.fixed_index_4096_from_estimates` | The pointwise bound allows a varying index. The $`j\le64`$ liminf uses Prop. 5.8. Published analytic estimates, supplied as Lean hypotheses, give a fixed $`j\le4096`$ and upper density at least $`1/4094`$. |
| T5.10 | Theorem 5.10, first-round Sherali–Adams value $`4N/7`$ | proved | `lean/SheraliAdams1.lean: SheraliAdams1.dual_sound_linear, primal_sound_sa1; lean/SheraliAdams1Certs.lean: SheraliAdams1.sa1_upper_3..17, sa1_upper_ge_11, thm_5_10; neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean: sa2_full_four_sevenths_barrier` | Complete zero-Mathlib Lean 4.35.0 kernel proof: all 15 exact rational duals $`N=3\dots17`$, all 6 non-uniform primals, uniform $`4N/7`$ witness, and strong induction for all $`N\ge11`$ plus $`\mathrm{SA}_1(10)=166/29`$ (`leanchecker`-verified, standard axioms only). |
| T5.11 | Theorem 5.11, first PSD separation | proved | `lean/PSDSeparationTheory.lean: PSDSeparation.cauchy_schwarz_int, integral_psd_feasible, mod_odd_psd_feasible, sos_psd_feasible, uniform_psd_lower, psd_window_upper; lean/PSDSeparation.lean: PSDSeparation.psd_upper_15_center, psd_upper_16..21, psd_strict_upper_ge_15, psd_limiting_density_half, thm_5_11` | Complete zero-Mathlib Lean 4.35.0 kernel proof (closes the last open coverage row): equality $`\mathrm{SA}_1^{+}(N)=\mathrm{SA}_1(N)`$ for $`1\le N\le14`$ (including exact integer SOS witnesses at $`N=8,10`$), strict separation $`\mathrm{SA}_1^{+}(N)<4N/7`$ for every $`N\ge15`$ (7 kernel-checked PSD duals plus stride-7 induction), 15-site bracket $`25/3\le\mathrm{SA}_1^{+}(15)\le433/51`$, all-size window sandwich $`(N+1)/2\le\mathrm{SA}_1^{+}(N)\le(N+L-1)(L+1)/(2L)`$, and exact limiting density $`1/2`$ (`leanchecker`-verified, standard axioms only). |
| L5.12 | Lemma 5.12, subadditivity of $`U`$ | proved | `GrokU.U, GrokU.feasible, GrokU.U_one, GrokU.U_three, GrokU.U_subadditive, GrokU.r3_le_U, GrokU.lemma5_12, GrokU.feasible_indicator, GrokChallenges.Lemma5_12` | Rounds 6–7: U(N) is the SA_R2 degree-3 moment LP on {0..N-1}. All four conjuncts are kernel-checked theorems (standard axioms only: propext, Classical.choice, Quot.sound; no sorry): U(1)≤1, U(3)≤2, U(a+b)≤U(a)+U(b), and $`r_3(N)\le U(N)`$. The last is the integral-point argument: the indicator of a shifted maxCard witness is a feasible 0-1 moment whose objective equals the card. |
| C5.4S | strictness for every $`n\ge45`$: $`E(n+211)-r_3(n+211)\ge11`$, and $`E(n)>r_3(n)`$ for $`n\ge45`$ | partial | `lean/MaxCardBitmask.lean: MaxCardBitmask.noExt3_sound, MaxCardBitmask.r3_table_0_to_44; lean/GrokMaxCardBitmaskExtTable.lean: GrokMaxCardBitmaskExtTable.r3_table_0_to_46; lean/MaxCardBitFast.lean: MaxCardBitFast.noExtBit3_sound, MaxCardBitFast.upper_of_noExtBit3; lean/MaxCardBitFast47.lean: MaxCardBitFast47.r3_47; lean/MaxCardBitFast48.lean: MaxCardBitFast48.r3_48, MaxCardBitFast48.r3_table_0_to_48; lean/GrokMaxCardBitFast49.lean: GrokMaxCardBitFast49.r3_49; grok-dossier/lean-ci/proofs/GrokCor54.lean: GrokCor54.maxCard_subadditive, row_gap, ladder_slopes, gap11, cor54_strict` | Zero-Mathlib Lean 4.35.0 now extends the default-CI kernel-checked exact `r_3(N) = A003002(N)` table through `0 ≤ N ≤ 49` via the native-bitmask engine `MaxCardBitFast` (`r_3(47)=16` in 2.05 GiB, `r_3(48)=16` in 2.59 GiB) plus site-split `GrokMaxCardBitFast49` (`r_3(49)=16`, ≤ 3.22 GiB), all `leanchecker`-verified under 5 GiB CI budget. In Mathlib, `GrokCor54` proves the implication from `r_3(211) ≤ 43`, 13 certified lines, and `45 ≤ n ≤ 210`; `50 ≤ n ≤ 211` and `r_3(212)` stay outside Lean. |
| T5.13 | Theorem 5.13, $`U(N)<N/2`$ for $`N\ge17`$ and exact limit $`6/13`$ (unconditional + Rook-SA) | proved | `lean/SA2ExactLimit.lean: SA2ExactLimit.sa2Full_exact_limit_6_over_13; lean/SA2ExactSixThirteenths.lean: SA2ExactSixThirteenths.sa2Full_exact_limit_six_thirteenths; lean/SAHierarchyExact.lean: SAHierarchyExact.sa1_exact_limit_all_k; lean/RookFolnerSA.lean: RookFolnerSA.rook_sa_lower_all_k_r, RookFolnerSA.sa2_H4_exact_limit_21_over_34, RookFolnerSA.sa2_H5_exact_limit_52_over_73, RookFolnerSA.sa3_H3_strict_separation_from_sa2; lean/RookFolnerExactExt.lean: RookFolnerExactExt.sa2_H6_exact_limit_105_over_136, RookFolnerExactExt.sa2_H8_exact_limit_301_over_358, RookFolnerExactExt.sa2_H7_window_186_229_to_13_16, RookFolnerExactExt.sa3_H3_upper_848_over_2177, RookFolnerExactExt.sa3_cyclic_Z11_exact_8_21, RookFolnerExactExt.sa3_cyclic_Z13_exact_8_21, RookFolnerExactExt.sa2_cyclic_Z11_k7_exact_186_229; lean/SA2FullCerts.lean: SA2FullCerts.thm_5_13_unconditional; lean/SA2CertsKernel.lean: SA2CertsKernel.thm_5_13_unconditional; lean/SheraliAdamsHierarchyBarrier.lean: SheraliAdamsHierarchyBarrier.sa_full_all_level_barrier, SheraliAdamsHierarchyBarrier.ufull_ti_upper_W36; lean/SheraliAdamsBarrier.lean: SheraliAdamsBarrier.sa_t_k3_formula; lean/SAHierarchyBlindness.lean: SAHierarchyBlindness.sa2Feasible_blocks_absurd; grok-dossier/lean-ci/proofs/GrokThm513.lean: GrokU.UFull, thm5_13_below_half_all_N` | UNCONDITIONALLY kernel-proved across zero-Mathlib Lean 4.35.0 engines: two independent exact zero-gap closures of Q6 `lim UFull(N)/N = 6/13` (`SA2ExactLimit`, `SA2ExactSixThirteenths`), exact all-`k` `SA_1` (`SAHierarchyExact`), universal Rook-Placement SA law (`RookFolnerSA`, `RookFolnerExactExt`: exact `SA_2(H_4)=21/34`, `SA_2(H_5)=52/73`, `SA_2(H_6)=105/136`, `SA_2(H_8)=301/358`; tightened `SA_2(H_7) ∈ [186/229, 13/16]`; sharpened `SA_3(H_3) ∈ [8/21, 848/2177] < 46/117 < 2/5`; exact cyclic `SA_3(Z_11)=SA_3(Z_13)=8/21` and `SA_2(Z_11, k=7)=186/229`), dual unconditional `T5.13`, and all-round linear barriers. |
| P5.14 | Proposition 5.14, order-two, order-three, and complete half-plane Lasserre barriers | proved | `lean/Lasserre2Cert.lean: Lasserre2Cert.lasserre2_gram_sound, Lasserre2Cert.lasserre2_below_half_all_ge_17, Lasserre2Cert.lasserre2_limiting_density_23; lean/Lasserre2LinearBarrier.lean: Lasserre2LinearBarrier.lasserre2_linear_barrier_all_N; lean/HigherOrderLasserreBarrier.lean: HigherOrderLasserreBarrier.lasserre_critical_two_sevenths_all_r_k, HigherOrderLasserreBarrier.bounded_codegree_lasserre_linear_barrier, HigherOrderLasserreBarrier.lasserre_linear_blindness_all_k_ge_r_plus_2; lean/CriticalLasserreLinearBarrier.lean: CriticalLasserreLinearBarrier.critical_boundary_lasserre_linear_barrier, CriticalLasserreLinearBarrier.lasserre_critical_diagonal_all_r_ge_3, CriticalLasserreLinearBarrier.lasserre3_H4_linear_barrier_all_N, CriticalLasserreLinearBarrier.lasserre_halfplane_linear_blindness, CriticalLasserreLinearBarrier.subdiagonal_pair_unbounded_degree; lean/Lasserre3CyclicSOS.lean: Lasserre3CyclicSOS.strict_L3_lt_L2_separation_Z13` | 6-kernel zero-Mathlib Lean 4.35.0 (+ standalone Palomar packages `palomar_higher_lasserre`, `palomar_critical_lasserre`): seals unconditional linear blindness across the ENTIRE closed half-plane `∀ r ≥ 1, k ≥ max(3, r + 1), N` (`L_2^+(H_3) ≥ N/16`, `L_r^+(H_k) ≥ (2/7)N` for `k ≥ 2r`, bounded-codegree `k ≥ r + 2`, critical diagonal `k = r + 1` for all `r ≥ 3` incl. `L_3^+(H_4)`, `L_4^+(H_5)`, `L_5^+(H_6)`), sharp `(2, 3)` sub-diagonal obstruction at `L_3(H_3)`, finite `L_2` upper bounds (`< 0.4032`), cyclic `p=5..41` frontier, and strict `L_3^+(Z_13) < L_2^+(Z_13)` separation. Only sub-diagonal `k ≤ r` (starting at `L_3(H_3)`) remains open. |
| P5.15 | Proposition 5.15, rounding the leading Behrend objective | proved | `grok-dossier/lean-ci/proofs/BehrendRounding.lean: BehrendRounding.rounding_loss, BehrendRounding.nearest_loss_le, BehrendRounding.nearest_loss_small, BehrendRounding.behrend_rounding_loss, BehrendRounding.behrend_nearest_tendsto_zero, BehrendRounding.behrend_exp_factor_tendsto_one, BehrendRounding.behrend_rounding_coeff_bounds; grok-dossier/lean-ci/proofs/GrokProp515.lean: GrokProp515.prop5_15_identity, GrokProp515.prop5_15_nearest_bound, GrokProp515.prop5_15_asymptotic_ratio, GrokProp515.prop5_15_exp_tendsto_one, GrokProp515.prop5_15_coeff_bracket` | Independently kernel-proved in Lean 4.33.1 + Mathlib in both `BehrendRounding.lean` and `GrokProp515.lean`: exact real identity, half-step bound, uniform epsilon threshold, explicit Behrend substitution `a = log 2` and `d*(N) = sqrt(2 log N / log 2)`, limit `g(d_N) - g(d*_N) → 0` and `exp(...) → 1`, and certified numerical enclosure `0.1020148 < (log 2)^(3/2)/(4 sqrt 2) < 0.1020149` (axioms `[propext, Classical.choice, Quot.sound]`). |
| P5.16 | Proposition 5.16, opposite regime $`N\le2k`$ | proved | `lean/OppositeRegime.lean: OppositeRegime.prop_5_16, OppositeRegime.refutes_op01_even; grok-dossier/lean-ci/proofs/GrokProp516.lean: GrokStmt.prop5_16; grok-dossier/lean-core/GrokFinite.lean: prop516_* (decide, k ≤ 5); lean/FiniteFrontier.lean: r_4_7, r_5_9 (decide)` | Independently kernel-proved for all k ≥ 3 and 1 ≤ N ≤ 2k in BOTH zero-Mathlib Lean 4.35.0 against Erdos142Patched.r (lean/OppositeRegime.lean, including refutes_op01_even for all even k ≥ 4) AND Lean 4.33.1 + Mathlib against FV142B.maxCard (GrokProp516.lean). Standard axioms only. |
| T5.17 | Theorem 5.17, saturation numbers $`s_3`$, $`s_4`$, $`s_5`$ | proved | `grok-dossier/lean-ci/proofs/GrokThm517.lean: GrokThm517.thm_5_17; grok-dossier/lean-ci/proofs/GrokSaturation.lean: GrokSaturation.thm5_17_a_asymptotic, GrokSaturation.thm5_17_b_k4; neon4-dossier/lean/Neon4Erdos142/SaturationAsymptotics.lean: Neon4Erdos142.thm_5_17; lean/SaturationEnergyGap.lean: SaturationEnergyGap.super_sqrt_saturation_all_k_ge_4; lean/PrimeBaseSaturation.lean: PrimeBaseSaturation.prime_k_plus_one_saturation, PrimeBaseSaturation.k5_base43_sub_four_fifths; lean/SaturationK4Exact.lean: SaturationK4Theory.universal_lower_ge_4, SaturationK4Exact.s4_exact_1_to_22` | Complete kernel proof across independent formalizations (`SaturationAsymptotics`, `GrokThm517`, `GrokSaturation`), extended by zero-Mathlib 5-kernel `SaturationEnergyGap` (`s_k(N)/√N → ∞` for `k ≥ 4`), `PrimeBaseSaturation` (`p=k+1` lifting & sub-`N^{4/5}` `s_5(43^t) ≤ 20^t`), and `SaturationK4Exact` (`N ≤ \|S\|^2` vs `2N ≤ 3\|S\|^2-\|S\|`, LeanLRAT exact `s_4(1..22)`, Zig `s_4(1..46)` + 30/30 LRAT). |
| T5.18 | Theorem 5.18, library bridge (`APFree` and `IsAPOfLength`) | proved | `neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean: oai_eq_fc_of_ge_two` | core Lean, five kernels (Neon C32) |
| P5.19 | Proposition 5.19, the unconstrained statement is a tautology | proved | `FormalAudit.tautology_exploit_unconstrained_asymptotic` |  |
| P5.20 | Proposition 5.20, false comment in the patched statement | proved | `neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean: nat_log2_truncation_not_harmless_for_relOne` |  |
| P5.21 | Proposition 5.21, Heisenberg versus abelian (order 64) & non-abelian atlases | partial | `lean/Order64AbelianComplete.lean: Order64AbelianComplete.all_eleven_order64_abelian_exact, Order64AbelianComplete.exact_Z64, Order64AbelianComplete.exact_Z8xZ8, Order64AbelianComplete.exact_Z4xZ16; lean/Order64_Z8xZ8_LRAT.lean: Order64Z8xZ8LRAT.exact_Z8xZ8; lean/Order64Abelian.lean: Order64Abelian.z2_doubling; lean/Order64AbelianExt.lean: Order64AbelianExt.seven_of_eleven_order64; lean/Order64LRAT.lean: Order64LRAT.exact_Z2xZ32; lean/Exponent4GroupBound.lean: Exponent4GroupBound.exact_Z4xZ4xZ4; lean/Z4RankObstruction.lean: Z4RankObstruction.z4Pow_sharp_dichotomy; lean/HeisenbergH5.lean: HeisenbergH5.h5_exact_42; lean/H5AffineCap.lean: H5AffineCap.h5_exact_42_of_pencil_refutation; lean/NonAbelianInfiniteAP4.lean: NonAbelianInfiniteAP4.dihedral_ap4_exact_all_n, NonAbelianInfiniteAP4.quaternion_ap4_exact_all_n; lean/Extraspecial3APEscape.lean: Extraspecial3APEscape.central_unique_square_escape; lean/NonAbelianOrder16Atlas.lean: NonAbelianOrder16Atlas.exact_alpha3_G_C4semiC4; lean/NonAbelianOrder32Splitting.lean: NonAbelianOrder32.nonabelian_Q32_beats_all7_abelian32_on_3ap; lean/Order64CommutatorStaircase.lean: Order64CommutatorStaircase.five_group_commutator_rigidity_staircase; lean/Order64Exponent4Classification.lean: Order64Exponent4Classification.centralN8_no_35_gap, Order64Exponent4Classification.all_102942_centralN8_complete_classification, Order64Exponent4Classification.commutator_rank_nonmonotonicity_paradox, Order64Exponent4Classification.twist2_exact_34_pure_algebraic` | Zero-Mathlib Lean 4.35.0 proves exact two-sided optima for **all 11/11** order-64 abelian groups (`Order64AbelianComplete` + `Order64_Z8xZ8_LRAT`), the **5-group Order-64 Commutator Rigidity Staircase** (`36,36,36,34,32`), AND the **complete 6-kernel zero-LRAT 16-orbit classification of ALL 102,942 valid central-$`N_8`$ exponent-4 order-64 groups** (`Order64Exponent4Classification` + `Order64OrbitTables`: 14 orbits at 36 incl. 4/4 rank-3 bounce refuting commutator-rank monotonicity; exactly 2 rank-2 orbits `#7` and `#11 ≅ Twist2` at 34; 35-gap impossibility; pure-algebraic `Twist2=34`), plus `Q_8 × Q_8 = 28`, `(Z/4)^n` dichotomy, `H_5 = 42`, infinite `D_{2n}/Q_{4n}/E_d^±`, and complete order-16/32 atlases. |
| P5.22 | Proposition 5.22, Maker–Breaker & Avoider–Enforcer $`k`$-AP games | proved | `lean/MakerBreaker3AP.lean: MakerBreaker3AP.maker_first_iff, MakerBreaker3AP.breaker_first_iff; lean/MakerBreaker4AP.lean: MakerBreaker4AP.maker_first_4ap_threshold, MakerBreaker4AP.breaker_first_4ap_threshold; lean/MakerBreaker5APFinal.lean: MakerBreaker5AP.maker_wins_5ap_ge_28; lean/ErdosSelfridgeKAP.lean: ErdosSelfridgeKAP.erdos_selfridge_breaker_wins; lean/MakerBreakerKAPMaster.lean: MakerBreakerKAPMaster.makerFirst_4AP_iff, MakerBreakerKAPMaster.breakerFirst_4AP_iff; lean/AvoiderEnforcerOscillation.lean: AvoiderEnforcerOscillation.enforcer_step2_monotonicity, AvoiderEnforcerOscillation.ae_k3_avoiderFirst_complete, AvoiderEnforcerOscillation.ae_k4_quadruple_parity_oscillation; lean/AvoiderEnforcerK4Unconditional.lean: AvoiderEnforcer.k4_N16_AF_enforcer, AvoiderEnforcer.ae_k4_allN_unconditional, AvoiderEnforcer.ae_k4_allN_avoider_unconditional` | Zero-Mathlib Lean 4.35.0 proves all-`N` Maker–Breaker thresholds for `k=3` (`5/10`), `k=4` (`13/17`, dual independent proofs + constructive Erdős–Selfridge), and `k=5` (`∀ N ≥ 28` in `MakerBreaker5APFinal`, dual C++20/Rust proving `M_MF(5)=28` & `31 ≤ M_BF(5) ≤ 36`), PLUS **100% UNCONDITIONAL all-`N` strict Avoider–Enforcer** for both `k=3` and `k=4` (`AvoiderEnforcerOscillation` + 8-shard reflection DAG `AvoiderEnforcerK4Unconditional.ae_k4_allN_unconditional` + 6-kernel `checkEnfDAGFrom_sound`: zero external hypotheses for EVERY `N : Nat` and both AF/EF!). |
| E12 | erratum E12, the integer $`27^{11}`$ | decide | `GrokFinite.erratum_E12` |  |
| E19 | erratum E19, $`r_4(7)=5`$ refutes the OP01 formula | proved | `lean/OppositeRegime.lean: OppositeRegime.refutes_op01_even; GrokFinite.erratum_E19` | General refutation $`r_k(2k-1)\ne 2k-2`$ for every even $`k\ge4`$ proved in zero-Mathlib Lean 4.35.0, extending the $`k=4`$ decide witness. |
| E24 | erratum E24, rounding direction of 109452849/230000000 | decide | `GrokFinite.erratum_E24` |  |
| E29 | erratum E29, rounding direction of 22829073/47500000 | decide | `GrokFinite.erratum_E29` |  |
| E13 | erratum E13, twin sets allow $`A=B`$ | not formalizable now | – | definitional wording in prose; nothing to check beyond the corrected definition |
| E14 | erratum E14, 11 values listed for 17 values of $`N`$ | not formalizable | – | bookkeeping error in a table |
| E21 | erratum E21, $`s_3(N)\le2\sqrt N`$ | proved | `grok-dossier/lean-ci/proofs/GrokThm517.lean: GrokThm517.sat3_le_two_sqrt; grok-dossier/lean-ci/proofs/GrokSaturation.lean: GrokSaturation.sat3_all_N_upper, GrokSaturation.erratum_E21; neon4-dossier/lean/Neon4Erdos142/SaturationAsymptotics.lean: Neon4Erdos142.erratum_E21_constant_two` | Independently kernel-proved for every `N ≥ 1` across zero-Mathlib Lean 4.35.0 (`Neon4Erdos142.erratum_E21_constant_two`, `s_3(N)^2 ≤ 4N`) and two Mathlib Lean 4.33.1 modules (`GrokThm517.sat3_le_two_sqrt` and `GrokSaturation.sat3_all_N_upper`, `s_3(N) ≤ 2 √N`, strengthening the older C18 `4 √N` statement). |
| E07 | erratum E07, a nonvanishing rounding penalty in the leading objective is excluded | proved | `BehrendRounding.nearest_loss_small` | Uniform for every real offset within one half of the continuous minimizer. |
| E10 | erratum E10, the EHPS constant | proved | `grok-dossier/lean-ci/proofs/GrokConstants.lean: GrokConstants.erratum_E10_separation, GrokConstants.strict_constant_chain, GrokConstants.base2_nat_conversion, GrokConstants.cBehrendNat_bracket` | Proved in Lean 4.33.1 + Mathlib (`GrokConstants.lean`, axioms `[propext, Classical.choice, Quot.sound]`): exact decimal separation `2.2190 < c555teryNat < 2.2191 < 2.2200 < cEHPSNat < 2.2201` (refuting `"EHPS 2.219"`), full strict ordering `Elsholtz–Roth < 555tery < Strjker < EHPS < Behrend`, and exact base-2 conversion `1.2011 < 1/√(ln 2) < 1.2012`. |
| EPROV | errata E01-E06, E08, E09, E11, E15-E18, E20, E22, E23, E25-E28, E30-E32 and P-1, P-3-P-6 (24 + 5 rows) | not formalizable | – | priority, citation, license, provenance or process statements, not mathematics |
| P-2 | paper erratum P-2, upper-bound decimals rounded down | decide | `GrokFinite.erratum_P2` | the five printed per-site bounds are ≥ the certified fractions; every printed bound is also re-checked by papers/suite/tools/check_numbers.py |
| P-7 | paper erratum P-7, limit bound from $`N=26`$ | decide | `GrokFinite.sa2_26` |  |
| B3.22L | $`\beta_4(22)\ge16/39`$ (32 sites in period 78) | decide | `Period78.modular, Period78.admissible, Period78.prefix_lower, Period78.lower` | Kernel arithmetic checks all 1,716 start and step pairs. Periodic lifting and the all-length prefix lower bound are proved. |
| B3.22U | $`\beta_4(22)=16/39`$ and $`39f_{4,22}(n)\le16n+236`$ | partial | `Cutoff22Block.cutoff22_affine_of_blocks, Period78.exact_of_upper, Period78.intercept_sharp` | C++ checkpoint enumeration and independent coordinate replay establish the all-word upper inequality. Lean proves the conditional density and sharpness. |
| B3.23L | $`\beta_4(26)\ge11/27`$ (11 sites in period 27) | proved | `Cutoff23Plateau.modular, Cutoff23Plateau.admissible, Cutoff23Plateau.prefix_lower, Cutoff23Plateau.cutoff27_prefix_iff` | The kernel checks 702 pairs of residues and steps. Every prefix avoids the cutoff-26 patterns and has at least the stated lower density. The first step-27 violation occurs at length 82. |
| B3.23U | $`\beta_4(D)=11/27`$ for $`23\le D\le26`$ | partial | `Cutoff23Plateau.affine, Cutoff23Plateau.exact_of_upper, Cutoff23Plateau.intercept_sharp, Cutoff23Plateau.drop_from_cutoff22` | A C++ coordinate checker supplies the cutoff-23 upper inequality. Lean verifies the conditional density, sharp additive constant 166 and drop of 1/351. |
| RKFIN | finite values of $`r_k(N)`$ | partial | `lean/MaxCardBitmask.lean: MaxCardBitmask.r3_table_0_to_44; lean/GrokMaxCardBitmaskExtTable.lean: GrokMaxCardBitmaskExtTable.r3_table_0_to_46; lean/MaxCardBitFast48.lean: MaxCardBitFast48.r3_table_0_to_48 (0 ≤ N ≤ 48); lean/GrokMaxCardBitFast49.lean: GrokMaxCardBitFast49.r3_49 (N = 49); lean/MaxCardHigherK.lean: MaxCardHigherK.r4_table_0_to_30 (0 ≤ N ≤ 30), MaxCardHigherK.r5_table_0_to_28 (0 ≤ N ≤ 28), MaxCardHigherK.r6_table_0_to_29 (0 ≤ N ≤ 29; 30..32 local-verified in MaxCardR6Ext); lean/LratSoundness.lean: LratSoundness.lrat_unsat_sound, LratSoundness.vdw_2_3_upper; lean/LeanLRAT.lean: LeanLRAT.lrat_unsat_sound, LeanLRAT.sinz_at_least_sound, LeanLRAT.interval_ap_cnf_sound, LeanLRAT.r_3_14_eq, LeanLRAT.r_3_20_eq, LeanLRAT.r_4_20_eq, LeanLRAT.r_5_20_eq; GrokFinite r3_1 … r3_12, r4_1 … r4_11, r5_1 … r5_11 (decide); larger N by cake_lpr (312/312) and Verified-LRAT suite (110/110)` | Zero-Mathlib Lean 4.35.0 proves exact tables inside default CI for `r_3(0..49)` (`MaxCardBitFast47/48`, `GrokMaxCardBitFast49`), `r_4(0..30)` (`MaxCardR4`), `r_5(0..28)` (`MaxCardR5`), and `r_6(0..29)` (`MaxCardR6`; `30..32` local-verified in `MaxCardR6Ext`) — 140 default-CI exact `(k,N)` values, all `leanchecker`-verified. Two independent zero-Mathlib Lean 4.35.0 LRAT SAT checkers (`lean/LratSoundness.lean` and O(1)-bitmask `lean/LeanLRAT.lean`, both `leanchecker`-verified) prove full LRAT soundness + Sinz/AP/group bridges and kernel-check live CaDiCaL LRAT proofs (22 exact interval equalities `r_3(14), r_3(20), r_4(10..20), r_5(12..20)` plus `W(2;3) ≤ 9`). Larger `N` use HOL4-verified `cake_lpr` (312/312), the 110-proof Verified-LRAT suite (`neon4-dossier/sat/`), and dual stdlib checkers (`lab/sat/drup.py`, `verify_rup.py`, `lrat_bridge.py`). |
| FC142 | Erdős \#142 itself (patched statement) | statement | `lean/ (patched statement; depends on sorryAx)` | the open problem |

Lean coverage of P1’s numbered statements and errata
(`grok-dossier/lean-coverage/COVERAGE.md`).

## 4.4 How to check without trusting any seat

1.  Re-run a verifier from Table 3 on a fresh clone; compare with
    “expected”.
2.  Recompute two or three values with a program you wrote yourself
    (Table 6 rows take seconds to minutes for $`N\le86`$; $`\beta_3(D)`$
    for $`D\le12`$ takes seconds).
3.  Read the certificate file directly: the Sherali–Adams duals are JSON
    lists of exact rationals.
4.  Compare Appendix A with the Git blobs at its build commit. Compare
    tagged artifacts with the release manifest at the tag.
5.  Read \[P5\] for every known residual error before relying on a
    number.

# 5 Auditing and cross-model review

## 5.1 Independent implementations

The strongest checks in the atlas are agreements between programs
written separately, in different languages, by different seats, reading
the same certificate or recomputing the same value. Table 4 lists the
main ones. “Agree” means exact agreement on every overlapping value.

Table 4: Independent re-implementations behind \[P1\]’s headline
results. Sources are the files named in \[P1, §§5–6\].

| result | implementation 1 | implementation 2 (and further) | overlap |
|----|----|----|----|
| $`\beta_3(D)`$, $`19\le D\le26`$ | Neon 4, two Rust solvers | Astra C++ replay; Grok strict-prefix replay | all values agree |
| $`\beta_3(D)`$, $`27\le D\le84`$ | Astra strict-prefix ($`27\text{--}51`$); Neon/Antigravity Rust + Go ($`52\text{--}64`$), C++20/BMI2 ASM + Safe Rust + Zig `ReleaseSafe` ($`65\text{--}84`$) | Grok replay to $`D=38`$; 5-kernel Lean proofs (`Cutoff52/65/69Plateau`) | agree across all overlapping cutoffs ($`39\text{--}51`$ single-seat Astra; $`52\text{--}84`$ multi-language) |
| $`\beta_k(D)`$, $`k\in\{4,5,6\}`$ | Neon/Antigravity Rust + Go + Zig + C++20/BMI2 ASM | Grok replay (`k_ladder.json`); Astra cutoff-22/23; 5-kernel Lean (`Cutoff27Plateau`, `Cutoff5_25`, `HigherCutoffsFrontier`, `RothEscapeCascade`) | agree on every overlapping cutoff ($`k=4\le 34`$, $`k=5\le 26`$, $`k=6\le 11`$) |
| second-round SA & Rook-Placement SA | Grok HiGHS duals ($`N=17\text{--}26`$); Neon/Antigravity `SA2CertsKernel` / `SA2FullCerts` | Neon reconstructing verifier; Eshkol verifier; two independent zero-Mathlib Lean proofs of exact $`\lim U_{\mathrm{full}}(N)/N=6/13`$ (`SA2ExactLimit` + 5-kernel `SA2ExactSixThirteenths`) + `RookFolnerSA` | every certificate and limit verified |
| first-round SA $`4N/7`$ & all-$`k`$ $`\mathrm{SA}_1`$ | Astra primal/dual pairs | Neon zero-Mathlib Lean (`SheraliAdams1`, `SAHierarchyExact`) | agree |
| top-coefficient rows, $`N=70\text{--}100`$ & $`N=104`$ | Grok C counter `apfree_count` ($`70\text{--}86`$); Neon OpenMP C++20 ($`70\text{--}100`$) | Zig `ReleaseSafe` (`lab/logconcavity_zig/lc_counter.zig`); Safe Rust (`lab/neon_frontier_chain/logconcavity_rust.rs`) | bit-for-bit agreement on all rows $`70\text{--}100`$ (closing OI24) and failure at $`N=104`$ |
| saturation values $`s_3`$, $`s_4`$ | Neon Rust + Zig ($`s_4(1\text{--}46)`$) | Grok MILP + Eshkol witness check (109 witnesses); 30/30 CaDiCaL LRAT + Lean `SaturationK4Exact` (`s_4(1\text{--}22)`) | exact agreement across all overlaps |
| order-64 abelian + commutator staircase & order-32 groups | Lean `Order64AbelianComplete` + `Order64CommutatorStaircase` + `NonAbelianOrder32Splitting` | 345/345 pure-RUP LRAT (`lab/order64_lrat/`), C++20/Zig/Safe Rust verifiers, Grok HiGHS, MCode/Astra | all 11/11 abelian, 5-group staircase ($`36,36,36,34,32`$), $`Q_8\times Q_8=28`$, and 51/51 order-32 groups agree |
| Maker–Breaker & Avoider–Enforcer games | Neon exact C++20/Rust/Zig solvers | Grok minimax/negamax (48/48); dual Lean proofs (`MakerBreaker3AP`, `MakerBreaker4AP`, `MakerBreakerKAPMaster`, `MakerBreaker5APFinal`, `AvoiderEnforcerOscillation`) | exact agreement across all overlaps |
| codex finite-range certificates | Codex `finite_range.py` | Opus cross-model audit | 24 of 24 |

## 5.2 Cross-model review

Seats review each other by re-running, by re-deriving and by reading.
The review history is in the registers (every correction is a row) and
in `CROSS_MODEL.md`, `docs/reviews/`, `seats/astra-claim-review.md` and
the Grok sweep files. Typical outcomes were: a priority claim withdrawn
because OEIS already held the data (E16); a decimal that rounded an
upper bound down (E24, E29); a false lead from an AI-generated
transcript (a nonvanishing penalty from rounding the leading Behrend
objective, ruled out by \[P1, Prop. 5.15\]); a stale label (Raghavan’s
$`1/6`$ marked “verified” in one table and “reported” in another,
decided “reported”, CP01).

## 5.3 What review by AI seats is worth

Two AI seats agreeing is weaker evidence than two human experts
agreeing. The seats share training data and habits, they read each
other’s files, and the code that checks the certificates was itself
written by AI (risk K1 of \[P1, §11\]). The atlas therefore gives weight
only to checks whose correctness does not depend on the seats: the Lean
kernel; exact rational or integer arithmetic on an explicit certificate;
and a value recomputed by a separately written program. Everything else,
including every paper proof labeled P, is unreviewed by a human, and the
repository says so wherever such a result is cited.

## 5.4 Audits of the repository itself

The Grok seat’s sweeps (rounds of v0.3.6, v0.3.7, v0.4.0 and v0.5.0)
re-checked the errata against the tree, the manifests against the bytes
and the declarations against the audit. The v0.4.0 round found, for
example, that eight evidence logs listed in a Grok manifest had never
been committed (GR201; restored, digests match), that six conflict rows
were counted twice by the register generator, and that eight ids
(C01–C08) name different things in `FINDINGS.tsv` and
`seats/CONFLICTS.tsv` (GR202).

The v0.5.0 round added a mechanical check of every printed decimal
against its fraction, including the rounding direction of interval ends
and upper bounds (`papers/suite/tools/check_numbers.py`; it found one
lower end printed rounded up, $`14/65`$ in Table 1 of \[P1\], now
fixed), a text linter for glyphs and notation
(`papers/suite/tools/lint_text.py`), and the Lean coverage table above.

# 6 Falsifiability

Every headline claim of \[P1\] is stated so that a finite observation
would refute it. Table 5 says which observation, and how to look for it.
A refutation should be reported as an issue; it becomes a register row
with class `error`, and the claim’s status becomes `refuted` (it is
never deleted).

Table 5: What would refute each claim of the \[P1\] claims ledger.
Numbers follow the ledger.

| \# | claim (short) | tag | refuted by | how to test |
|----|----|----|----|----|
| 1 | \#142 is open | R | a published asymptotic formula or order of magnitude for some $`k\ge3`$ | registry, arXiv |
| 2 | $`\beta_3(D)=8/27`$, $`19\le D\le26`$ | C | a legal periodic word of density $`>8/27`$ at some $`D\le26`$, or a failing certificate step | run a solver; re-run Neon’s verifier |
| 3 | exact $`\beta_3`$, $`27\le D\le84`$ ($`52\text{--}64`$ at $`14/65`$, $`65\text{--}68`$ at $`14/69`$, $`69\text{--}84`$ at $`1/5`$; intercepts $`466, 530, 39`$) | K + C | a witness above the stated value, an invalid checkpoint, or a legal word exceeding $`M_D`$ | `verify.py`; `lab/cutoff52-64/`; tri-verified ASM/Rust/Zig + `lean/Cutoff52Plateau.lean`, `lean/Cutoff65Plateau.lean`, `lean/Cutoff69Plateau.lean` |
| 4 | exact $`\beta_4(D)`$ through $`D=34`$ ($`2/5`$ at $`27\text{--}34`$, sharp intercept 32), $`5/9\le\beta_5(25\text{--}26)\le 3/5`$, and exact $`\beta_6(5\text{--}10)`$ + cyclic ceiling $`\le 2/3`$ + $`\beta_6(11)\in[13/20,15/23]`$ | K + C | a forbidden progression in a maximizing word, an invalid checkpoint, or an admissible word exceeding the certified score cap | [Cutoff 27–34](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff27-34/README.md) · [Cutoff 5-term 25–26](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/cutoff5-25/README.md) · [Six-term frontier](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/zig_dflow_frontier/README.md) · [Frontier-chain lab](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/lab/neon_frontier_chain/README.md) |
| 5 | sandwich | P + K | any $`D`$, $`n`$, $`m`$ violating either inequality | it holds at all 84 tabulated three-term cutoffs; a counterexample would be a computation |
| 6 | finite certificate inequality, exact at 29 values | P + C | an $`n`$ with $`r_3(n)>\lfloor(pn+M_D)/q\rfloor`$ | compare with OEIS A003002 |
| 7 | no power law | P | a proof that $`\beta_3(D)\asymp D^{-\alpha}`$ | — (follows from published bounds) |
| 8 | $`r_3/r_m\to0`$ for $`m\ge65`$ | P (conditional) | an error in Raghavan’s Theorem 1.4 removes $`m\ge65`$ (then $`m\ge513`$, $`m\ge4097`$ remain) | follow the cited bounds |
| 9 | $`\mathrm{SA}_1(N)=4N/7`$, $`N\ge11`$ | K + C | a feasible point of value $`>4N/7`$, or a failing dual | `lean/SheraliAdams1.lean`; Astra’s checker; LP solve |
| 10 | first PSD separation at $`N=15`$ | K + C + P | an exact PSD solution equal to the LP at $`N=15`$, or a separation at $`N\le14`$ | `lean/PSDSeparation.lean`; `lab/astra_psd_onset/` |
| 11 | $`U(N)<N/2`$ if and only if $`N\ge17`$; **exact $`\lim U(N)/N = 6/13`$** (dual Lean `SA2ExactLimit` + `SA2ExactSixThirteenths`); Rook-Placement SA ($`21/34`$, $`52/73`$, $`\mathrm{SA}_3\in[8/21, 8/19]<6/13`$); all-round $`\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N`$ | K + C + P | a certificate failing exact re-verification, or a Lean kernel error on `SA2ExactLimit` / `SA2ExactSixThirteenths` / `RookFolnerSA` / `SA2CertsKernel` / `SA2FullCerts` | `verify_sa_round2_certs.py`; 5/6-kernel Lean audit |
| 12 | $`L_2(17)<17/2`$; strict $`L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})`$; $`L_2(H_3(N))\ge N^{2/3}/2`$ & cyclic $`p=41`$ gap | K + C | a rational Gram matrix failing exact PSD check, or a Lean kernel error on `Lasserre2Cert` / `Lasserre3CyclicSOS` / `lab/neon_spectral_sos/` | `lab/astra_lasserre2/check.py`, `lab/lasserre3_agl/`, 5-kernel Lean audit |
| 13 | ripple identity | P + K | an algebra error in the two-line identity | read it; `BehrendRounding.lean`, `GrokProp515.lean` |
| 14 | $`s_3(N)=\Theta(\sqrt{N})`$, universal $`k`$-independent $`k\ge 4`$ energy barrier (constant 16), $`s_k((k+1)^t)\le(k-1)^t`$ ($`k+1`$ prime), sub-$`N^{4/5}`$ $`s_5(43^t)\le 20^t`$, & exact $`s_4(1\text{--}46)`$ (Lean + 30/30 LRAT) | K + C | the Lean build fails, an extra axiom appears, or a base-43 / $`s_4`$ witness violates maximality/AP-freeness | CI Lean job (`SaturationEnergyGap`, `PrimeBaseSaturation`, `SaturationK4Exact`) |
| 15 | library bridge; tautology | K | as for 14 | CI Lean job |
| 16 | log-concavity fails at $`N\in\{58,59,63,64,65,74,104\}`$ and passes for all other $`N\le100`$ | C | an independent counter disagreeing on any row | triple/quadruple check across C++20, Zig (`lab/logconcavity_zig/`), Rust (`lab/neon_frontier_chain/`) |
| 17 | **all 11/11 order-64 abelian optima** + **5-group Order-64 Commutator Rigidity Staircase** (`36,36,36,34,32`, $`Q_8\times Q_8=28`$) + 345 pure-RUP LRAT, infinite $`(\mathbb{Z}/4\mathbb{Z})^n`$ / $`D_{2n}`$ / $`Q_{4n}`$ laws, $`\alpha_4(H_5)=42`$, and **51-group order-32 non-abelian atlas** ($`Q_{32}=8<9`$) | K + C | a 4-AP-free set above any stated cap, a failing LRAT step, or a Lean kernel error on `Order64AbelianComplete`/`Order64CommutatorStaircase`/`Z4RankObstruction`/`HeisenbergH5`/`NonAbelianInfiniteAP4`/`NonAbelianOrder32Splitting` | `lab/order64_lrat/`, `lab/nonabelian_atlas/`, `lab/heisenberg_h5/`, 5/6-kernel Lean audit |
| 18 | Maker–Breaker thresholds ($`k=3,4`$ dual all-$`N`$ Lean, $`k=5`$ exact $`M_{\mathrm{MF}}(5)=28`$ & $`31\le M_{\mathrm{BF}}(5)\le37`$) & complete Avoider–Enforcer parity oscillations ($`k=3`$ all-$`N`$, $`k=4`$ quadruple $`10\text{--}15`$ (AF)) | K + C | a winning Breaker strategy at $`N=5,13,28`$ (MF) or $`10,17,37`$ (BF), a Maker win at $`N=27`$ (MF) or $`30`$ (BF), or an Avoider/Enforcer counter-strategy | `MakerBreaker3AP`, `MakerBreaker4AP`, `MakerBreakerKAPMaster`, `MakerBreaker5APFinal`, `AvoiderEnforcerOscillation`, `lab/neon_spectral_sos/`, dual C++20/Rust/Zig |

Novelty statements are falsifiable too: a single earlier publication of
a value marked “new as far as we can tell” refutes the novelty (not the
value). This has happened six times (E01–E05, E16).

# 7 Reproducibility, checksums and authentication

## 7.1 Reproducing

- **One command.** `just reproduce` runs
  `tables standard lab test verify halves crosscheck pack manifest`.
  Without `just`: `python scripts/gen_tables.py`,
  `python scripts/make_standard_docs.py`,
  `python -m unittest discover -s lab/tests`, then Table 3.
- **Pinned environment.** Python 3.12 (`.python-version`);
  `requirements.txt` pins with `==` and `requirements.lock` carries
  hashes (`pip install --require-hashes -r requirements.lock`); Lean
  toolchains are pinned by `lean-toolchain` files and
  `lake-manifest.json`; CI images are pinned (§3). The lab core uses the
  Python standard library only.
- **The papers.** `python papers/suite/build.py` rebuilds all five
  papers, tables and figures using Pandoc, Graphviz, the Python
  dependencies in `papers/suite/requirements.txt` and either Tectonic or
  XeLaTeX with BibTeX.
- **External verification tools.** Replaying the Eshkol and Moonlab
  checks requires their toolchains. Replaying the 312 verified SAT
  proofs requires `cake_lpr`. The per-proof receipts are in
  `grok-dossier/lab/verified_sat/results.jsonl` (Table 3). SDP solver
  trajectories can vary across runs. The committed rational dual for
  Grok’s $`N=26`$ run can be checked exactly using the standard-library
  verifier in Table 3.

## 7.2 Checksums

Two audit findings concern the replay itself. In the finite SAT driver a
saved success belongs to one case, its formula and proof digests, and
the checker binaries that processed it (ASTSATROW). A historical empty
list of DRUP proof steps is serialized as one line feed. An earlier
driver emitted zero bytes for $`k=3`$ and $`N=4`$, which stopped the
replay at the digest check. The corrected driver recovered the archived
formula, DRUP and LRAT digests for all 16 cases with no DRUP steps and
four further controls. The CakeML checker accepted all 20 LRAT proofs.
The separate archive check compares the identities and recorded verdicts
of 312 receipts. [Replay driver and
receipts](https://github.com/0thernes/erdos-142-atlas/tree/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/grok-dossier/lab/verified_sat)

The historical errata script counted occurrences of the correct decimal
for $`27^{11}`$ as replacements and used a finding’s next-action field
as its status (ASTERR27). The corrected script preserves the value
$`5{,}559{,}060{,}566{,}555{,}523`$ and addresses the named fields.
Applying the script twice to a copy provides a check that the second
application makes no further edits. [Errata
replay](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/scripts/apply_errata_2026-12-01.py)

Table 6 counts digest entries at the research-input revision on the
title page. Comment lines are excluded. Run
`python scripts/make_manifest.py --check` in the release checkout to
compare both outer manifests with Git blobs. For an inner manifest, run
`sha256sum -c MANIFEST.sha256` from its directory in a checkout with LF
line endings.

| file | scope | entries | written by |
|----|----|---:|----|
| `MANIFEST.sha256` | tracked Git blobs except the two outer manifests | 3,741 | `scripts/make_manifest.py` |
| `RELEASE_MANIFEST.sha256` | the release tree | 3,741 | `scripts/make_manifest.py` |
| `data/MANIFEST.sha256` | generated tables and data | 32 | `scripts/make_standard_docs.py` |
| `grok-dossier/MANIFEST.sha256` | Grok dossier files | 21 | Grok seat |
| `grok-dossier/lab/MANIFEST.sha256` | Grok lab files and logs | 30 | Grok seat |

The artifact appendices of P1, P2, P4 and P5 identify their source
commit. Release finalization can update the root manifests after those
appendices have been assembled.

## 7.3 Authentication and provenance

- **Commits.** Every commit is on `main`, authored as
  `0thernes <0_0@0thernes.art>`; the audit’s identity check (A23)
  passes. Seat provenance is recorded per artifact and per commit
  message, not by Git identity.
- **Tags.** Releases are annotated tags (`v0.3.5` … `v0.24.0`) with
  GitHub Releases whose notes are taken from `CHANGELOG.md`. **The tags
  are not cryptographically signed.** Signing needs the owner’s own key
  (owner action AX09); no agent creates or uses signing credentials.
- **Build provenance.** On a published release, the CI job
  `release hashes and attestation` writes `SHA256SUMS` for the papers in
  `papers/suite/` and the Astra edition in `white-paper/`, attests it
  with GitHub’s build-provenance action (Sigstore-backed) and verifies
  the attestation with `gh attestation verify`. The attestation proves
  that GitHub Actions produced that checksum file from that commit; it
  does not prove the mathematics.
- **Archival identifiers.** No DOI, Zenodo deposit, Software Heritage
  identifier or trusted timestamp exists yet; all four need the owner
  (AX01–AX04). `.zenodo.json` and `CITATION.cff` carry the metadata,
  license (Apache-2.0) and the owner’s ORCID.
- **License.** The repository is Apache-2.0 (`LICENSE`, `NOTICE`,
  `REUSE.toml`); OEIS data stay CC BY-SA 4.0 and other third-party
  material keeps its own terms.

# 8 Threats to validity

1.  **Construct validity.** The bounded-difference density, the
    relaxation values and the finite tables are proxies. They bound or
    illustrate $`r_3`$; none of them measures the asymptotic that Erdős
    asked for. \[P1, Thm 5.3\] is the only bridge from the $`D`$-flow to
    $`r_3`$, and it is qualitative.
2.  **Internal validity (formal).** A kernel-checked theorem is only as
    good as its statement. The original formal statement of \#142 was
    vacuous (the answer can be taken to be $`r_k`$ itself, \[P1, Prop.
    5.19\]); the patched statement contains a false comment (\[P1, Prop.
    5.20\]). Formal results are therefore cited with their exact Lean
    names.
3.  **Internal validity (computational).** Every verifier was written by
    an AI seat. A bug shared by a generator and its verifier would pass.
    The mitigations are separately written verifiers (Table 4), exact
    arithmetic, and certificates simple enough to read.
4.  **Common-mode AI error.** The seats may share misconceptions. The
    clearest example is a lead copied from an AI-generated search
    transcript into several atlas files (a nonvanishing penalty from
    rounding the leading Behrend objective). Proposition 5.15 rules out
    that mechanism by an explicit identity.
5.  **External validity.** Patterns in finite data ($`N\le104`$,
    $`N\le211`$, $`D\le84`$) are reported as observations and never as
    conjectures with evidential weight.
6.  **Novelty and selection.** Priority is checked against arXiv, OEIS,
    Crossref and the registry, not against MathSciNet or zbMATH. Every
    certified value is reported, not a chosen subset, and refuted leads
    are reported too.
7.  **Unrefereed inputs.** Raghavan’s $`1/6`$ (Raghavan 2026),
    Bloom–Sisask’s $`1/9`$ (Bloom and Sisask 2023) and the Elsholtz–Roth
    lower-bound constant (Elsholtz and Roth 2026) are preprints; results
    conditional on them say so, and the refereed baseline is Kelley–Meka
    (Kelley and Meka 2023).
8.  **Process.** The registers are edited by several agents
    concurrently; a missing regeneration once broke CI (E17), and
    generated files can drift from their inputs (for example the data
    manifest, 17 of whose 24 digests were stale at v0.3.7, OI33). The
    fixed-point checks catch drift in the four main tables only.
9.  **Shared machine.** The agents share one compute box; an
    out-of-memory kill once ended a job (GR179). Jobs now run under a
    memory limit (OI18).

# 9 Disclosure of AI use

- **Who did the work.** The research, code, certificates, proofs and
  text in the atlas were produced by AI systems working as seats, as
  declared by the owner in `README.md` and `AGENTS.md`. Each artifact
  records which seat produced it; the series papers were drafted by the
  Grok seat.
- **What the human did.** Alexander S. Donahue chose the problem and the
  directions, administers the repository, provides compute, and makes
  every owner decision (license, releases, publication, contact with
  outside authors). In CRediT terms: Conceptualization, Project
  administration, Resources, Supervision. He has not performed
  Validation or Formal analysis of the mathematics, and nothing here
  claims he did.
- **Authorship.** No AI system is listed as an author, following COPE
  and arXiv policy. Submission anywhere requires a human mathematician
  to read the work first (dilemma D3 of \[P1, §11\]).
- **What was checked mechanically.** Lean statements by the kernel;
  certificates by exact arithmetic in independent programs; reference
  identifiers by Crossref and arXiv lookups; register consistency by the
  fixed-point checks.
- **What was not checked by anyone independent of the AI seats.** Every
  paper proof (tag P), every prose statement, and every novelty
  judgment.
- **Prompts and logs.** Working logs are in `seats/`,
  `opus-dossier/cross_model_audit/logs/`,
  `grok-dossier/tsotchke-lab/results/`, `grok-dossier/lab/` and the
  commit history.
- **Outside contact.** A courtesy note to the author of an unrefereed
  preprint the atlas relies on was drafted and not sent (AX07); no agent
  sends mail or posts.

# 10 Conclusion

The atlas’s claims are as trustworthy as their weakest check. For the
results that matter most in \[P1\] (the exact $`\beta_3`$ ladder, the
relaxation thresholds, the Lean statements, the top-coefficient table)
that check is a machine-checkable certificate or a kernel proof,
re-checked by a program written separately from the one that produced
it; that is what “certified” means in this series. For the paper proofs
and every novelty judgment the check is an AI seat’s reading, and that
is not enough to publish. The process is designed so that a reader can
verify the first kind without trusting the seats, and can find, in
\[P5\], every known reason to doubt the second.

# References

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-bloomsisask2023b" class="csl-entry">

Bloom, Thomas F., and Olof Sisask. 2023. “An Improvement to the
Kelley–Meka Bounds on Three-Term Arithmetic Progressions.”

</div>

<div id="ref-elsholtzroth2026" class="csl-entry">

Elsholtz, Christian, and Arnd Roth. 2026. “A Tower of Reducible Sets and
New Lower Bounds for Three-Term Progression-Free Sets in
$`\mathbb{F}_p^n`$ and in the Integers.”

</div>

<div id="ref-kelleymeka2023" class="csl-entry">

Kelley, Zander, and Raghu Meka. 2023. “Strong Bounds for
3-Progressions.” In *2023 IEEE 64th Annual Symposium on Foundations of
Computer Science (FOCS)*, 933–73.
<https://doi.org/10.1109/FOCS57990.2023.00059>.

</div>

<div id="ref-lasserre2001" class="csl-entry">

Lasserre, Jean B. 2001. “Global Optimization with Polynomials and the
Problem of Moments.” *SIAM Journal on Optimization* 11: 796–817.
<https://doi.org/10.1137/S1052623400366802>.

</div>

<div id="ref-raffzeilberger2009" class="csl-entry">

Raff, Paul, and Doron Zeilberger. 2009. “Finite Analogs of Szemerédi’s
Theorem.”

</div>

<div id="ref-raghavan2026" class="csl-entry">

Raghavan, Rushil. 2026. “Improved Bounds for 3-Progressions.”

</div>

<div id="ref-sheraliadams1990" class="csl-entry">

Sherali, Hanif D., and Warren P. Adams. 1990. “A Hierarchy of
Relaxations Between the Continuous and Convex Hull Representations for
Zero-One Programming Problems.” *SIAM Journal on Discrete Mathematics*
3: 411–30. <https://doi.org/10.1137/0403036>.

</div>

</div>

# Appendix A. Artifact digests

These SHA-256 values identify Git blob bytes at source commit
`1cff550431a9232aa400c4fa75fb1f9cbbd16e93`. The source commit identifies
the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `6514ce462e77177b7cbb22d67d32ff42bf8af371efe51e324728ce73f522ca30`
- `BOUND_ZOO.csv`  
  `41287279a456ee74cd0945dcb7e726e4f49ce19a26f36627958ac5093f1e0475`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `6768bd45b60848ca0e7f07b7c4729cb12cdf2efbf105d2be31bfcdc5ea70a54c`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `ab88db45c2419cea95328f9e34751dbad234181537dca3c850d9cef79bd44402`

**Manifests.**

- `MANIFEST.sha256`  
  `439dad98c9926b83feefd227f19597dfd6a5788038c080b33b1b6aa948d4c662`
- `RELEASE_MANIFEST.sha256`  
  `03aaa39b7d8ef034f06a35067ae244f9777762d97e579e766f8d288e84f1536f`
- `data/MANIFEST.sha256`  
  `8bea65dff0b8fe848aebe212f505a84a796be66f5af206b8a64b9449d905d27f`
- `grok-dossier/MANIFEST.sha256`  
  `7552bbf67a9f03548090942c42441d7d67587a8d8c3de5e732d55e9072de9121`
- `grok-dossier/lab/MANIFEST.sha256`  
  `4be0a840c19c030263142707138d405088ede22db31ac2060589b7bc3fbf09c1`

**Verifiers.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `9c0614d94c410afaae5cd3f78fd1d8793ca8378ac0dca560d9e0ba4ff8b4b282`
- `grok-dossier/beta_ladder/verify.py`  
  `d5029d8aadbbce730227986974c1f347a62315a3d01c79bc15dfe96f7053baff`
- `grok-dossier/beta_ladder/verify_k.py`  
  `1b53e1427adad96a05bfa172b7028172bc4ba93ec8c3e7ca2c21cf61f0aa9397`
- `scripts/lean_sorry_fence_audit.py`  
  `23df72e985fa92d56752caf0fd99f027589b97b1efd2d97565b13b1ec4d6ddd1`
- `scripts/novelty_gate.py`  
  `573830d928c69fa8114aed1c08ca5e48c2acd805ae1dd023904a7b2cd316e21c`
- `evals/citation_integrity.py`  
  `2da7fd997c7fa4f7a28ddde40fc1a28ba886a41ddd9d99a7d55287adb77befe0`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `5608dfc5d90ebd2cd2480b005c80496149071ccd5585e6d9943342d1661585a3`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `32c8816ed391574fa8f433235317a640093ea8ad2277578c53cd71b14e111225`
- `.github/workflows/ci.yml`  
  `77bb370f286ba5dcfc588ce8fdbdb5d08433b88c11cf3cbdf569524b7f7dc43d`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`,
`Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with
`python papers/suite/build.py`.
