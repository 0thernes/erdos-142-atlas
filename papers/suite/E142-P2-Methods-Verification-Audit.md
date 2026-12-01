# Methods, Verification and Audit Dossier for the Erdős #142 Atlas: How Every Claim Was Produced, Checked, Cross-Reviewed, and Could Be Refuted

*Erdős #142 Atlas paper series, P2 (atlas release v0.6.0)*

Alexander S. Donahue (0thernes), maintainer  
Independent researcher (no institution); ORCID 0009-0006-8168-9648  
Drafted by the Grok seat (an AI system) of the multi-seat Erdős #142 atlas  
Not peer-reviewed; no human mathematician has checked the arguments it describes  
Licence: Apache-2.0 (repository); OEIS data CC BY-SA 4.0

1 December 2026 (US Pacific, UTC−8)

## Abstract

**In brief.** This paper explains how every result in the series was produced and checked: which programs computed it, which independent program or proof assistant re-checked it, what would refute it, and how a reader can reproduce or authenticate the files. It contains no new mathematics.

This paper documents the process behind the Erdős #142 atlas (`0thernes/erdos-142-atlas`, release v0.6.0, build commit `152e60e1c89e9947953fe10d7a226323757162a2`) so that a reader can decide how far to trust each result reported in the main white paper [P1] without trusting any of the AI systems that produced it. It defines the evidential vocabulary precisely; in particular, **"certified" means that a machine-checkable certificate exists in the repository and an independent program re-checks it in exact arithmetic, or that the Lean kernel accepts a proof. It never means human peer review, which no result in the atlas has had.** It then describes the research process (seats, registers, merge and deduplication), the test and continuous-integration ladder, the certificate formats and the exact commands that re-check them, the cross-model and independent-implementation reviews, a falsification table that states for every headline claim what observation would refute it, the reproducibility and authentication chain (file manifests, release tags, build-provenance attestation), the threats to validity, and a full disclosure of AI use. Counts quoted from the registers are generated from the repository at build time (`papers/suite/generated/facts.json`).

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

| P1 tag | register label          | meaning                                                                                                                                              | what checks it                                                                      |
|--------|-------------------------|------------------------------------------------------------------------------------------------------------------------------------------------------|-------------------------------------------------------------------------------------|
| K      | proof-checked           | a Lean 4 proof accepted by the kernel; axioms limited to the standard three (`propext`, `Classical.choice`, `Quot.sound`)                            | Lean kernel; `scripts/lean_sorry_fence_audit.py`; CI job `lean 4.35.0 kernel audit` |
| C      | computer-assisted       | an exact certificate (rational dual, periodic witness, potential function, DRAT/DRUP proof) re-checked by an independent program in exact arithmetic | the verifier commands in Table 3                                                    |
| P      | derived                 | a paper proof written out in \[P1\] or in a cited source                                                                                             | a human reader (none yet)                                                           |
| R      | reported                | stated in an external source and not re-derived here                                                                                                 | the source; the reference check                                                     |
| N      | (observed)              | a floating-point or exploratory computation, not a certificate                                                                                       | nothing; it carries no evidence weight                                              |
| X      | conjecture, speculation | open                                                                                                                                                 | —                                                                                   |
| —      | verified                | a fact checked against a primary source (a paper, OEIS, a registry page) by a seat                                                                   | the cited source                                                                    |
| —      | paper-only, unverified  | asserted in a source whose argument nobody here has checked                                                                                          | —                                                                                   |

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
changes licences, accounts or publication. The owner declares the seats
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

- `FINDINGS.tsv`: 556 rows, each with an id, one of ten classes, a zone,
  the finding, evidence, next step, a status and a label. It is
  generated from `scripts/gen_tables.py` and the seat TSV files, and CI
  checks that regenerating it changes nothing (the “register fixed
  point”).
- `BOUND_ZOO.csv` (126 rows: every bound with author, type, shape, label
  and source), `ZONES.csv` (80 lenses) and `PORTALS.csv` (88 adjacent
  problems).
- `seats/CONFLICTS.tsv` and `seats/grok-google-ai-conflicts.tsv`: 53
  distinct conflicts between claims, each with both sides kept.
- `grok-dossier/errata_status.tsv`, `open_issues_sweep.tsv`,
  `alex_only.tsv`, `resolutions.tsv`: the errata, the sweep items, the
  owner-only actions and the decisions, compiled into
  `grok-dossier/OPEN_ISSUES_REGISTER.md` and analysed in \[P5\].
- `seats/grok-results-ledger.tsv`: the Grok seat’s 53 result rows (ids
  renamed GL01–GL06 at v0.4.0 to avoid a collision with Astra’s RV rows,
  OI16).

\[P4\] gives the entity model of these registers and charts of their
contents.

## 2.3 Merge and deduplication

`lab/dedupe.py` ingests the registers, normalises each claim into a node
(stratum, quantifiers, regime, fingerprint hash), merges duplicates only
when they agree on witness and validity range, and records cycles and
schema violations. At this build it read 600 claims, merged 0, retained
1 conflict and 1 corecursive cycle, and reported 0 schema violations
(the Fable/Opus rows that put a label in the class column, register row
GR83). Because merging requires agreement on witness and range, two
claims with the same number but different constraint families are kept
apart (the 54/202 lattice test in `PREREGISTRATION.md`).

## 2.4 Pre-registration

`PREREGISTRATION.md` states, before the computations, what the
computational programs may claim and what would refute them (for example
“the D-flow is non-increasing in D; refuted by a computed
$\beta_k(D)>\beta_k(D+1)$”). The falsification table of §6 extends this
to every headline claim of \[P1\].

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

| rung                          | what it checks                                                                                                                                                                                                                                                                                                                                                              | where                                                                                                    |
|-------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------|
| 1\. Register fixed point      | regenerating `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` from their generators changes no byte                                                                                                                                                                                                                                                              | CI `lab`: `python scripts/gen_tables.py && git diff --exit-code -- …`                                    |
| 2\. Unit and regression tests | 50 tests in `lab/tests/` (schema whitelists, golden tables, negative paths, digest regeneration, manifest content)                                                                                                                                                                                                                                                          | `python -m unittest discover -s lab/tests` (CI `lab`, and on Ubuntu, Windows, macOS in `cross-platform`) |
| 3\. Lab re-run                | the canonical lab regenerates `lab/out/` and the claim graph                                                                                                                                                                                                                                                                                                                | CI `lab`: `python lab/analysis.py`, `python -B lab/dedupe.py`                                            |
| 4\. Certificate verifiers     | prior certificates, cutoff-28 enumeration, all-length linear relaxation, half-extension, sparse-difference certificates, both sets of second-round Sherali–Adams certificates (zero-float, `--require-below-half`)                                                                                                                                                          | CI `lab`, one step each; Table 3                                                                         |
| 5\. Lean                      | Kernel replay, axiom checks and a falsified test case. The source audit counts 613 theorem and lemma declarations across 66 proved-tier files, with 0 explicit `sorry` sites. The 7 designated open or draft files contain 18 such sites. Since v0.5.0, 70 further finite facts are checked by `decide +kernel` in core Lean with a tamper test (`grok-dossier/lean-core`). | CI `lean 4.35.0 kernel audit`, `scripts/lean_sorry_fence_audit.py`, optional `grok-lean-mathlib.yml`     |
| 6\. Integrity evals           | every registered arXiv/DOI identifier resolves with a title; no uncited novelty wording                                                                                                                                                                                                                                                                                     | `evals/citation_integrity.py`; `scripts/novelty_gate.py`, `scripts/novelty_check.py`; CI `novelty-gate`  |
| 7\. Independent cross-check   | the MCode seat’s independent probe                                                                                                                                                                                                                                                                                                                                          | CI `lab` step “Independent cross-check (MCode seat)”                                                     |
| 8\. Build Standard audit      | 90 items of the maintainer’s Build Standard v1.2.0                                                                                                                                                                                                                                                                                                                          | `bash scripts/audit-repo.sh` or `pwsh scripts/Audit-Repo.ps1`; CI step (report only)                     |
| 9\. Manifests                 | SHA-256 of each tracked Git blob except the two outer manifests                                                                                                                                                                                                                                                                                                             | `sha256sum -c MANIFEST.sha256` and the per-directory manifests (§7)                                      |
| 10\. Release attestation      | GitHub build-provenance attestation of `SHA256SUMS` for the papers and the Astra edition                                                                                                                                                                                                                                                                                    | CI `release hashes and attestation`, on a published release                                              |

Since v0.4.0 every CI runner image is pinned (`ubuntu-24.04`,
`windows-2025`, `macos-15`) so that a silent image upgrade cannot change
outputs (OI19). The Build Standard audit at this release passes 69
items, with no partial and no failing item and 21 not applicable
(`docs/BUILD_STANDARD_COMPLIANCE.md`); the gold-standard checklist of
the white-paper playbook is scored item by item in
`docs/GROK_COMPLIANCE_REPORT.md`.

## 3.2 What the tests do not cover

The tests check the registers, the lab and the certificates. They do not
check prose: a sentence in a seat’s Markdown file can be wrong while
every test passes, which is exactly how the residual errata of \[P5,
§3\] survived. They do not check that a formal statement means what its
English gloss says (the vacuity of the original \#142 formal statement,
\[P1, Prop. 5.19\], was found by reading, not by testing).

# 4 Certificates and how to check them

## 4.1 Formats

- **Periodic witnesses** (lower bounds for $\beta_k(D)$): a word of
  period $p$, checked for legality and density by any program.
- **Potential and strict-prefix certificates** (upper bounds for
  $\beta_k(D)$): a finite set of histories with maximal score $M_D$ for
  a rational target $p/q$; \[P1, Lemma 5.2\] (after Raff–Zeilberger
  (Raff and Zeilberger 2009) for small $D$) turns them into
  $\beta_3(D)\le p/q$ and \[P1, Thm 5.4\] into
  $r_3(n)\le\lfloor(pn+M_D)/q\rfloor$.
- **Rational LP duals** (Sherali–Adams values (Sherali and Adams 1990)):
  an exact rational dual vector whose objective bounds the relaxation;
  the verifier rebuilds the constraint matrix itself and checks
  feasibility and objective in rational arithmetic, with no floating
  point.
- **SDP rationalisations** (Lasserre (Lasserre 2001) and PSD bounds): a
  rational matrix whose positive semidefiniteness is checked exactly
  (Cholesky in rationals); the solver run that produced it is not
  bit-for-bit reproducible, the check is.
- **DRAT/DRUP proofs** (finite $r_k$ values): checked by `drat-trim`
  and, since v0.5.0, by the verified chain DRUP → LRAT (`drat-trim -L`)
  → `cake_lpr` (CakeML, verified in HOL4): 312 of 312 `s VERIFIED UNSAT`
  (GR206, `grok-dossier/lab/verified_sat/`). The CNF encoder is still
  unverified (former gap B3 of \[P1, §11\]).
- **Lean proofs**: checked by the Lean 4 kernel, with axiom lists
  printed and a tamper test that must fail.

## 4.2 Commands

Table 3: Verifier commands, run from the repository root. CI runs the
Sherali–Adams, Lean, fence-audit, encoding and $\beta_3$-ladder checks
on every push; the others were last run on the box on 30 November (US
Pacific) or 1 December 2026 (Manila). “Expected” is what a correct
checkout prints.

| claim in \[P1\]                           | command                                                                                                                                                                                                                                                                                                                         | expected                                                                                                                                                                                                                                                         |
|-------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| second-round SA certificates (Table 5)    | `python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json`                                                                                                                                                                                        | `VERIFIED` for every file                                                                                                                                                                                                                                        |
| $\beta_3$ ladder, $D\le38$ (Table 1)      | `python -B grok-dossier/beta_ladder/verify.py`                                                                                                                                                                                                                                                                                  | agrees with `ladder.json`                                                                                                                                                                                                                                        |
| $\beta_k$, $k\ge4$ (Table 2)              | `python -B grok-dossier/beta_ladder/verify_k.py`                                                                                                                                                                                                                                                                                | agrees with `k_ladder.json`                                                                                                                                                                                                                                      |
| cutoffs 39–51                             | `lab/astra_prefix_crosscheck/check.cpp`, `layers39.cpp` (README there)                                                                                                                                                                                                                                                          | `cutoff39.tsv`, `receipt.tsv`                                                                                                                                                                                                                                    |
| finite $r_k$ proofs                       | `just verify` (Codex `finite_range.py verify`, `constraint_cores.py verify`)                                                                                                                                                                                                                                                    | pass                                                                                                                                                                                                                                                             |
| 312 SAT proofs                            | Astra’s replay (`docs/research/SCIENTIFIC_REVIEW.md`); `python grok-dossier/lab/verified_sat/lrat_replay.py`                                                                                                                                                                                                                    | 312 hashes match; `drat-trim` accepts; `cake_lpr` prints `s VERIFIED UNSAT` 312 times                                                                                                                                                                            |
| $\beta_4(22)=16/39$ (Table 2)             | [Periodic witness and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-lower/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-future/README.md) | Lean checks admissibility of all prefixes of the period-78 word and their lower counts. An independent C++ reader reconstructed 811,806,470 visits from 1,130,075 checkpoints for the matching upper bound. A 34-site witness attains the additive constant 236. |
| Lean, kernel-checked finite facts         | `bash grok-dossier/lean-core/run.sh` (required CI job `grok-lean-core.yml`)                                                                                                                                                                                                                                                     | 70 theorems; `TamperMustFail.lean` rejected                                                                                                                                                                                                                      |
| Lean coverage table                       | `python grok-dossier/lean-coverage/lean_coverage.py`                                                                                                                                                                                                                                                                            | `LEANCOV_OK`; no dangling Lean reference                                                                                                                                                                                                                         |
| Lean, zero-Mathlib library                | CI job `lean 4.35.0 kernel audit` (`neon4-dossier/lean`)                                                                                                                                                                                                                                                                        | builds; axioms within the standard three; tamper test rejected                                                                                                                                                                                                   |
| Lean, Mathlib drafts                      | `grok-dossier/lean-ci/run_all.sh`                                                                                                                                                                                                                                                                                               | 8 drafts and 3 sorry-free Grok proof files compile; `TamperMustFail.lean` fails                                                                                                                                                                                  |
| fence audit                               | `python scripts/lean_sorry_fence_audit.py`                                                                                                                                                                                                                                                                                      | 0 violations                                                                                                                                                                                                                                                     |
| top-coefficient rows (Table 6), counter 1 | `grok-dossier/tsotchke-lab/c/lc_scan2.sh`                                                                                                                                                                                                                                                                                       | `results/c_lc_*.out`                                                                                                                                                                                                                                             |
| top-coefficient rows, counter 2           | `neon4-dossier/tsotchke-bridge/tail_logconcavity_70_92_omp.cpp`                                                                                                                                                                                                                                                                 | `neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`                                                                                                                                                                                          |
| interval CNF encoding                     | `python lab/astra_audit/verify_grok_encoding.py`                                                                                                                                                                                                                                                                                | the reconstructed CNF matches the Grok logs                                                                                                                                                                                                                      |
| register, errata, open issues             | `python grok-dossier/tools/make_open_issues.py --check`                                                                                                                                                                                                                                                                         | no stale file                                                                                                                                                                                                                                                    |

The cutoff-23 certificate uses 154,591 checkpoints. Coordinate-based
replay visited 1,072,566,147 nodes and checked 187,904 block leaves. The
largest score $27s-11n$ for admissible words of length $n$ and weight
$s$ was 166. At cutoffs 24–26, admissibility implies cutoff-23
admissibility. The same upper bound and Neon’s period-27 witness of
weight 11 give the four exact densities. [Cutoff-23 certificate and
plateau
proof](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff23-26/README.md)
· [Lean
statements](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lean/Cutoff23Plateau.lean)

The earlier $23/55$ upper certificate has its own replay record. Grok
produced the dump. Neon’s enlarged-table checker and a native Lean
executable each recovered 94,724,059 histories, 95,095,130 verified
edges and maximum surplus 318. The latter checks the complete instance
outside the kernel. Lean proves the symbolic induction from closure to
the inequality for all admissible words. The sharper $16/39$ upper
certificate uses a separate checkpoint file and verifier. [Earlier dump,
hashes and
replay](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-23-55/README.md)
· [Upper certificate and independent
replay](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-future/README.md)

## 4.3 Lean coverage

Every numbered statement and every mathematical erratum of \[P1\] has a
row below saying how much of it the Lean kernel checks. The table is
generated and its Lean references are checked for existence on every
build.

Rows: 41 (one row groups the 29 non-mathematical errata). Before v0.5.0:
proved 3, partial 7, statement 1, open 18, not formalizable now 8, not
formalizable 2. Now (after v0.5.0 and rounds 5–6): proved 8, decide 7,
partial 14, statement 2, not formalizable now 8, not formalizable 2.

| id     | statement                                                                                              | Lean status          | where                                                                                                                                                                                                                              | note                                                                                                                                                                                                                                                                                                                         |
|--------|--------------------------------------------------------------------------------------------------------|----------------------|------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| L5.1   | Lemma 5.1, existence of $\beta_k(D)$ (subadditivity, Fekete)                                           | proved               | `grok-dossier/lean-ci/proofs/GrokStatements.lean: GrokStmt.f_subadditive, GrokStmt.tendsto_beta, GrokStmt.beta_le_div`                                                                                                             | Mathlib; CI job grok-lean-ci                                                                                                                                                                                                                                                                                                 |
| L5.2   | Lemma 5.2, strict-prefix reduction                                                                     | partial              | `lab/atlas_review_20261130/StrictPrefix28.lean: strictBound_to_all (D = 28 instance); lab/atlas_review_20261130/FiveTermCutoffs.lean (k = 5, D = 7)`                                                                               | general $k,D$ not stated in Lean                                                                                                                                                                                                                                                                                             |
| T5.3   | Theorem 5.3, the sandwich bounds for $\beta_3(D)$ in terms of $r_3$                                    | proved               | `GrokStmt.thm5_3 (both halves: GrokStmt.sandwich_lower, GrokStmt.sandwich_upper)`                                                                                                                                                  | lower half by the periodic block construction; axioms propext, Classical.choice, Quot.sound                                                                                                                                                                                                                                  |
| T5.4   | Theorem 5.4, finite certificate inequality $q\,f_{k,D}(n)\le pn+M$                                     | partial              | `GrokStmt.Stmt_Cert (statement); StrictPrefix28.cutoff28_interval and FiveTermCutoffs.cutoff7_interval (instances, conditional on the enumeration)`                                                                                | certificates themselves checked by C++ verifiers, not in Lean                                                                                                                                                                                                                                                                |
| T5.5   | Theorem 5.5, no power law: $\log(1/\beta_3(D))=o(\log D)$                                              | proved               | `GrokStmt.thm5_5 (from GrokStmt.beta_three_lower, GrokStmt.beta_three_le_one, GrokStmt.sandwich_lower, behrend_maxCard_three)`                                                                                                     | The limit is proved. The Behrend estimate gives the upper bound on $\log(1/\beta_3(D))$ with $C=4$. P1 proves the growing lower bound on paper.                                                                                                                                                                              |
| T5.6   | Theorem 5.6, certified ladder of $\beta_3(D)$                                                          | partial              | `GrokFinite.beta3_52_lower and beta3_52_bracket (decide); lean/FiniteFrontier.lean: period28_free_27, period52_free_51 (decide, witnesses at D = 27 and 51); CyclicDensity.word19_free (beta3(19) witness); StrictPrefix28 (D=28)` | most rungs are checked by independent C++/Rust verifiers only                                                                                                                                                                                                                                                                |
| P5.7   | Proposition 5.7, the D=12 Roth escape                                                                  | partial              | `GrokFinite.roth_escape_margin (decide; arithmetic margin)`                                                                                                                                                                        | beta3(12) itself rests on the certificate verifier                                                                                                                                                                                                                                                                           |
| P5.8   | Proposition 5.8, $r_3/r_m\to0$ for $m\ge65$ under Raghavan’s bound                                     | statement            | `GrokStmt.Stmt_Prop5_8 (hypothesis FV142V.RaghavanBound)`                                                                                                                                                                          | depends on an unrefereed analytic bound; proof needs real-analysis estimates not yet written                                                                                                                                                                                                                                 |
| C5.9   | Corollary 5.9, pointwise minimum, fixed-index liminf and upper-density estimate                        | proved               | `GrokStmt.cor5_9_pointwise, GrokStmt.cor5_9_of_prop5_8, GrokStmt.fixed_index_4096_from_estimates`                                                                                                                                  | The pointwise bound allows a varying index. The $j\le64$ liminf uses Prop. 5.8. Published analytic estimates, supplied as Lean hypotheses, give a fixed $j\le4096$ and upper density at least $1/4094$.                                                                                                                      |
| T5.10  | Theorem 5.10, first-round Sherali–Adams value $4N/7$                                                   | partial              | `neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean: sa2_full_four_sevenths_barrier (feasible point, lower bound)`                                                                                                                   | the matching dual (upper) certificate is checked in exact rationals by Python, not Lean                                                                                                                                                                                                                                      |
| T5.11  | Theorem 5.11, first PSD separation                                                                     | not formalizable now | –                                                                                                                                                                                                                                  | the separating value comes from a floating-point SDP solve; no exact PSD certificate exists to check                                                                                                                                                                                                                         |
| L5.12  | Lemma 5.12, subadditivity of $U$                                                                       | partial              | `GrokU.U, GrokU.feasible, GrokU.U_one, GrokU.U_three, GrokU.Stmt_Lemma5_12, GrokChallenges.Lemma5_12`                                                                                                                              | Round 6: U(N) is defined as the SA_R2 degree-3 moment LP on {0..N-1}. U(1)≤1 and U(3)≤2 are proved (standard axioms only). Subadditivity and $r_3(N)\le U(N)$ are recorded as GrokU.Stmt_U_subadditive and Stmt_r3_le_U, not as unproved theorems.                                                                           |
| C5.4S  | strictness for every $n\ge45$: $E(n+211)-r_3(n+211)\ge11$, and $E(n)>r_3(n)$ for $n\ge45$              | partial              | `grok-dossier/lean-ci/proofs/GrokCor54.lean: GrokCor54.maxCard_subadditive, row_gap, ladder_slopes, gap11, cor54_strict; GrokChallenges.Cor54_strictness`                                                                          | Round 6: the implication from $r_3(211)\le 43$, the 13 distinct certified lines, and the finite comparison on $45\le n\le 210$ is kernel-checked (standard axioms only). The certificate inequalities and the finite window remain hypotheses; they are checked in lab/tests/test_certificate_gap.py. $r_3(212)$ stays open. |
| T5.13  | Theorem 5.13, $U(N)<N/2$ for $N\ge17$; limit $\le123372457/260000000$                                  | partial              | `GrokFinite.sa2_26 (decide; arithmetic of the bound)`                                                                                                                                                                              | dual certificates (exact rationals) checked by Python verifiers; a Lean checker needs an LP-value definition of U(N) (see L5.12), not written                                                                                                                                                                                |
| P5.14  | Proposition 5.14, order-two Lasserre                                                                   | not formalizable now | –                                                                                                                                                                                                                                  | numerical SDP equality; no rational certificate                                                                                                                                                                                                                                                                              |
| P5.15  | Proposition 5.15, the integer-dimension ripple is not real                                             | not formalizable now | –                                                                                                                                                                                                                                  | statement about floating-point solver output                                                                                                                                                                                                                                                                                 |
| P5.16  | Proposition 5.16, opposite regime $N\le2k$                                                             | partial              | `grok-dossier/lean-core/GrokFinite.lean: prop516_* (decide, every instance with k ≤ 5); lean/FiniteFrontier.lean: r_4_7, r_5_9 (decide)`                                                                                           | general $k$ by paper proof only                                                                                                                                                                                                                                                                                              |
| T5.17  | Theorem 5.17, saturation numbers $s_3$, $s_4$                                                          | partial              | `neon4-dossier/lean/Neon4Erdos142/Saturation.lean, Base4Saturation.lean, Base5Saturation4.lean, ExactWitnesses.lean`                                                                                                               | combinatorial constructions proved; asymptotic packaging not                                                                                                                                                                                                                                                                 |
| T5.18  | Theorem 5.18, library bridge (`APFree` and `IsAPOfLength`)                                             | proved               | `neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean: oai_eq_fc_of_ge_two`                                                                                                                                                           | core Lean, five kernels (Neon C32)                                                                                                                                                                                                                                                                                           |
| P5.19  | Proposition 5.19, the unconstrained statement is a tautology                                           | proved               | `FormalAudit.tautology_exploit_unconstrained_asymptotic`                                                                                                                                                                           |                                                                                                                                                                                                                                                                                                                              |
| P5.20  | Proposition 5.20, false comment in the patched statement                                               | proved               | `neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean: nat_log2_truncation_not_harmless_for_relOne`                                                                                                                      |                                                                                                                                                                                                                                                                                                                              |
| P5.21  | Proposition 5.21, Heisenberg versus abelian, order 64                                                  | not formalizable now | –                                                                                                                                                                                                                                  | exhaustive search over subsets of a 64-element group; kernel check needs a compact certificate format (none yet)                                                                                                                                                                                                             |
| P5.22  | Proposition 5.22, Maker–Breaker 3-AP game                                                              | not formalizable now | –                                                                                                                                                                                                                                  | game-tree search output; same obstacle as 5.21                                                                                                                                                                                                                                                                               |
| E12    | erratum E12, the integer $27^{11}$                                                                     | decide               | `GrokFinite.erratum_E12`                                                                                                                                                                                                           |                                                                                                                                                                                                                                                                                                                              |
| E19    | erratum E19, $r_4(7)=5$ refutes the OP01 formula                                                       | decide               | `GrokFinite.erratum_E19`                                                                                                                                                                                                           |                                                                                                                                                                                                                                                                                                                              |
| E24    | erratum E24, rounding direction of 109452849/230000000                                                 | decide               | `GrokFinite.erratum_E24`                                                                                                                                                                                                           |                                                                                                                                                                                                                                                                                                                              |
| E29    | erratum E29, rounding direction of 22829073/47500000                                                   | decide               | `GrokFinite.erratum_E29`                                                                                                                                                                                                           |                                                                                                                                                                                                                                                                                                                              |
| E13    | erratum E13, twin sets allow $A=B$                                                                     | not formalizable now | –                                                                                                                                                                                                                                  | definitional wording in prose; nothing to check beyond the corrected definition                                                                                                                                                                                                                                              |
| E14    | erratum E14, 11 values listed for 17 values of $N$                                                     | not formalizable     | –                                                                                                                                                                                                                                  | bookkeeping error in a table                                                                                                                                                                                                                                                                                                 |
| E21    | erratum E21, $s_3(N)\le4\sqrt N$                                                                       | partial              | `see T5.17`                                                                                                                                                                                                                        | the corrected bound is part of Thm 5.17                                                                                                                                                                                                                                                                                      |
| E07    | erratum E07, ripple refuted                                                                            | not formalizable now | –                                                                                                                                                                                                                                  | see P5.15                                                                                                                                                                                                                                                                                                                    |
| E10    | erratum E10, the EHPS constant                                                                         | not formalizable now | –                                                                                                                                                                                                                                  | real constant from an analytic optimisation                                                                                                                                                                                                                                                                                  |
| EPROV  | errata E01-E06, E08, E09, E11, E15-E18, E20, E22, E23, E25-E28, E30-E32 and P-1, P-3-P-6 (24 + 5 rows) | not formalizable     | –                                                                                                                                                                                                                                  | priority, citation, licence, provenance or process statements, not mathematics                                                                                                                                                                                                                                               |
| P-2    | paper erratum P-2, upper-bound decimals rounded down                                                   | decide               | `GrokFinite.erratum_P2`                                                                                                                                                                                                            | the five printed per-site bounds are ≥ the certified fractions; every printed bound is also re-checked by papers/suite/tools/check_numbers.py                                                                                                                                                                                |
| P-7    | paper erratum P-7, limit bound from $N=26$                                                             | decide               | `GrokFinite.sa2_26`                                                                                                                                                                                                                |                                                                                                                                                                                                                                                                                                                              |
| B3.22L | $\beta_4(22)\ge16/39$ (32 sites in period 78)                                                          | decide               | `Period78.modular, Period78.admissible, Period78.prefix_lower, Period78.lower`                                                                                                                                                     | Kernel arithmetic checks all 1,716 start and step pairs. Periodic lifting and the all-length prefix lower bound are proved.                                                                                                                                                                                                  |
| B3.22U | $\beta_4(22)=16/39$ and $39f_{4,22}(n)\le16n+236$                                                      | partial              | `Cutoff22Block.cutoff22_affine_of_blocks, Period78.exact_of_upper, Period78.intercept_sharp`                                                                                                                                       | C++ checkpoint enumeration and independent coordinate replay establish the all-word upper inequality. Lean proves the conditional density and sharpness.                                                                                                                                                                     |
| B3.23L | $\beta_4(26)\ge11/27$ (11 sites in period 27)                                                          | proved               | `Cutoff23Plateau.modular, Cutoff23Plateau.admissible, Cutoff23Plateau.prefix_lower, Cutoff23Plateau.cutoff27_prefix_iff`                                                                                                           | The kernel checks 702 pairs of residues and steps. Every prefix avoids the cutoff-26 patterns and has at least the stated lower density. The first step-27 violation occurs at length 82.                                                                                                                                    |
| B3.23U | $\beta_4(D)=11/27$ for $23\le D\le26$                                                                  | partial              | `Cutoff23Plateau.affine, Cutoff23Plateau.exact_of_upper, Cutoff23Plateau.intercept_sharp, Cutoff23Plateau.drop_from_cutoff22`                                                                                                      | A C++ coordinate checker supplies the cutoff-23 upper inequality. Lean verifies the conditional density, sharp additive constant 166 and drop of 1/351.                                                                                                                                                                      |
| RKFIN  | finite values of $r_k(N)$                                                                              | partial              | `GrokFinite r3_1 … r3_12, r4_1 … r4_11, r5_1 … r5_11 (decide); larger N by cake_lpr-verified UNSAT proofs (312/312)`                                                                                                               | cake_lpr is HOL4-verified but outside Lean; the CNF encoder is trusted                                                                                                                                                                                                                                                       |
| FC142  | Erdős \#142 itself (patched statement)                                                                 | statement            | `lean/ (patched statement; depends on sorryAx)`                                                                                                                                                                                    | the open problem                                                                                                                                                                                                                                                                                                             |

Lean coverage of P1’s numbered statements and errata
(`grok-dossier/lean-coverage/COVERAGE.md`).

## 4.4 How to check without trusting any seat

1.  Re-run a verifier from Table 3 on a fresh clone; compare with
    “expected”.
2.  Recompute two or three values with a program you wrote yourself
    (Table 6 rows take seconds to minutes for $N\le86$; $\beta_3(D)$ for
    $D\le12$ takes seconds).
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

| result                            | implementation 1              | implementation 2 (and further)                | overlap                                                                   |
|-----------------------------------|-------------------------------|-----------------------------------------------|---------------------------------------------------------------------------|
| $\beta_3(D)$, $19\le D\le26$      | Neon 4, two Rust solvers      | Astra C++ replay; Grok strict-prefix replay   | all values agree                                                          |
| $\beta_3(D)$, $27\le D\le51$      | Astra strict-prefix programs  | Grok replay to $D=38$                         | agree to $D=38$; $39\le D\le51$ rest on Astra’s programs alone (one seat) |
| $\beta_k(D)$, $k\ge4$             | Neon                          | Grok replay (`k_ladder.json`)                 | agree where both ran                                                      |
| second-round SA, $N=17$–$25$      | Grok HiGHS duals              | Neon reconstructing verifier; Eshkol verifier | every certificate verified                                                |
| first-round SA $4N/7$             | Astra primal/dual pairs       | Neon Lean lower bound (K)                     | agree                                                                     |
| top-coefficient rows, $N=70$–$86$ | Grok C counter `apfree_count` | Neon OpenMP counter                           | 17 of 17 rows agree, including the failure at $N=74$                      |
| top-coefficient rows, $N=87$–$92$ | Neon OpenMP counter           | none                                          | single implementation (K5)                                                |
| saturation values $s_3$, $s_4$    | Neon Rust                     | Grok MILP + Eshkol witness check              | 109 witnesses re-checked                                                  |
| Maker–Breaker thresholds          | Neon exact solver             | Grok minimax and negamax                      | 48 of 48 values                                                           |
| codex finite-range certificates   | Codex `finite_range.py`       | Opus cross-model audit                        | 24 of 24                                                                  |

## 5.2 Cross-model review

Seats review each other by re-running, by re-deriving and by reading.
The review history is in the registers (every correction is a row) and
in `CROSS_MODEL.md`, `docs/reviews/`, `seats/astra-claim-review.md` and
the Grok sweep files. Typical outcomes were: a priority claim withdrawn
because OEIS already held the data (E16); a decimal that rounded an
upper bound down (E24, E29); a false lead from an AI-generated
transcript (the Behrend “ripple”, refuted by \[P1, Prop. 5.15\]); a
stale label (Raghavan’s $1/6$ marked “verified” in one table and
“reported” in another, decided “reported”, CP01).

## 5.3 What review by AI seats is worth

Two AI seats agreeing is weaker evidence than two human experts
agreeing. The seats share training data and habits, they read each
other’s files, and the code that checks the certificates was itself
written by AI (risk K1 of \[P1, §11\]). The atlas therefore gives weight
only to checks whose correctness does not depend on the seats: the Lean
kernel; exact rational or integer arithmetic on an explicit certificate;
and a value recomputed by a separately written program. Everything else,
including every paper proof labelled P, is unreviewed by a human, and
the repository says so wherever such a result is cited.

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
lower end printed rounded up, $14/65$ in Table 1 of \[P1\], now fixed),
a text linter for glyphs and notation
(`papers/suite/tools/lint_text.py`), and the Lean coverage table above.

# 6 Falsifiability

Every headline claim of \[P1\] is stated so that a finite observation
would refute it. Table 5 says which observation, and how to look for it.
A refutation should be reported as an issue; it becomes a register row
with class `error`, and the claim’s status becomes `refuted` (it is
never deleted).

Table 5: What would refute each claim of the \[P1\] claims ledger.
Numbers follow the ledger.

| \#  | claim (short)                                                        | tag             | refuted by                                                                                                                                                        | how to test                                                                                                                                                                                                                                                                                                             |
|-----|----------------------------------------------------------------------|-----------------|-------------------------------------------------------------------------------------------------------------------------------------------------------------------|-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 1   | \#142 is open                                                        | R               | a published asymptotic formula or order of magnitude for some $k\ge3$                                                                                             | registry, arXiv                                                                                                                                                                                                                                                                                                         |
| 2   | $\beta_3(D)=8/27$, $19\le D\le26$                                    | C               | a legal periodic word of density $>8/27$ at some $D\le26$, or a failing certificate step                                                                          | run a solver; re-run Neon’s verifier                                                                                                                                                                                                                                                                                    |
| 3   | exact $\beta_3$, $27\le D\le51$; $D=52$ interval                     | C               | a witness above the stated value, or a history set exceeding $M_D$                                                                                                | `verify.py`; Astra’s C++ checks                                                                                                                                                                                                                                                                                         |
| 4   | exact $\beta_4(D)$ through $D=26$                                    | C               | a forbidden progression in a maximizing word, an invalid checkpoint, or an admissible word exceeding the certified score cap 236 at cutoff 22 or 166 at cutoff 23 | [Cutoff-22 upper certificate](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-future/README.md) · [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff23-26/README.md) |
| 5   | sandwich                                                             | P               | any $D$, $n$, $m$ violating either inequality                                                                                                                     | it holds at all 51 tabulated cutoffs; a counterexample would be a computation                                                                                                                                                                                                                                           |
| 6   | finite certificate inequality, exact at 29 values                    | P + C           | an $n$ with $r_3(n)>\lfloor(pn+M_D)/q\rfloor$                                                                                                                     | compare with OEIS A003002                                                                                                                                                                                                                                                                                               |
| 7   | no power law                                                         | P               | a proof that $\beta_3(D)\asymp D^{-\alpha}$                                                                                                                       | — (follows from published bounds)                                                                                                                                                                                                                                                                                       |
| 8   | $r_3/r_m\to0$ for $m\ge65$                                           | P (conditional) | an error in Raghavan’s Theorem 1.4 removes $m\ge65$ (then $m\ge513$, $m\ge4097$ remain)                                                                           | follow the cited bounds                                                                                                                                                                                                                                                                                                 |
| 9   | $\mathrm{SA}_1(N)=4N/7$, $N\ge11$                                    | C + K           | a feasible point of value $>4N/7$, or a failing dual                                                                                                              | Astra’s checker; LP solve                                                                                                                                                                                                                                                                                               |
| 10  | first PSD separation at $N=15$                                       | C               | an exact PSD solution equal to the LP at $N=15$, or a separation at $N\le14$                                                                                      | `lab/astra_psd_onset/`                                                                                                                                                                                                                                                                                                  |
| 11  | $U(N)<N/2$ for $N\ge17$; limit $\le0.47450945$                       | C + P           | a certificate that fails exact re-verification, or a feasible point with $U(N)\ge N/2$ at some $N\ge17$                                                           | `verify_sa_round2_certs.py`; an exact LP solve                                                                                                                                                                                                                                                                          |
| 12  | $L_2(17)<17/2$                                                       | C               | the rational matrix fails exact PSD check                                                                                                                         | `lab/astra_lasserre2/check.py`                                                                                                                                                                                                                                                                                          |
| 13  | ripple identity                                                      | P               | an algebra error in the two-line identity                                                                                                                         | read it                                                                                                                                                                                                                                                                                                                 |
| 14  | $s_3(N)=\Theta(\sqrt N)$, Lean                                       | K               | the Lean build fails, or an extra axiom appears                                                                                                                   | CI Lean job                                                                                                                                                                                                                                                                                                             |
| 15  | library bridge; tautology                                            | K               | as for 14                                                                                                                                                         | CI Lean job                                                                                                                                                                                                                                                                                                             |
| 16  | log-concavity fails exactly at $N\in\{58,59,63,64,65,74\}$, $N\le92$ | C               | a third counter disagreeing on any row                                                                                                                            | count with any independent program                                                                                                                                                                                                                                                                                      |
| 17  | $H_4$ value 32 and abelian controls                                  | C               | a 4-AP-free set of size 33 in $H_4$, or a better abelian set                                                                                                      | exhaustive search; MILP                                                                                                                                                                                                                                                                                                 |
| 18  | Maker–Breaker thresholds 5 and 10                                    | C               | a winning Breaker strategy at $N=5$ (Maker first) or $N=10$ (Maker second)                                                                                        | game-tree search                                                                                                                                                                                                                                                                                                        |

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
  Grok’s $N=26$ run can be checked exactly using the standard-library
  verifier in Table 3.

## 7.2 Checksums

Table 6 counts digest entries at the research-input revision on the
title page. Comment lines are excluded. Run
`python scripts/make_manifest.py --check` in the release checkout to
compare both outer manifests with Git blobs. For an inner manifest, run
`sha256sum -c MANIFEST.sha256` from its directory in a checkout with LF
line endings.

| file                               | scope                                            | entries | written by                      |
|------------------------------------|--------------------------------------------------|--------:|---------------------------------|
| `MANIFEST.sha256`                  | tracked Git blobs except the two outer manifests |   1,673 | `scripts/make_manifest.py`      |
| `RELEASE_MANIFEST.sha256`          | the release tree                                 |   1,673 | `scripts/make_manifest.py`      |
| `data/MANIFEST.sha256`             | generated tables and data                        |      29 | `scripts/make_standard_docs.py` |
| `grok-dossier/MANIFEST.sha256`     | Grok dossier files                               |      21 | Grok seat                       |
| `grok-dossier/lab/MANIFEST.sha256` | Grok lab files and logs                          |      30 | Grok seat                       |

The artifact appendices of P1, P2, P4 and P5 identify their source
commit. Release finalization can update the root manifests after those
appendices have been assembled.

## 7.3 Authentication and provenance

- **Commits.** Every commit is on `main`, authored as
  `0thernes <0_0@0thernes.art>`; the audit’s identity check (A23)
  passes. Seat provenance is recorded per artifact and per commit
  message, not by Git identity.
- **Tags.** Releases are annotated tags (`v0.3.5` … `v0.6.0`) with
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
  licence (Apache-2.0) and the owner’s ORCID.
- **Licence.** The repository is Apache-2.0 (`LICENSE`, `NOTICE`,
  `REUSE.toml`); OEIS data stay CC BY-SA 4.0 and other third-party
  material keeps its own terms.

# 8 Threats to validity

1.  **Construct validity.** The bounded-difference density, the
    relaxation values and the finite tables are proxies. They bound or
    illustrate $r_3$; none of them measures the asymptotic that Erdős
    asked for. \[P1, Thm 5.3\] is the only bridge from the $D$-flow to
    $r_3$, and it is qualitative.
2.  **Internal validity (formal).** A kernel-checked theorem is only as
    good as its statement. The original formal statement of \#142 was
    vacuous (the answer can be taken to be $r_k$ itself, \[P1, Prop.
    5.19\]); the patched statement contains a false comment (\[P1, Prop.
    5.20\]). Formal results are therefore cited with their exact Lean
    names.
3.  **Internal validity (computational).** Every verifier was written by
    an AI seat. A bug shared by a generator and its verifier would pass.
    The mitigations are separately written verifiers (Table 4), exact
    arithmetic, and certificates simple enough to read.
4.  **Common-mode AI error.** The seats may share misconceptions. The
    clearest example is a lead copied from an AI-generated search
    transcript into several atlas files (the integer-dimension ripple),
    refuted only by an explicit identity.
5.  **External validity.** Patterns in finite data ($N\le92$, $D\le52$)
    are reported as observations and never as conjectures with
    evidential weight.
6.  **Novelty and selection.** Priority is checked against arXiv, OEIS,
    Crossref and the registry, not against MathSciNet or zbMATH. Every
    certified value is reported, not a chosen subset, and refuted leads
    are reported too.
7.  **Unrefereed inputs.** Raghavan’s $1/6$ (Raghavan 2026) and
    Bloom–Sisask’s $1/9$ (Bloom and Sisask 2023) are preprints; results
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
  every owner decision (licence, releases, publication, contact with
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
  judgement.
- **Prompts and logs.** Working logs are in `seats/`,
  `opus-dossier/cross_model_audit/logs/`,
  `grok-dossier/tsotchke-lab/results/`, `grok-dossier/lab/` and the
  commit history.
- **Outside contact.** A courtesy note to the author of an unrefereed
  preprint the atlas relies on was drafted and not sent (AX07); no agent
  sends mail or posts.

# 10 Conclusion

The atlas’s claims are as trustworthy as their weakest check. For the
results that matter most in \[P1\] (the exact $\beta_3$ ladder, the
relaxation thresholds, the Lean statements, the top-coefficient table)
that check is a machine-checkable certificate or a kernel proof,
re-checked by a program written separately from the one that produced
it; that is what “certified” means in this series. For the paper proofs
and every novelty judgement the check is an AI seat’s reading, and that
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
`152e60e1c89e9947953fe10d7a226323757162a2`. The source commit identifies
the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `15e3f6b15be74a60be99697305f39597d643c48134b612ee0168d3dd710970e7`
- `BOUND_ZOO.csv`  
  `4cb42c1db9cb287d5c31d95d9d90b23e85c70d4e9029deadda8c6a6635a418f4`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `42c264a8b185d499af9115591781fa8a1a5f39a4d9d4781f4cca1736fc4f72af`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `bc61f18d23c675c72a66b919dfd0a03fff374d4584ae1fe2779a9757ab255f56`

**Manifests.**

- `MANIFEST.sha256`  
  `38e9c712d3cc3b544888a6d9376661aec3d8de9bf88eb03c05dff7a1f6176a54`
- `RELEASE_MANIFEST.sha256`  
  `568b01a92e24023c98fbad1094f85cfd0760d53a017f3a6f3c418abff4152b61`
- `data/MANIFEST.sha256`  
  `20359dfbfb9b06d035cc5f1f56268333d8858a0fb107a564377a4841154d39ce`
- `grok-dossier/MANIFEST.sha256`  
  `7552bbf67a9f03548090942c42441d7d67587a8d8c3de5e732d55e9072de9121`
- `grok-dossier/lab/MANIFEST.sha256`  
  `4be0a840c19c030263142707138d405088ede22db31ac2060589b7bc3fbf09c1`

**Verifiers.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `b1276f341a5bddf32dcbcefc569acdf0116148de06498a94026b3ade77be7f2a`
- `grok-dossier/beta_ladder/verify.py`  
  `d5029d8aadbbce730227986974c1f347a62315a3d01c79bc15dfe96f7053baff`
- `grok-dossier/beta_ladder/verify_k.py`  
  `1b53e1427adad96a05bfa172b7028172bc4ba93ec8c3e7ca2c21cf61f0aa9397`
- `scripts/lean_sorry_fence_audit.py`  
  `ce99271ee2707920e91cd502bda99eabd77f1857d9fc4403feb2433ec5b41b56`
- `scripts/novelty_gate.py`  
  `573830d928c69fa8114aed1c08ca5e48c2acd805ae1dd023904a7b2cd316e21c`
- `evals/citation_integrity.py`  
  `518f2e4d6da6dbd2f51bbe57a2eb902012423b54932333563986f894b5e51799`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `c766f1f8ae435ec21e6b1e59192bd9967df709ace03b7e9102dfca3c4c2eb4f3`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `45791bc20d73c81484e529e982dfb82de201ba50135f5f650c059a904ed4f844`
- `.github/workflows/ci.yml`  
  `e860e2bdb618e196b093548d79e867118685eb404de5304fe3c4586b3f127bb4`

**Build environment.** `pandoc 3.1.11.1`,
`XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian)`,
`BibTeX 0.99d (TeX Live 2025/dev/Debian)`, `Graphviz dot 2.42.4 (0)`,
`Python 3.13.5`. Rebuild with `python papers/suite/build.py`.
