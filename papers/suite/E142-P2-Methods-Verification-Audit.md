# Methods, Verification and Audit Dossier for the Erdős #142 Atlas: How Every Claim Was Produced, Checked, Cross-Reviewed, and Could Be Refuted

*Erdős #142 Atlas paper series, P2 (atlas release v0.4.0)*

Alexander S. Donahue (0thernes), maintainer  
Independent researcher (no institution); ORCID 0009-0006-8168-9648  
Drafted by the Grok seat (an AI system) of the multi-seat Erdős #142 atlas  
Not peer-reviewed; no human mathematician has checked the arguments it describes  
Licence: Apache-2.0 (repository); OEIS data CC BY-SA 4.0

1 December 2026 (Asia/Manila, UTC+8)

## Abstract

This paper documents the process behind the Erdős #142 atlas (`0thernes/erdos-142-atlas`, release v0.4.0, build commit `39fd344`) so that a reader can decide how far to trust each result reported in the main white paper [P1] without trusting any of the AI systems that produced it. It defines the evidential vocabulary precisely; in particular, **"certified" means that a machine-checkable certificate exists in the repository and an independent program re-checks it in exact arithmetic, or that the Lean kernel accepts a proof. It never means human peer review, which no result in the atlas has had.** It then describes the research process (seats, registers, merge and deduplication), the test and continuous-integration ladder, the certificate formats and the exact commands that re-check them, the cross-model and independent-implementation reviews, a falsification table that states for every headline claim what observation would refute it, the reproducibility and authentication chain (file manifests, release tags, build-provenance attestation), the threats to validity, and a full disclosure of AI use. Counts quoted from the registers are generated from the repository at build time (`papers/suite/generated/facts.json`).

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

- `FINDINGS.tsv`: 495 rows, each with an id, one of ten classes, a zone,
  the finding, evidence, next step, a status and a label. It is
  generated from `scripts/gen_tables.py` and the seat TSV files, and CI
  checks that regenerating it changes nothing (the “register fixed
  point”).
- `BOUND_ZOO.csv` (115 rows: every bound with author, type, shape, label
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
schema violations. At this build it read 542 claims, merged 0, retained
1 conflict and 1 corecursive cycle, and reported 8 schema violations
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

| rung                          | what it checks                                                                                                                                                                                                                                       | where                                                                                                    |
|-------------------------------|------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------|
| 1\. Register fixed point      | regenerating `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` from their generators changes no byte                                                                                                                                       | CI `lab`: `python scripts/gen_tables.py && git diff --exit-code -- …`                                    |
| 2\. Unit and regression tests | 50 tests in `lab/tests/` (schema whitelists, golden tables, negative paths, digest regeneration, manifest content)                                                                                                                                   | `python -m unittest discover -s lab/tests` (CI `lab`, and on Ubuntu, Windows, macOS in `cross-platform`) |
| 3\. Lab re-run                | the canonical lab regenerates `lab/out/` and the claim graph                                                                                                                                                                                         | CI `lab`: `python lab/analysis.py`, `python -B lab/dedupe.py`                                            |
| 4\. Certificate verifiers     | prior certificates, cutoff-28 enumeration, all-length linear relaxation, half-extension, sparse-difference certificates, both sets of second-round Sherali–Adams certificates (zero-float, `--require-below-half`)                                   | CI `lab`, one step each; Table 3                                                                         |
| 5\. Lean                      | kernel build, `leanchecker`, axiom audit and a negative tamper test that must fail; fence audit of every `.lean` file (24 proved-tier files, 209 theorems, 0 `sorry`; 7 fenced draft files with 22 `sorry`s; no `axiom`, `admit` or `native_decide`) | CI `lean 4.35.0 kernel audit`; `scripts/lean_sorry_fence_audit.py`; optional `grok-lean-mathlib.yml`     |
| 6\. Integrity evals           | every registered arXiv/DOI identifier resolves with a title; no uncited novelty wording                                                                                                                                                              | `evals/citation_integrity.py`; `scripts/novelty_gate.py`, `scripts/novelty_check.py`; CI `novelty-gate`  |
| 7\. Independent cross-check   | the MCode seat’s independent probe                                                                                                                                                                                                                   | CI `lab` step “Independent cross-check (MCode seat)”                                                     |
| 8\. Build Standard audit      | 90 items of the maintainer’s Build Standard v1.2.0                                                                                                                                                                                                   | `bash scripts/audit-repo.sh` or `pwsh scripts/Audit-Repo.ps1`; CI step (report only)                     |
| 9\. Manifests                 | every tracked file’s SHA-256                                                                                                                                                                                                                         | `sha256sum -c MANIFEST.sha256` and the per-directory manifests (§7)                                      |
| 10\. Release attestation      | GitHub build-provenance attestation of `SHA256SUMS` for the papers and the Astra edition                                                                                                                                                             | CI `release hashes and attestation`, on a published release                                              |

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
- **DRAT/DRUP proofs** (finite $r_k$ values): checked by `drat-trim`.
  `drat-trim` is unverified C; the verified chain DRAT → LRAT →
  `cake_lpr` has **not** been run (gap B3 of \[P1, §11\]).
- **Lean proofs**: checked by the Lean 4 kernel, with axiom lists
  printed and a tamper test that must fail.

## 4.2 Commands

Table 3: Verifier commands, run from the repository root. CI runs the
Sherali–Adams, Lean, fence-audit, encoding and $\beta_3$-ladder checks
on every push; the others were last run on the box on 30 November (US
Pacific) or 1 December 2026 (Manila). “Expected” is what a correct
checkout prints.

| claim in \[P1\]                           | command                                                                                                                                  | expected                                                       |
|-------------------------------------------|------------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------|
| second-round SA certificates (Table 5)    | `python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json` | `VERIFIED` for every file                                      |
| $\beta_3$ ladder, $D\le38$ (Table 1)      | `python -B grok-dossier/beta_ladder/verify.py`                                                                                           | agrees with `ladder.json`                                      |
| $\beta_k$, $k\ge4$ (Table 2)              | `python -B grok-dossier/beta_ladder/verify_k.py`                                                                                         | agrees with `k_ladder.json`                                    |
| cutoffs 39–51                             | `lab/astra_prefix_crosscheck/check.cpp`, `layers39.cpp` (README there)                                                                   | `cutoff39.tsv`, `receipt.tsv`                                  |
| finite $r_k$ proofs                       | `just verify` (Codex `finite_range.py verify`, `constraint_cores.py verify`)                                                             | pass                                                           |
| 312 SAT proofs                            | Astra’s replay (`docs/research/SCIENTIFIC_REVIEW.md`)                                                                                    | 312 hashes match; `drat-trim` accepts                          |
| Lean, zero-Mathlib library                | CI job `lean 4.35.0 kernel audit` (`neon4-dossier/lean`)                                                                                 | builds; axioms within the standard three; tamper test rejected |
| Lean, Mathlib drafts                      | `grok-dossier/lean-ci/run_all.sh`                                                                                                        | 8 files compile; `TamperMustFail.lean` fails                   |
| fence audit                               | `python scripts/lean_sorry_fence_audit.py`                                                                                               | 0 violations                                                   |
| top-coefficient rows (Table 6), counter 1 | `grok-dossier/tsotchke-lab/c/lc_scan2.sh`                                                                                                | `results/c_lc_*.out`                                           |
| top-coefficient rows, counter 2           | `neon4-dossier/tsotchke-bridge/tail_logconcavity_70_92_omp.cpp`                                                                          | `results/tail_logconcavity_70_92_omp.csv`                      |
| interval CNF encoding                     | `python lab/astra_audit/verify_grok_encoding.py`                                                                                         | the reconstructed CNF matches the Grok logs                    |
| register, errata, open issues             | `python grok-dossier/tools/make_open_issues.py --check`                                                                                  | no stale file                                                  |

## 4.3 How to check without trusting any seat

1.  Re-run a verifier from Table 3 on a fresh clone; compare with
    “expected”.
2.  Recompute two or three values with a program you wrote yourself
    (Table 6 rows take seconds to minutes for $N\le86$; $\beta_3(D)$ for
    $D\le12$ takes seconds).
3.  Read the certificate file directly: the Sherali–Adams duals are JSON
    lists of exact rationals.
4.  Compare digests with Appendix A and with `MANIFEST.sha256` at the
    release tag.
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

The Grok seat’s sweeps (rounds of v0.3.6, v0.3.7 and v0.4.0) re-checked
the errata against the tree, the manifests against the bytes and the
declarations against the audit. This release found, for example, that
eight evidence logs listed in a Grok manifest had never been committed
(GR201; restored, digests match), that six conflict rows were counted
twice by the register generator, and that eight ids (C01–C08) name
different things in `FINDINGS.tsv` and `seats/CONFLICTS.tsv` (GR202).

# 6 Falsifiability

Every headline claim of \[P1\] is stated so that a finite observation
would refute it. Table 5 says which observation, and how to look for it.
A refutation should be reported as an issue; it becomes a register row
with class `error`, and the claim’s status becomes `refuted` (it is
never deleted).

Table 5: What would refute each claim of the \[P1\] claims ledger.
Numbers follow the ledger.

| \#  | claim (short)                                                        | tag             | refuted by                                                                                              | how to test                                                                   |
|-----|----------------------------------------------------------------------|-----------------|---------------------------------------------------------------------------------------------------------|-------------------------------------------------------------------------------|
| 1   | \#142 is open                                                        | R               | a published asymptotic formula or order of magnitude for some $k\ge3$                                   | registry, arXiv                                                               |
| 2   | $\beta_3(D)=8/27$, $19\le D\le26$                                    | C               | a legal periodic word of density $>8/27$ at some $D\le26$, or a failing certificate step                | run a solver; re-run Neon’s verifier                                          |
| 3   | exact $\beta_3$, $27\le D\le51$; $D=52$ interval                     | C               | a witness above the stated value, or a history set exceeding $M_D$                                      | `verify.py`; Astra’s C++ checks                                               |
| 4   | exact $\beta_4(D)$, $D\le21$                                         | C               | as for 2                                                                                                | `verify_k.py`                                                                 |
| 5   | sandwich                                                             | P               | any $D$, $n$, $m$ violating either inequality                                                           | it holds at all 51 tabulated cutoffs; a counterexample would be a computation |
| 6   | finite certificate inequality, exact at 29 values                    | P + C           | an $n$ with $r_3(n)>\lfloor(pn+M_D)/q\rfloor$                                                           | compare with OEIS A003002                                                     |
| 7   | no power law                                                         | P               | a proof that $\beta_3(D)\asymp D^{-\alpha}$                                                             | — (follows from published bounds)                                             |
| 8   | $r_3/r_m\to0$ for $m\ge65$                                           | P (conditional) | an error in Raghavan’s Theorem 1.4 removes $m\ge65$ (then $m\ge513$, $m\ge4097$ remain)                 | follow the cited bounds                                                       |
| 9   | $\mathrm{SA}_1(N)=4N/7$, $N\ge11$                                    | C + K           | a feasible point of value $>4N/7$, or a failing dual                                                    | Astra’s checker; LP solve                                                     |
| 10  | first PSD separation at $N=15$                                       | C               | an exact PSD solution equal to the LP at $N=15$, or a separation at $N\le14$                            | `lab/astra_psd_onset/`                                                        |
| 11  | $U(N)<N/2$ for $N\ge17$; limit $\le0.47450945$                       | C + P           | a certificate that fails exact re-verification, or a feasible point with $U(N)\ge N/2$ at some $N\ge17$ | `verify_sa_round2_certs.py`; an exact LP solve                                |
| 12  | $L_2(17)<17/2$                                                       | C               | the rational matrix fails exact PSD check                                                               | `lab/astra_lasserre2/check.py`                                                |
| 13  | ripple identity                                                      | P               | an algebra error in the two-line identity                                                               | read it                                                                       |
| 14  | $s_3(N)=\Theta(\sqrt N)$, Lean                                       | K               | the Lean build fails, or an extra axiom appears                                                         | CI Lean job                                                                   |
| 15  | library bridge; tautology                                            | K               | as for 14                                                                                               | CI Lean job                                                                   |
| 16  | log-concavity fails exactly at $N\in\{58,59,63,64,65,74\}$, $N\le92$ | C               | a third counter disagreeing on any row                                                                  | count with any independent program                                            |
| 17  | $H_4$ value 32 and abelian controls                                  | C               | a 4-AP-free set of size 33 in $H_4$, or a better abelian set                                            | exhaustive search; MILP                                                       |
| 18  | Maker–Breaker thresholds 5 and 10                                    | C               | a winning Breaker strategy at $N=5$ (Maker first) or $N=10$ (Maker second)                              | game-tree search                                                              |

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
  papers, their generated tables and figures (needs pandoc, XeLaTeX,
  graphviz and `papers/suite/requirements.txt`).
- **What cannot be reproduced from the repository alone**: the Eshkol
  and Moonlab runs (they need the Tsotchke toolchains; they are
  cross-checks, not primary evidence); SDP solver runs (the rational
  checks are exact, the solver path is not bit-for-bit); the verified
  SAT chain (`cake_lpr`, not run); and any box job still running at
  release (Grok’s $N=26$ second-round run, OI17).

## 7.2 Checksums

Table 6: Manifests at this release. Each line is `sha256  path`; check
with `sha256sum -c` in the stated directory.

| file                               | scope                        |                                          entries | written by                      |
|------------------------------------|------------------------------|-------------------------------------------------:|---------------------------------|
| `MANIFEST.sha256`                  | every tracked file at `HEAD` | one per tracked file (1,440 files at this build) | `scripts/make_manifest.py`      |
| `RELEASE_MANIFEST.sha256`          | the release tree             |                                         as above | `scripts/make_manifest.py`      |
| `data/MANIFEST.sha256`             | generated tables and data    |                                               29 | `scripts/make_standard_docs.py` |
| `grok-dossier/MANIFEST.sha256`     | Grok dossier files           |                                               20 | Grok seat                       |
| `grok-dossier/lab/MANIFEST.sha256` | Grok lab files and logs      |                                               30 | Grok seat                       |

Appendix A of each paper in this series lists the digests of the
artifacts that paper relies on, computed at build time.

## 7.3 Authentication and provenance

- **Commits.** Every commit is on `main`, authored as
  `0thernes <0_0@0thernes.art>`; the audit’s identity check (A23)
  passes. Seat provenance is recorded per artifact and per commit
  message, not by Git identity.
- **Tags.** Releases are annotated tags (`v0.3.5` … `v0.4.0`) with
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

Each artifact behind this paper, with its SHA-256 digest at the build of
release v0.4.0. Check with `sha256sum <path>` from the repository root
at tag `v0.4.0`; `MANIFEST.sha256` lists every tracked file.

**Registers and generators.**

- `FINDINGS.tsv`  
  `3a01a219246542da6a72867387dc1d2860b933fb12d26237621474e8b3b6413e`
- `BOUND_ZOO.csv`  
  `efd79007227fad8b41dffc7742a2ad472a89da4fc8ff3dc998bc537a64a8ff74`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `b93362dcd0ea358ecac1ae28e8fe5ab23a2a5f4011fbbb8209ce2a8df865b7a4`
- `lab/dedupe.py`  
  `69bfc08682d743f6f00d4c38c470f1c1c742a60c9d3b28e10f73922e6d9e50f4`
- `lab/out/dedupe.json`  
  `7d658e1651663a91017caa1d996baf30ddcbc37948b3ee9ee6eeb9a0a4ffc4bd`

**Manifests.**

- `MANIFEST.sha256`  
  `fda5a909bc8e7ee9ab693f2e2dde14e81787fc241a9f4f575b243b2fbf8a9d66`
- `RELEASE_MANIFEST.sha256`  
  `4f533cf5d33ed33d606d6fe1ef57b5f7344de84173ccba4479162fc85bd8d44b`
- `data/MANIFEST.sha256`  
  `cbd655010e191db616f3d33e4adb8eac4f9329e16f6c6fb3cb6adbaa4efb9465`
- `grok-dossier/MANIFEST.sha256`  
  `1674662257b9706deef362fe70715bf6da860f09798f3f96689eca10568d4127`
- `grok-dossier/lab/MANIFEST.sha256`  
  `4be0a840c19c030263142707138d405088ede22db31ac2060589b7bc3fbf09c1`

**Verifiers.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `b1276f341a5bddf32dcbcefc569acdf0116148de06498a94026b3ade77be7f2a`
- `grok-dossier/beta_ladder/verify.py`  
  `f0a73e2af0adbce579aaf27225568310179cd7c2259d6292da46ffd8ccd241a1`
- `grok-dossier/beta_ladder/verify_k.py`  
  `e6c75c0f44c79eba4ab0f1251708fae83093d02a5fc929e4fd03e2c80f950971`
- `scripts/lean_sorry_fence_audit.py`  
  `f70c6d9b49da440963c10b8f1ac87eceeb2235fb4e2876f57064909a8b8a4fd8`
- `scripts/novelty_gate.py`  
  `2e56d616393f08f11eb164d60c4f2495b6a08fa7a0b7d375413d3170cbeaa74c`
- `evals/citation_integrity.py`  
  `518f2e4d6da6dbd2f51bbe57a2eb902012423b54932333563986f894b5e51799`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `3287a1ece0ab194eebbe60ed5046da7836f8df0fe5e37f8264e55ebc2f5bf381`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `a6de0944d1d2cc2df2fc4e9672133c029a6110d39cdc415db1bde211c4efa032`
- `.github/workflows/ci.yml`  
  `819a8ebeb9ecd5acc6384494ddd0ba539cbaf378cd17a9096839d65656b8ff7e`

**Build environment.** pandoc 3.1.11.1; XeTeX 3.141592653-2.6-0.999996
(TeX Live 2025/dev/Debian); unavailable; Python 3.13.5. Build:
`python papers/suite/build.py` (pandoc + citeproc to Markdown and to PDF
through XeLaTeX with TeX Gyre Pagella; figures by matplotlib and
graphviz).
