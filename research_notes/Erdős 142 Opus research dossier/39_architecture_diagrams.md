AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, systems architect), 2026-12-01 11:03 PT.

# Architecture and diagrams of the Erdős #142 atlas: as it is, what is wrong, what it should become

**Status.** Erdős Problem #142 is open and nothing here changes a bound on r_k(N). This note is about the repository as a system: files, generators, checks, ownership. It is a scouting and design pass. It changes nothing outside the notes folder; the improvement waves come after it.

**Worked from.** I started at commit `c2aa10bf7735549c4288f9a298005f264be1a764` (c2aa10b). `main` moved to `fb4c61d` while I worked (a pages rebuild, a seventh workflow `grok-certs.yml` and a certificate inventory arrived at about 11:00 PT). I re-read the workflows, `site/` and `grok-dossier/certs/` at fb4c61d. Counts of tracked files (1,675) and of register rows are the same at both commits. I ran no repository code; every statement below was read from a file or from git metadata, with the file named. Things I could not read (branch protection, repository settings, live Actions runs) are marked *unverified*.

**How to read it.**

- Sections 1 and 2 describe what exists. Section 3 is the design. Section 4 is the data model. Section 5 is ergonomics.
- Every finding carries exactly one class: bug, error, issue, problem, concern, dilemma, conflict, gap, hole or blindspot. Finding ids are `AR-nn` (architecture review) and live only in this note until a seat registers them.
- Paths are project-relative. Row and file counts were measured on the tree at fb4c61d with `git ls-files`, `git ls-tree` and a CSV reader.
- Existing design documents are [`docs/SYSTEM_DESIGN.md`](../../docs/SYSTEM_DESIGN.md) (Grok seat, round 5) and [`docs/architecture.md`](../../docs/architecture.md). This note extends them and corrects the counts that have drifted since they were written (section 2.3).
- The repository's hard rules stay in force: direct to main, no required checks, no deletions, labels from the fixed nine, classes from the fixed ten (`AGENTS.md`). The design in section 3 is built to respect them.

## 0. One-screen summary

| Question | Answer, with the evidence in the section named |
|---|---|
| What is it? | A 1,675-file, 57 MB git tree (about 320 commits in three days) holding a claim register, about 36 computation folders, 73 Lean files, five papers, an academic edition in ten formats and a Pages site, written by at least eight AI lanes that all commit to `main` (1.1, 1.2). |
| Where is the canonical data? | In Python string literals: `scripts/gen_tables.py` (1,091 lines, 226 KB) writes `FINDINGS.tsv` (553 rows), `BOUND_ZOO.csv` (126), `ZONES.csv` (80), `PORTALS.csv` (88). Every seat edits that one file, against `ADR 0002` and `AGENTS.md` (1.3, AR-04). |
| How many registers of the same thing? | Findings: five (`FINDINGS.tsv`, `94_gaps_registry.csv` with 1,764 rows, `OPEN_ISSUES_REGISTER.md`, `AUDIT_FINDINGS.tsv`, `neon4-dossier/CLAIMS.md`). Conflicts: four. Claims: four. Statuses and labels do not line up between them (AR-01, AR-02). |
| What is generated and committed? | Dozens of files, including 25 PDFs, 3 ZIPs and 2 XLSX that are rewritten on every rebuild (AR-07). |
| How many Lean projects? | Three Lake projects with two toolchains, one non-Lake shard flow, about twelve loose files compiled by hand-written command lines in `ci.yml`, two files nothing compiles and three byte-identical mirrors (1.6, AR-13 to AR-17). |
| Does CI tell the truth? | Not reliably. Four of five jobs in `ci.yml` carry `continue-on-error: true`, so the workflow badge reflects only the `publication` job (AR-10). |
| What should it become? | One claims model that every register derives from; one build entry point driven by a declared DAG; one Lean workspace manifest; one evidence index for certificates; papers and site rendered from one `facts` file; `OWNERS.toml` with additive contribution rules (3). |
| How to get there safely? | Eleven steps, each additive, each independently revertible, none moving another team's file (3.6). Step 2 (extract the data out of `gen_tables.py`) is the only one that needs a coordinated, single-commit window. |

---

## 1. As-is architecture

### 1.1 Context diagram

Who and what touches the repository. Inside the box is one git tree with one branch.

```mermaid
flowchart LR
  owner["Repository owner<br/>sets scope and rules"]
  ext["External sources<br/>arXiv, OEIS, journals, Lean and Mathlib,<br/>formal-conjectures, erdosproblems.com"]
  seats["AI lanes, all commit to main<br/>GLM atlas, Astra, Neon, MCode, Grok,<br/>Claude lanes, Google AI, Tsotchke"]
  readers["Readers and reviewers<br/>mathematicians, other agents"]
  subgraph repo["One git tree, one branch, direct to main"]
    reg["Registers and claim graph<br/>FINDINGS, BOUND_ZOO, CLAIMS, 93 to 95"]
    comp["Computations and certificates<br/>lab, erdos142-*, neon4, grok, mcode"]
    lean["Lean sources<br/>73 files, 3 Lake projects"]
    pub["Papers and academic edition<br/>papers, white-paper, reports"]
    site["Site sources<br/>site"]
    ci["Seven workflows<br/>ci, pages, grok-*"]
  end
  gh["GitHub Actions and Pages"]
  zen["Zenodo and citation metadata<br/>CITATION.cff, .zenodo.json"]
  owner --> repo
  ext --> comp
  ext --> reg
  seats --> repo
  repo --> ci
  ci --> gh
  gh --> readers
  repo --> zen
  pub --> readers
```

### 1.2 Inventory: where the files are and who writes them

Tracked files per top-level folder at fb4c61d (`git ls-files`; the 186 under `research_notes` are our lane). Ownership is *inferred* from folder names, `AGENTS.md`, `seats/PROVENANCE.md` and the id prefixes in `FINDINGS.tsv`; there is no machine-readable ownership file (AR-12). All 322 commits carry one git author identity (the repository owner's account), so git history cannot tell seats apart (AR-12).

| Folder | Files | Role | Lane (inferred) |
|---|---:|---|---|
| `lab/` | 299 | 36 experiment folders, verifiers, `lab/out/` evidence, `lab/tests/` (105 test functions) | GLM core plus Astra, Neon, Grok folders |
| `erdos142-opus-computation/` | 263 | our code, data, certificates, Lean drafts | Claude Opus lane (ours) |
| `grok-dossier/` | 231 | Grok findings, Lean CI, SAT, pages generator, certs inventory | Grok |
| `research_notes/` | 186 | our notes, ledgers, registers 92 to 99, `reconciled/` | Claude Opus lane (ours) |
| `papers/` | 158 | five-paper suite P1 to P5 and the local-density edition | Grok (suite), Astra (local density), inferred |
| `neon4-dossier/` | 109 | Neon white paper, Lean project, SA certificates, tsotchke bridge | Neon 4 |
| root | 75 | registers, core documents, generators, loose scripts | GLM, shared |
| `scripts/` | 50 | generators, gates, manifests, audits, 20 one-shot patch scripts | shared |
| `mcode-lab/` | 47 | independent solver and cross-check | MCode |
| `seats/` | 46 | per-seat reports, `CONFLICTS.tsv`, merge protocol | shared |
| `docs/` | 38 | standard documents, ADRs, notation, system design | shared |
| `opus-dossier/` | 35 | the other Claude lane: Lean bridges, sources | other Opus lane |
| `tsotchke/` | 32 | repository map and fit matrix | Tsotchke material |
| `white-paper/` | 19 | academic edition, ten formats plus ZIP | GLM, generated |
| `lean/` | 17 | Lake project, cutoff theorems | Astra and GLM, inferred |
| `.github/` | 12 | seven workflows, issue templates | shared |
| `google-ai-search/` | 9 | the Google AI dump and its digest | Google AI lane |
| `site/` | 9 | Pages builder, `live_status.py`, five generated pages | shared |

### 1.3 Data-flow diagram (main lane)

Solid arrows are programs. Dotted arrows are steps a person or an agent does by hand. The box `gen_tables.py` is both the program and the database.

```mermaid
flowchart TD
  subgraph SRC["Sources"]
    ext["External literature and databases"]
    sp["SOURCES.md, LINK_STATUS.tsv,<br/>opus-dossier/sources"]
  end
  subgraph COMP["Computations and proofs, one folder per lane"]
    lab["lab, 36 folders,<br/>replays and lab/out"]
    cert["certificates in six places<br/>codex, neon4, grok, lab, opus, mcode"]
    lean["Lean, 73 files in 21 folders"]
  end
  subgraph HAND["Hand-authored inputs"]
    gen["scripts/gen_tables.py<br/>rows as Python literals"]
    sin["seats/grok-*-findings.tsv<br/>google-ai-search/FINDINGS.tsv"]
    cov["lean-coverage/coverage.tsv"]
    goi["grok-dossier errata, issues, resolutions tsv"]
    prose["ATLAS.md, README.md, AGENTS.md,<br/>white_paper_sources.json"]
  end
  subgraph REG["Registers, committed"]
    f["FINDINGS.tsv 553<br/>BOUND_ZOO.csv 126<br/>ZONES.csv 80, PORTALS.csv 88"]
    conf["seats/CONFLICTS.tsv 53"]
  end
  subgraph DER["Derived views, committed"]
    dd["lab/dedupe.py to lab/out/dedupe.json"]
    sd["make_standard_docs.py to CLAIMS.md,<br/>LIMITATIONS, REPLICATION, docs"]
    lw["lean_wills.py to LEAN_WILLS.md"]
    oi["make_open_issues.py to<br/>OPEN_ISSUES_REGISTER, ERRATA"]
    lc["lean_coverage.py to COVERAGE.md"]
  end
  subgraph PUB["Publications, committed"]
    su["papers/suite: suite_data.py,<br/>build.py, 5 PDFs"]
    wp["build_white_paper.py to white-paper, 10 formats"]
    si["site: build_site.py, live_status.py,<br/>5 HTML pages"]
  end
  rel["pages.yml to _site to GitHub Pages<br/>ci release to SHA256SUMS and attestation"]
  man["make_manifest.py to<br/>MANIFEST.sha256, RELEASE_MANIFEST.sha256"]
  ext --> sp
  lab -.->|"results typed into rows"| gen
  cert -.->|"paths cited in rows"| gen
  gen --> f
  sin --> f
  f --> dd
  conf --> dd
  f --> sd
  dd --> sd
  f --> lw
  f --> oi
  goi --> oi
  cov --> lc
  lean --> lc
  f --> su
  dd --> su
  lc --> su
  lean --> su
  prose --> wp
  f --> wp
  f --> si
  lc --> si
  su --> rel
  wp --> rel
  si --> rel
  f --> man
  su --> man
  wp --> man
```

### 1.4 Data-flow diagram (our lane, registers 92 to 99)

Our lane already works the way the to-be design asks every lane to work: one file per source cluster, a merge program, registers derived from them. The weak links are the missing schema and the free-text cross references to the main registers.

```mermaid
flowchart LR
  subgraph IN["Per-cluster inputs, written once per reader"]
    cl["reconciled/CLUSTER_claims, _gaps, _conflicts, _nulls csv<br/>about 20 clusters"]
    mp["reconciled/X*_map.csv<br/>other lanes, one decision per claim"]
  end
  mc["reconciled/tools/merge_claims.py<br/>merge_gaps.py, finalize_registers.py"]
  subgraph OUT["Registers, committed"]
    r93["93_claims_ledger.csv 1,719<br/>93_CLAIMS.md"]
    r94["94_gaps_registry.csv 1,764<br/>94_gaps_registry.md"]
    r95["95_conflicts_register.csv 569<br/>95_conflicts_register.md"]
    r92["92_merge_log.csv 2,006"]
  end
  rt["reconciled/tools/report:<br/>count_registers, fill_tables,<br/>sync_report_prose, assert_numbers"]
  rep["reports/Erdos 142 Opus research dossier.md"]
  sb["site/build_site.py"]
  idx["site/index.html"]
  pg["pages.yml"]
  cl --> mc
  mp --> mc
  mc --> r93
  mc --> r94
  mc --> r95
  mc --> r92
  r93 --> rt
  r94 --> rt
  r95 --> rt
  rt --> rep
  rep --> sb
  sb --> idx
  idx --> pg
  r93 -.->|"free text ids, no join"| main["FINDINGS.tsv ids"]
```

### 1.5 Who writes what, and what is generated from what

| Output | Generator | Inputs | Committed | Drift check found |
|---|---|---|---|---|
| `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` | `scripts/gen_tables.py` | Python literals in the script; `seats/grok-google-ai-findings.tsv`, `seats/grok-tsotchke-findings.tsv`, `google-ai-search/FINDINGS.tsv` | yes | `ci.yml` lab job: `git diff --exit-code` after regeneration |
| `lab/out/dedupe.json`, `lab/out/coverage.csv` | `lab/dedupe.py` | the registers, `seats/CONFLICTS.tsv`, seat reports | yes | `ci.yml` lab job diff |
| `CLAIMS.md`, `data/MANIFEST.sha256` | `scripts/make_standard_docs.py --claims-and-data` | registers, `dedupe.json` | yes | `ci.yml` lab job diff |
| `LIMITATIONS.md`, `REPLICATION.md`, `PREREGISTRATION.md`, `THIRD_PARTY_NOTICES.md`, `docs/adr/*`, `docs/ai.md`, `docs/threat-model.md`, `.env.example` | `scripts/make_standard_docs.py` | **string literals inside the script** (about 35 KB of prose) | yes | none found |
| `LEAN_WILLS.md` | `scripts/lean_wills.py` | the two registers | yes | `lab/tests/test_lean_wills.py` |
| `grok-dossier/OPEN_ISSUES_REGISTER.md`, `docs/ERRATA.md` | `grok-dossier/tools/make_open_issues.py` | `grok-dossier/*.tsv`, `FINDINGS.tsv`, conflict tables | yes | `grok-novelty-gate.yml --check` |
| `grok-dossier/lean-coverage/COVERAGE.md`, `papers/suite/generated/lean_coverage.md` | `grok-dossier/lean-coverage/lean_coverage.py` | `coverage.tsv`, the `.lean` files | yes | two workflows `git diff` it |
| `papers/suite/generated/*`, `facts.json`, `figures/*` | `papers/suite/tools/suite_data.py` | registers, `dedupe.json`, `lean_sorry_fence_audit`, coverage | yes | `verify_appendices.py`, `check_numbers.py` |
| `papers/suite/E142-P*.md`, `.pdf` | `papers/suite/build.py` (pandoc, XeLaTeX, bibtex, graphviz) | `p*/src`, generated tables | yes | `ci.yml` publication job |
| `white-paper/*` (ten formats, ZIP, manifest) | `scripts/build_white_paper.py`, `finalize_white_paper.py` (fetches URLs) | `ATLAS.md`, registers, `scripts/white_paper_sources.json` | yes | `verify_academic_pack.py --strict-current` |
| `site/index.html`, `papers.html`, `lean.html`, `certificates.html`, `atlas.html` | `site/build_site.py` with `site/live_status.py` | `reports/Erdős 142 Opus research dossier.md`, registers, coverage, certs inventory | yes, and rebuilt again inside `pages.yml` | none after the 11:00 PT change (the committed copy is redundant) |
| `MANIFEST.sha256`, `RELEASE_MANIFEST.sha256` | `scripts/make_manifest.py` | git tree of `HEAD` or the staged index | yes | `lab/tests/test_release_manifests.py` |
| `repo.yaml`, `docs/BUILD_STANDARD_*`, `AUDIT_*` | `audit_build_standard.py`, `Audit-Repo.ps1`, `audit_inventory.py` | the whole tree | yes | informational |
| `93` to `95`, `92_merge_log.csv`, `reports/*.md` (ours) | `reconciled/tools/*` | `reconciled/*.csv` | yes | our own `assert_numbers.py`, `check_tables.py` (not in any workflow) |

The ordering among the first four rows is a hidden DAG. It lives in three places that must agree: the `tables` recipe in `justfile`, step 2 of `CONTRIBUTING.md` and the step order of the `lab` job in `ci.yml`.

### 1.6 Lean: three projects, loose files and the Mathlib lane

```mermaid
flowchart LR
  subgraph P1["Lake project lean/ 4.35.0, no Mathlib"]
    l1["15 libraries and 2 executables<br/>5 srcDir entries point into lab/*<br/>Erdos142Patched not a default target, one sorry"]
  end
  subgraph P2["Lake project neon4-dossier/lean 4.35.0, no Mathlib"]
    l2["Neon4Erdos142, 10 modules<br/>leanchecker, tamper test"]
  end
  subgraph P3["Lake project grok-dossier/lean-ci 4.33.1, Mathlib and formal-conjectures"]
    l3["defaultTargets empty<br/>run_all.sh copies 19 files into work/<br/>and runs lean -o in 4 waves"]
  end
  subgraph P4["No project: grok-dossier/lean-core, 4.35.0"]
    l4["GrokFinite sharded, GrokWitness,<br/>TamperMustFail, run.sh"]
  end
  subgraph LO["Loose files, hand-written command lines in ci.yml"]
    l5["lab/CutoffDoubling, atlas_review_20261130,<br/>astra_heisenberg, comb042_replay,<br/>moonlab/RosenbergAP3"]
  end
  subgraph NO["No workflow compiles them"]
    l6["lean/Debug.lean<br/>lab/astra_heisenberg/OddCoordinates.lean"]
  end
  subgraph SN["Pinned external snapshots"]
    l7["opus-dossier/sources/*.lean, 5 files"]
  end
  subgraph DR["Drafts and mirrors"]
    l8["erdos142-opus-computation/lean_drafts<br/>and scratch_elab, 3 identical pairs"]
  end
  ci1["ci.yml lean-neon4, continue-on-error"] --> P1
  ci1 --> P2
  ci1 --> LO
  ci2["grok-lean-core.yml"] --> P4
  ci3["grok-lean-mathlib.yml<br/>optional, path-filtered,<br/>continue-on-error"] --> P3
  fence["scripts/lean_sorry_fence_audit.py<br/>reads every file by path"] -.-> P1
  fence -.-> P2
  fence -.-> P3
  fence -.-> LO
  fence -.-> SN
  fence -.-> DR
  cov["grok-dossier/lean-coverage<br/>claims to declarations"] -.-> P1
  cov -.-> P2
  cov -.-> P3
  cov -.-> P4
```

| Project | Toolchain | Mathlib | How the files are checked | Gate |
|---|---|---|---|---|
| `lean/` | `leanprover/lean4:v4.35.0` (`lean-toolchain`) | no | `lake build`, `leanchecker`, axiom diff against `lab/out/lean_axioms.log` | informational (`continue-on-error`) |
| `neon4-dossier/lean/` | v4.35.0 | no | `lake build --wfail`, `leanchecker`, negative tamper test must fail | informational |
| `grok-dossier/lean-ci/` | v4.33.1 | pinned, plus formal-conjectures at rev 72c0a46 | `run_all.sh`, then `expect.sh` for the tamper file | optional, path-filtered, `continue-on-error`, 90 min |
| `grok-dossier/lean-core/` | v4.35.0, passed as `+leanprover/lean4:v4.35.0` | no | generated `GrokFinite.lean` in parallel shards, tamper test | runs on every push, no `continue-on-error` |
| loose files in `ci.yml` | v4.35.0 hard-coded in each command | no | one `lean` call per file, `-DwarningAsError=true` | informational |

### 1.7 Build and CI pipeline

Seven workflows. Four fire on every push: `ci`, `grok-lean-core`, `grok-papers-check`, `grok-novelty-gate`. At 322 commits in three days, a push starts four workflows before any path filter applies.

```mermaid
flowchart TD
  push["push to main, pull request,<br/>tag, release, dispatch"]
  push --> ci["ci.yml<br/>41 named steps, 5 jobs"]
  push --> core["grok-lean-core.yml"]
  push --> pap["grok-papers-check.yml"]
  push --> nov["grok-novelty-gate.yml"]
  push -->|"5 path globs"| mlib["grok-lean-mathlib.yml"]
  push -->|"5 path globs"| certs["grok-certs.yml"]
  push -->|"11 path globs"| pages["pages.yml"]
  ci --> j1["publication<br/>verify committed edition and papers<br/>NOT continue-on-error"]
  ci --> j2["lab<br/>dozens of replays in one job<br/>continue-on-error"]
  ci --> j3["cross-platform x3<br/>gen_tables and unit tests<br/>continue-on-error"]
  ci --> j4["lean-neon4<br/>continue-on-error"]
  ci --> j5["release, on release only<br/>SHA256SUMS and attestation<br/>continue-on-error"]
  core --> c1["elan cache, run.sh,<br/>lean_coverage and git diff"]
  pap --> p1["lint_text, check_numbers,<br/>no_sorry_gate, lean_coverage diff"]
  nov --> n1["gen_tables, make_open_issues --check,<br/>novelty_gate, beta ladder replay"]
  mlib --> m1["lake exe cache get,<br/>run_all.sh, expect.sh"]
  certs --> k1["inventory --check,<br/>SA round 2 certificates"]
  pages --> g1["build_site.py, assemble _site,<br/>deploy-pages"]
```

| Workflow | Trigger | Runner and toolchain | Blocking? | Notes |
|---|---|---|---|---|
| `ci.yml` | push, PR, tag, release, dispatch | ubuntu-24.04, windows-2025, macos-15; Python 3.12; Lean via `curl \| sh` of `elan-init.sh` from the master branch | Name says informational. Four of five jobs also set `continue-on-error: true`. | Workflow-level `permissions` grant `pages: write`, `id-token: write`, `attestations: write` to the jobs that do not override them (lab, cross-platform, lean-neon4). |
| `grok-lean-core.yml` | every push, PR | ubuntu-24.04, Lean 4.35.0 | Job name says "required"; nothing in the file enforces it | 30-minute timeout. |
| `grok-papers-check.yml` | every push, PR | Python 3.12, standard library | "required" in its step name | 5-minute timeout. |
| `grok-novelty-gate.yml` | every push, PR | Python 3.12 | "required" per `docs/SYSTEM_DESIGN.md` | Regenerates registers but does not diff them. |
| `grok-lean-mathlib.yml` | dispatch, push on 5 path globs | Lean 4.33.1 plus Mathlib cache | optional | 90-minute timeout, `continue-on-error`. |
| `grok-certs.yml` (new at fb4c61d) | push on 5 path globs | `ubuntu-latest`, `actions/checkout@v4`, `setup-python@v5` | none | Older action versions and an unpinned runner, unlike the rest. |
| `pages.yml` | push on 11 path globs, dispatch | ubuntu-24.04 | none | Builds the site at deploy time, then copies the committed pages and the white-paper folder. |

### 1.8 Manifests and digests

```mermaid
flowchart LR
  head["git tree of HEAD"] --> mm["make_manifest.py"]
  mm --> m1["MANIFEST.sha256<br/>183 KB"]
  mm --> m2["RELEASE_MANIFEST.sha256<br/>183 KB"]
  staged["staged index, --staged"] --> mm
  wpb["build_white_paper.py"] --> m3["white-paper/MANIFEST.sha256<br/>and inner manifest in the ZIP"]
  gm["grok-dossier/MANIFEST.sha256"]
  om["erdos142-opus-computation/MANIFEST.sha256"]
  nm["research_notes/.../MANIFEST.sha256"]
  dm["data/MANIFEST.sha256<br/>from make_standard_docs.py"]
  rel["ci release job:<br/>SHA256SUMS of white-paper and papers/suite,<br/>build provenance attestation"]
  pd["printed artifact digests in the five papers,<br/>pinned to a recorded build revision"]
  nb["grok-dossier/novelty_gate_baseline.txt"]
  m1 -.->|"describes the previous commit"| head
  pd -.->|"read git blobs at the pinned revision"| head
```

At least eight digest sets at four scopes, written by at least four different programs, and no file says which commit each describes. Only `make_manifest.py --check` and `lab/tests/test_release_manifests.py` cross-check two of them.

### 1.9 Claim lifecycle, from "reported" to "kernel-checked"

The states below are the ones the repository already distinguishes (the nine labels in `AGENTS.md`, the six statuses of `grok-dossier/lean-coverage/coverage.tsv`, the five claim tags of `93_claims_ledger.csv`). The diagram draws what happens to a claim; the table after it gives the label and the gate each state has today.

```mermaid
stateDiagram-v2
  [*] --> Reported
  Reported --> Registered : row with id and source
  Registered --> Derived : argument written in the repo
  Registered --> Replayed : independent program reproduces it
  Derived --> Replayed : program confirms the argument
  Replayed --> Certified : exact certificate with replay command
  Derived --> Stated : Lean statement compiles without sorry
  Certified --> Stated : Lean statement compiles without sorry
  Stated --> Partial : some lemmas proved in Lean
  Partial --> KernelChecked : full proof, axioms audited
  Stated --> KernelChecked : finite fact closed by decide
  Registered --> Disputed : conflict row opened
  Disputed --> Registered : conflict resolved
  Registered --> Refuted : counterexample or error found
  Derived --> Refuted : counterexample or error found
  Replayed --> Refuted : replay fails
  Registered --> Superseded : corrected by a later row
  KernelChecked --> Superseded : statement corrected
  Refuted --> [*]
  Superseded --> [*]
  KernelChecked --> [*]
```

| State | Label in `AGENTS.md` | Evidence the state needs | Gate today | Weakness |
|---|---|---|---|---|
| Reported | `reported`, `paper-only`, `unverified` | a source id | none | A claim read from an AI-generated source and a claim read from a refereed paper both say `reported`. |
| Registered | any | an id and a `source` or `evidence` cell | `lab/tests/test_registry_schema.py` checks id, class, label, status values | No check that the evidence path exists or still contains the cited line (AR-20). |
| Derived | `derived` | a derivation in prose or a script | none | |
| Replayed | `computer-assisted` | an independent program with a replay command | the `lab` job, informational | The label also covers a single unreplicated run (for example row `AX13`, "single C++20 implementation"). |
| Certified | `computer-assisted`, sometimes `verified` | a certificate file plus a verifier | six verifiers in six formats | No common certificate format (AR-19). |
| Stated | none (coverage status `statement`) | a sorry-free Lean statement | `lean_coverage.py` checks that the cited name exists | |
| Partial | none (coverage status `partial`) | some Lean lemmas | same | |
| KernelChecked | `proof-checked` | Lean file, theorem, `#print axioms` | fence audit, plus compilation in three different jobs | The Mathlib files are compiled only by an optional job (AR-16). |
| Disputed | any | a row in a conflict table | none | Two conflict tables with different status sets (AR-02). |
| Refuted | any, status `refuted` | the refutation | kept, never deleted (`AGENTS.md` rule 4) | |
| Superseded | any | a `Corrects: ID` row under the corrector's own prefix | none | The link is free text. |

The word `verified` carries two meanings in the registers: "I read the source and the statement is faithful" and "I recomputed it". Row `GR13` records the effect: Raghavan's exponent is `verified` in `FINDINGS.tsv` row `B03` and `reported` in `BOUND_ZOO.csv` row `B001`. The design in section 4 keeps the nine labels and adds an orthogonal `evidence.kind` so the two meanings stop sharing one word.

---

## 2. Problems in the as-is design

Each row names the file, what is wrong, and the fix. A class is one of the ten. Statuses are not assigned; the planner decides.

### 2.1 Several registers of the same thing, and single points of confusion

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| AR-01 | conflict | `FINDINGS.tsv` (553), `research_notes/.../94_gaps_registry.csv` (1,764), `grok-dossier/OPEN_ISSUES_REGISTER.md`, `AUDIT_FINDINGS.tsv` (13), `neon4-dossier/CLAIMS.md`, `seats/*-findings.tsv`, `grok-dossier/FINDINGS_PROPOSED.tsv`; conflicts in `seats/CONFLICTS.tsv` (53), `95_conflicts_register.csv` (569), `seats/grok-google-ai-conflicts.tsv`, `grok-dossier/CONFLICTS_PROPOSED.tsv`; claims in `CLAIMS.md`, `93_claims_ledger.csv` (1,719), `neon4-dossier/CLAIMS.md`, `seats/grok-claims.md` | The same three entities (claim, finding, conflict) are held in at least eleven tables with different columns and different id schemes. The join between our registers and the main ones is free text in `origins` and `glm_finding_ids`. | One claims model; every table above becomes a view or an input (3.2, 4). |
| AR-02 | conflict | status and label columns | Conflict status in `seats/CONFLICTS.tsv` is `open, closed, resolved, refuted, fixed`; in `95_conflicts_register.csv` it is `resolved, open, source-dependent, equivocation, moving-target` (the last three describe the *nature* of the dispute, not its state). Claim strength is `label` (nine values) in `FINDINGS.tsv` and `glm_label`, `claim_tag` (six values: documentary, paper proof, numerical, conjecture, kernel-checked, certificate-checked) and `verify_status` (confirmed, corrected, not-checked, unverified, refuted) in `93`. | `schema/vocab.json` with one list per field; map the others as `nature`, `evidence.kind` and `verification.outcome` (section 4). |
| AR-03 | bug | `scripts/gen_tables.py`, row `GR21` | Id collision: `C01` to `C08` mean three different things in `seats/CONFLICTS.tsv`, `FINDINGS.tsv` (computation rows) and `neon4-dossier/CLAIMS.md`. `FINDINGS.tsv` has 68 id prefixes with no allocation table. | Prefix registry in `OWNERS.toml`; id uniqueness check across all inputs. |
| AR-23 | issue | root | Ten entry documents each carry their own map: `README.md` (21.8 KB), `AGENTS.md` (11.6 KB, says "read README, then ATLAS", a 61 KB file), `INDEX.md`, `llms.txt`, `docs/index.md`, `docs/architecture.md`, `docs/SYSTEM_DESIGN.md`, `papers/suite/README.md`, `white-paper/INDEX.md` and `site/README.md`. The root README never mentions `research_notes/` (0 matches); the `AGENTS.md` repo map omits `grok-dossier/`, `neon4-dossier/`, `lean/`, `papers/`, `white-paper/`, `site/`, `tsotchke/`, `google-ai-search/`, `erdos142-opus-computation/`, `research_notes/` and `reports/`. | One front door (3.1); maps generated. |

### 2.2 Data in code, one hot file, manual steps

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| AR-04 | problem | `scripts/gen_tables.py` (1,091 lines, 226 KB) | The canonical data are Python literals. `CONTRIBUTING.md` step 1 tells every contributor to "add each new finding in `scripts/gen_tables.py`". Every seat edits the same file (row prefixes GR, MC, AX, AAR, ASB, GA, AS, TSFIT all live in it), which contradicts `docs/adr/0002` ("A seat never edits another seat's file") and `AGENTS.md` ("Each seat writes only its own file under `seats/`"). With a commit every few minutes it is the highest-conflict file in the tree. | Extract rows to per-seat files; `gen_tables.py` becomes a loader (step S2). |
| AR-05 | issue | `scripts/register_*.py`, `apply_*.py`, `fix_*.py`, `update_*.py`, `close_*.py`, `record_*.py`, `redact_*.py` (20 files) | One-shot patch scripts that string-replace into `gen_tables.py` or other files (`register_wave7.py` anchors on the final `FINDINGS.tsv` write line; `update_release_030.py` does `edit("VERSION", "0.1.0", "0.3.0")` with `assert n == count`, which fails on any second run). A manual step was turned into a program that cannot be re-run, and stays in `scripts/` next to the real generators. | Delete nothing (rule 7); move to `scripts/history/` with a README once rows live in data files (S2). |
| AR-28 | issue | `scripts/make_standard_docs.py` | About 35 KB of documents (ADR 0001 and 0002, `docs/ai.md`, `threat-model.md`, `operations.md`, `PREREGISTRATION.md`, `.env.example`, `.github/labels.yml` and more) are Python string literals. Editing prose means editing Python, and ADR text exists as a literal and as a committed file. | `templates/*.md` with `{{fact:...}}` placeholders (3.3). |
| AR-20 | hole | `lab/tests/test_registry_schema.py` and the other tests | I found no check that an `evidence` path exists or that a cited `file:line` still holds the cited text. Rows cite `README.md:101`, `ATLAS.md:138-142`, `BOUND_ZOO.csv:49` (row `GR73`); line numbers move with every edit. (Unverified whether `lab/tests/test_audit_dedupe.py` covers it; I read only the first lines of each test.) | Evidence as structured references, checked by `e142 validate` (section 4). |
| AR-24 | concern | the manual steps | Counting the steps a seat does by hand to land one finding and publish it: edit `gen_tables.py` or write a patch script; run `gen_tables.py`, `dedupe.py`, `make_standard_docs.py --claims-and-data` in that order; rebuild the edition (`build_white_paper.py`, then `finalize_white_paper.py`, which needs the network, then `verify_academic_pack.py`); run `make_manifest.py --staged`, `git add` the two manifests and `--check`; run the tests. `just papers` additionally needs pandoc, XeLaTeX, bibtex and graphviz, which are not in `requirements.lock` (unverified whether they are pinned elsewhere). | One command, `e142 build` (3.4). |

### 2.3 Hand-typed numbers

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| AR-08 | issue | `INDEX.md`, `llms.txt`, `docs/DATA_DICTIONARY.md`, `docs/SYSTEM_DESIGN.md`, `AGENTS.md`, `README.md` | Counts and versions typed by hand have drifted. `INDEX.md` lists every file at `v0.1.0` while `VERSION` is `0.5.0`. `llms.txt` says 154 findings, 42 bounds, 60 portals and 12 tests (actual: 553, 126, 88, 105 test functions). `docs/DATA_DICTIONARY.md` says 489 and 115. `docs/SYSTEM_DESIGN.md` says `lab/` has 258 files (299 now) and the Mathlib lane has 16 files; `grok-dossier/lean-ci/run_all.sh --list` prints 19, and the Windows replay receipts cover 17. The D = 51 frontier is stated in 38 Markdown files; "3/13" appears in 83 files; `r_3(211)` in 79. When β₃(52) closes, 38 files need the same edit. | `facts.json` generated from the claims; templates; a stale-phrase check like our `assert_numbers.py` run in CI (3.3). |
| AR-29 | issue | `AGENTS.md` | "Current frontier" is 20 bullets of results typed into the file that every agent reads first, and the text "CI runs `gen_tables.py`, `lab/analysis.py`, and the tests" describes a CI that now runs dozens of replays. The section most likely to go stale is the one with the least protection. | Replace with a generated `docs/STATUS.md` and a link (S9). |
| AR-30 | issue | version in 5 places | `VERSION`, `CITATION.cff`, the `v0.5.0` strings in `README.md`, per-file versions in `INDEX.md`, paper front matter. `repo.yaml` item A08 says "a single version source". `update_release_030.py` is the one-shot that bumped them. | One `VERSION`; others rendered at build. |

### 2.4 Cycles and ordering hazards

```mermaid
flowchart LR
  head["commit HEAD"] --> mf["make_manifest.py"]
  mf --> man["MANIFEST.sha256"]
  man -->|"committed in HEAD plus 1"| head2["next commit"]
  head2 -.->|"manifest is already stale"| man
  pap["papers print artifact digests<br/>at a pinned revision"] --> blobs["git blobs at that revision"]
  blobs --> pap
  reg["registers"] --> cm["CLAIMS.md, generated"]
  cm --> tst["test_registry_schema reads CLAIMS.md<br/>to validate the registers"]
  tst --> reg
  reg2["register rows cite README.md:101"] --> prose["README and ATLAS quote the registers"]
  prose --> reg2
  g1["suite_data.py"] --> gen2["papers/suite/generated"]
  g2["lean_coverage.py"] --> gen2
```

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| AR-06 | problem | `scripts/make_manifest.py`, `CONTRIBUTING.md` step 4 | Build cycle: the default mode hashes the tree of `HEAD`, so the manifest committed in the next commit describes the previous one. `--staged` works around it with a three-command ritual. At the start of my pass `git status` showed 16 modified, uncommitted files including both `MANIFEST.sha256` and `white-paper/MANIFEST.sha256`; that is work in progress by another lane, so it illustrates the ritual rather than proving a stale manifest. | Manifests describe *inputs* of a build (hash of source files) and are produced at release time, not committed per push (S8). |
| AR-31 | concern | `papers/suite/tools/*`, `scripts/paper_snapshot.py` | The five papers print digests of repository files "pinned to a recorded build revision" and read the Git blobs of that revision, so a paper build depends on repository history and on an environment variable (`E142_STAGED_SUITE`) that stages the suite to avoid reading itself. It works, but it is not hermetic and a shallow clone fails (`ci.yml` therefore uses `fetch-depth: 0`). | Build from a `facts.json` plus input hashes; stop depending on history (S7). |
| AR-32 | concern | `lab/tests/test_registry_schema.py` | The test reads `CLAIMS.md`, which is generated from the registers it is testing, to check that the registers are preserved cell by cell. A bug common to the generator and the reader passes. | Test the registers against `schema/*.json` directly; keep the round-trip test as a second check. |
| AR-33 | concern | `papers/suite/generated/` | Two generators write into one folder (`suite_data.py` and `lean_coverage.py`). Which one owns a file is learned by reading both. | One writer per folder; declare it in `build.toml`. |
| AR-34 | issue | registers and prose | Citation cycle: register rows cite prose by line number (`README.md:101`) and prose quotes register numbers. Either side edited alone breaks the other, and nothing detects it (AR-20). | Cite by id, not by line. |

### 2.5 Committed artifacts that should be built

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| AR-07 | problem | `white-paper/ERDOS_142_ATLAS.{pdf,zip,xlsx,html,md,txt,csv,json,xml,yaml}` (11.0 MB for the folder), `papers/suite/E142-P*.pdf` (5), `papers/local-density/*` (ten formats), `site/*.html` (5), `lab/out/dedupe.json` (805 KB), `CLAIMS.md` (240 KB), `LEAN_WILLS.md` (70 KB), `AUDIT_INVENTORY.csv` (1,643 rows) | The tree tracks 25 PDFs (10 MB), 3 ZIPs (3.4 MB), 2 XLSX and 11 `.xz`/`.gz` blobs (7 MB), many of them regenerated artifacts. Commit `134cdbc` (the pack rebuild) changed 11 files by 1,140 lines in each direction and rewrote the 4.2 MB PDF, the 2.9 MB ZIP and the XLSX. Every rebuild adds a full binary blob to history and makes `git diff` useless for review. | Build in CI; publish as Pages artifact and release assets; keep only frozen release copies under tags. Keep the small text views during migration (S7, S8). |
| AR-09 | issue | `site/build_site.py`, `grok-dossier/pages/build.py`, `site/live_status.py`, `pages.yml` | Two Pages builders exist. The Grok one (`just pages`, output `_site`) is not deployed; the other is. At fb4c61d the workflow rebuilds `site/*.html` at deploy time *and* the same files are committed, so either copy can be stale; the 11-entry `paths:` list in `pages.yml` must be kept in step with the builder's inputs by hand. | One builder; it prints its own input list; run the workflow on every push to `main` (it takes about a minute) or generate `paths` from `--print-inputs` (S7). |
| AR-26 | issue | root | Eight loose scripts and assets at the root (`build_report.py`, `half_extension.py`, `half_extension.json`, `half-extension.png`, `period19.py`, `plot_halves.py`, `verify_halves.py`, `tsotchke_repos.py`) and two older pack files (`Erdos-142-research.pdf`, `Erdos-142-research-packet.zip`). `just halves` depends on a script at the root. | Move behind a `lab/` folder in a later wave once their owner agrees; leave a pointer (rule 7). |
| AR-25 | concern | `.git/` | The `.git` directory holds at least ten scratch exports of the tree (`atlas-academic-b357ca2` alone is 112 MB; others: `atlas-checklist-z`, `atlas-release-037`, `comb044-proof`, `atlas-verified-54d2892`, ...). They are not part of the repository, but any search that ignores git semantics finds stale copies of live files (my first grep found `reconciled/tools/*.py` inside `.git/atlas-academic-b357ca2`). | The owner or the tool that made them removes them; this pass does not touch them. |

### 2.6 CI, permissions and honesty

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| AR-10 | issue | `.github/workflows/ci.yml` | `continue-on-error: true` on four of five jobs (`lab`, `cross-platform`, `lean-neon4`, `release`). By GitHub's documented semantics a failed job with this flag does not fail the run, so the badge in `README.md` follows only the `publication` job. `AGENTS.md` rule 5 and `CONTRIBUTING.md` say "a red run is a finding, not a barrier"; the repository's answer was to make red unreachable. *Documented behaviour, not observed in a live run.* | Let jobs fail truthfully; keep them non-blocking by *not* configuring branch protection (S4). |
| AR-35 | dilemma | rule 5 against drift | Rule 5 (direct to main, no required checks, no blocking hooks) is a deliberate choice. It is also why generated files drift (AR-06, AR-07) and why a hot file collides (AR-04). Either accept the drift and detect it later, or add friction the rule forbids. | Keep rule 5; add non-blocking local help (`e142 doctor`, an optional pre-push that prints, never fails) and a truthful red CI. |
| AR-36 | conflict | `docs/SYSTEM_DESIGN.md` section 5, three `grok-*` workflows | The docs and step names say "(required)"; rule 5 says nothing is required. Whether branch protection enforces anything is *unverified*. | State the policy once, in `OWNERS.toml` or `docs/policy.md`, and remove the word from workflow names. |
| AR-11 | concern | `ci.yml`, `grok-certs.yml`, `pages.yml` | Workflow-level `permissions` in `ci.yml` grant `pages: write`, `id-token: write`, `attestations: write` to the jobs that run repository code and that do not override them. Actions are pinned by mutable tags, and two workflows use older tags than the rest (`checkout@v4`, `setup-python@v5` against `@v7`). Three workflows install elan by piping `elan-init.sh` from the `master` branch to `sh`. `grok-certs.yml` runs on `ubuntu-latest` although `repo.yaml` item B02 notes runner images as pinned. | `contents: read` by default; write permissions only on the publish job; pin actions by commit SHA; cache a pinned elan. |
| AR-21 | blindspot | `ci.yml` lab job | One job, serial, dozens of replay commands, no timeout set, no cache. A failure is found by reading a long step log; there is no per-replay status and no schedule for the slow ones. | Matrix by evidence kind, with timeouts and caches (3.5). |
| AR-37 | issue | `grok-dossier/tools/no_sorry_gate.py`, `scripts/lean_sorry_fence_audit.py` | Two different programs gate `sorry`: one in `grok-papers-check.yml`, one in the `lab` job and in `suite_data.py`. They can disagree. | One audit, two callers. |
| AR-38 | issue | `lean_coverage.py` and others | Several checks run more than once per push: `gen_tables.py` in `ci.yml` (lab and three OS), `grok-novelty-gate`; `lean_coverage.py` in `grok-lean-core` and `grok-papers-check`. | One `e142 check` that every workflow calls for the part it owns. |

### 2.7 Lean

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| AR-13 | problem | 73 tracked `.lean` files in 21 folders | Three Lake projects (`lean/`, `neon4-dossier/lean/`, `grok-dossier/lean-ci/`, the last with `defaultTargets = []` and sources copied in from other folders), one non-Lake flow (`grok-dossier/lean-core/`), about twelve loose files compiled by hand-written `lean` command lines in `ci.yml`, five pinned external snapshots. There is no single list of "every Lean file, its project, toolchain and how it is checked". `lean/lakefile.toml` also points five libraries into `lab/*` with `srcDir`. | `lean/LEAN_MANIFEST.toml` generated from the tree (3.5, S6). |
| AR-14 | issue | toolchain strings | Lean 4.35.0 is written into two `lean-toolchain` files and, as `+leanprover/lean4:v4.35.0` or an elan install argument, on 7 lines of `ci.yml`, 2 of `grok-lean-core.yml` and 4 of `grok-dossier/lean-core/run.sh` (15 places); 4.33.1 is in `grok-dossier/lean-ci/lean-toolchain`. Changing the toolchain means editing every one of them. | Read the toolchain from the workspace manifest; one place. |
| AR-15 | hole | `lean/Debug.lean`, `lab/astra_heisenberg/OddCoordinates.lean` | I found no workflow, lakefile or run script that names these two files (a name search over `.github/workflows/*.yml`, both lakefiles, `run_all.sh`, `run.sh`, `scripts/verify_frontier_lean.py`; a transitive import was not ruled out). They are tier `proved` in the fence audit simply because they contain no `sorry`. | Manifest decides: compiled, retired or draft. |
| AR-16 | issue | `scripts/lean_sorry_fence_audit.py`; `grok-lean-mathlib.yml` | The fence audit puts a file in tier `proved` when it has no `sorry`, `admit`, `axiom` or `native_decide`; it does not compile it. The Mathlib-dependent files (17 to 19 of them, including the ones behind `Opus142*`, `FV142*`, `GrokThm55`) are compiled only by an optional, path-filtered, 90-minute job with `continue-on-error`. A `proof-checked` label on those rows has no routine gate. | Tier means "compiled in the last green run of the Mathlib job"; record the receipt (toolchain, Mathlib revision, file hash) in the evidence index (S5, S6). |
| AR-17 | issue | `erdos142-opus-computation/lean_drafts/scratch_elab/` | `FV142BridgeA`, `FV142BridgeB` and `FV142Variants` are byte-identical to the files one folder up (equal blob hashes). The fence list carries separate sorry caps for each copy (1 and 1, 7 and 7). | Our lane's folder; the manifest marks mirrors and the audit counts them once. |
| AR-39 | concern | `lean/lakefile.toml` | `Erdos142Patched` (one `sorry`, the open formula conjecture) is a library but not a default target, so it is the only file in the project that `lake build` skips; `CutoffDensity` is a library whose `srcDir` is `../lab/atlas_review_20261130` and is also outside the default targets. A new library has to be added to `defaultTargets` by hand. | Manifest-driven target list. |

### 2.8 Certificates, ownership, our own lane

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| AR-19 | gap | six folders | Certificates live as `erdos142-codex-computation/*.json`, `lab/cutoff22-future/cutoff22.ap4.xz` (3.6 MB), `lab/astra_prefix_crosscheck/cutoff39.tsv`, `grok-dossier/lab/verified_sat/results.jsonl` (312 LRAT receipts), `neon4-dossier/lab/results/sa_round2_cert_N*.json`, `lab/astra_lasserre2/*.json`, `erdos142-opus-computation/plateau_d19/out/*.gz` and `delta_d2rb/results.json`, each with its own verifier and no shared fields. `grok-dossier/certs/inventory.tsv` (new at fb4c61d, 7 rows, columns `id, claim, kind, label, evidence, note`) is the first inventory and covers two families. | Extend that file into the evidence index (3.2, S5). |
| AR-12 | gap | no `OWNERS` or `CODEOWNERS` file | Seat ownership is prose in `AGENTS.md` and `seats/PROVENANCE.md`; 322 commits share one git author name, so history cannot confirm that a seat stayed in its own folders. | `OWNERS.toml` with path globs and id prefixes, checked by `e142 check` and informational only (S9). |
| AR-22 | gap | registers 92 to 95 | No JSON Schema or test in the root suite covers them; they are checked only by our lane's scripts (`assert_numbers.py`, `check_tables.py`), which no workflow runs. The ids (`E142-C-`, `E142-G-`, `E142-X-`, `XOO-G-`) have no machine link to `FINDINGS.tsv` ids. | Section 4 maps every column; S8 ingests the registers as a seat. |
| AR-40 | blindspot | repository settings | Whether branch protection, required status checks, Pages source and Zenodo webhooks are configured as the documents describe is *unverified*: it needs the GitHub settings, which I did not read. | The owner confirms; the policy file records the answer. |

---

## 3. To-be architecture

### 3.1 Design principles

1. **One fact, one place.** A number, a status or a bound is stored once, as a claim. Every table, paper line and page that shows it is rendered from there.
2. **Additive by default.** A contribution is a new file or a new row in the contributor's own file. Nobody edits another seat's file; corrections are new rows that point at the old ones (`Corrects: ID`), which is the rule `AGENTS.md` already states.
3. **Data is data.** Rows, prose and templates live in data files, not in Python string literals.
4. **Evidence is a first-class object.** A label is allowed only if an evidence object of the right kind backs it, and the check is mechanical.
5. **Generated means reproducible.** A generated file is either not committed (built in CI and published) or committed with a header, a declared generator and a drift check.
6. **One build entry point.** A declared DAG (`build.toml`), one command, the same command locally and in CI, on Windows PowerShell and POSIX.
7. **CI reports truthfully and never gates.** Red means something is red. Nothing is configured as required, which keeps rule 5.
8. **Never delete.** Refuted, superseded and withdrawn rows stay with a status (rule 4).
9. **Hermetic where cheap.** Inputs are files and pinned toolchains. Network access (link refresh) is a separate, explicit target.
10. **Front door first.** A newcomer reaches a working check, a status page and the claim they care about within five minutes (section 5).

### 3.2 Module boundaries

```mermaid
flowchart TD
  subgraph L0["Data, owned by seats, append-only"]
    c["claims/SEAT/*.tsv<br/>claims, findings, conflicts, decisions"]
    e["evidence/index.tsv<br/>and certificate files in place"]
    t["claims/taxonomy: zones, portals, vocab"]
  end
  subgraph L1["Library, owned by the atlas seat"]
    s["schema/*.json"]
    r["tools/e142: registry, validate, merge"]
  end
  subgraph L2["Derivations, pure functions of L0 and L1"]
    f["facts.json"]
    v["legacy views: FINDINGS, BOUND_ZOO,<br/>93 to 95, CLAIMS, LEAN_WILLS"]
    g["graph: dedupe, coverage, conflicts"]
  end
  subgraph L3["Renderers"]
    tp["templates and papers"]
    st["site"]
    ed["academic edition"]
  end
  subgraph L4["Verification and release"]
    rp["replay of certificates"]
    ln["Lean workspace"]
    rl["release: Pages artifact, assets, SHA256SUMS, attestation"]
  end
  c --> r
  e --> r
  t --> r
  s --> r
  r --> f
  r --> v
  r --> g
  f --> tp
  f --> st
  f --> ed
  v --> st
  e --> rp
  ln --> rp
  rp --> r
  tp --> rl
  st --> rl
  ed --> rl
```

| Module | Owns | Inputs | Outputs | Rule |
|---|---|---|---|---|
| `claims/<SEAT>/` | a seat's claims, findings, conflicts, decisions | the seat's own work | rows | only that seat writes there |
| `claims/taxonomy/` | ten classes, nine labels, five statuses, zones, portals | the owner | `vocab.json`, `zones.tsv`, `portals.tsv` | changed only by the owner or the atlas seat |
| `schema/` | JSON Schemas | the data model | validation | versioned; additive changes only |
| `evidence/` | `index.tsv`, certificate files | seats | an index row per certificate (extends `grok-dossier/certs/inventory.tsv`) | an index row never points outside the repository |
| `tools/e142/` | the library and the CLI | everything above | all derivations | standard library only, runs under `py -3.12` and `python3` |
| `lean/` | one workspace and `LEAN_MANIFEST.toml` | every `.lean` file | receipts | one place for toolchains |
| `templates/` | prose with `{{fact:...}}` | `facts.json` | `docs/*`, README parts, paper snippets | no numbers typed in a template |
| `OWNERS.toml` | seat, path globs, id prefixes, allowed targets | the owner | a check, never a gate | informational |

### 3.3 One claims model, one facts file, templates

Every register becomes a view of the model in section 4. Legacy paths keep working: `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv`, `CLAIMS.md`, `LEAN_WILLS.md` and registers 93 to 95 are produced by the generator at the same paths with a `GENERATED` header and the same columns, so scripts that read them do not change.

`facts.json` is the single source for every number a document quotes. Each fact has an id, a value, a unit or a rational, the claim it comes from and the evidence kinds behind it. A template writes `{{fact:beta3.exact_through}}` instead of `51`. A CI check scans committed prose for numbers that match a fact but are not templated, and for stale phrases from a deny list (the same idea as our `reconciled/tools/report/assert_numbers.py`).

### 3.4 One build entry point

A single standard-library program, `tools/e142.py`, driven by `build.toml`. `just` stays as a thin alias list.

```mermaid
flowchart LR
  doc["e142 doctor<br/>tools and versions"] --> val["e142 validate<br/>schemas and ids"]
  val --> mrg["e142 merge<br/>claims to one table"]
  mrg --> fct["facts.json"]
  mrg --> vws["legacy views"]
  mrg --> grp["claim graph"]
  fct --> doc2["templates to docs"]
  fct --> pap["papers"]
  fct --> sit["site"]
  fct --> edt["academic edition"]
  vws --> sit
  grp --> sit
  rpl["e142 replay<br/>one job per evidence kind"] --> mrg
  lnw["e142 lean<br/>core and Mathlib"] --> rpl
  doc2 --> chk["e142 check<br/>drift, stale phrases, ownership report"]
  pap --> chk
  sit --> chk
  edt --> chk
  chk --> rel["e142 release<br/>Pages artifact, assets, SHA256SUMS"]
```

`build.toml` fields (sketch): `[target.NAME]` with `inputs` (globs), `outputs` (paths), `cmd`, `needs` (other targets), `tier` (`fast`, `slow`, `network`), `committed` (true during migration). The runner checks that a target writes only its declared outputs and that two targets never declare the same output (this removes AR-33). `e142 build` computes a hash of the inputs, skips a target whose hash matches the last run, and prints one line per target.

### 3.5 CI, Lean and certificates in the to-be design

```mermaid
flowchart TD
  push["push to main"] --> chk["check, under 5 minutes<br/>validate, drift, facts, stale phrases, fast lint"]
  push --> lcore["lean-core, every push<br/>core workspace, tamper test"]
  push -->|"path filter from build.toml"| rep["replay matrix<br/>one job per evidence kind"]
  push -->|"path filter or nightly"| lml["lean-mathlib<br/>pinned cache, receipts"]
  push --> pub["publish, on main<br/>build site, papers, edition,<br/>upload Pages artifact"]
  tag["tag or release"] --> rel["release<br/>SHA256SUMS, attestation,<br/>frozen paper and edition assets"]
  chk --> sum["status summary page<br/>truthful red and green,<br/>nothing required"]
  lcore --> sum
  rep --> sum
  lml --> sum
  pub --> sum
```

- **Permissions.** `contents: read` at workflow level; `pages: write` and `id-token: write` only on `publish`; `attestations: write` only on `release`. Actions pinned by commit SHA with a comment giving the tag.
- **Honest status, no gating.** No `continue-on-error`. Branch protection is never configured (rule 5). A summary job prints which claims changed label in the push.
- **Lean workspace.** One `lean/lakefile.toml` as the workspace root requiring two packages: `core` (no Mathlib) and `mathlib` (Mathlib and formal-conjectures). The two packages keep their own `lean-toolchain` until Mathlib publishes a revision on the core toolchain; at that point they merge. This note does not assume that revision exists. `LEAN_MANIFEST.toml` is generated from the tree and lists, per file: package, toolchain, tier (`compiled`, `draft`, `snapshot`, `mirror`), expected `sorry` count, `#print axioms` allow-list and the receipt of the last compile (toolchain, Mathlib revision, source hash). `lean_sorry_fence_audit.py` and `no_sorry_gate.py` become two reports over this one manifest.
- **Certificates.** `evidence/index.tsv` generalises `grok-dossier/certs/inventory.tsv`: `id, kind, claims, path, sha256, verifier, replay, toolchain, valid_range, result, checked_at`. The existing certificate files do not move; the index points at them. A *common format* is required only for new certificates (a small JSON header `{kind, claim_ids, inputs, outputs, verifier, replay, valid_range}` followed by the payload) and for adapters that write the header for old ones.

### 3.6 Migration path

Each step is independent of the others in the sense that its failure or revert leaves everything else working. "Does not touch" is the list of files other lanes own. Steps S0 to S4 and S6 to S9 are additive; S2 needs one agreed window.

```mermaid
flowchart LR
  s0["S0 vocabularies<br/>and read-only validator"] --> s1["S1 facts.json<br/>and stale-phrase check"]
  s0 --> s2["S2 extract data from gen_tables.py<br/>round-trip identical"]
  s2 --> s3["S3 build.toml<br/>and e142 runner"]
  s3 --> s4["S4 truthful CI"]
  s2 --> s5["S5 evidence index"]
  s5 --> s6["S6 Lean manifest<br/>and workspace"]
  s1 --> s7["S7 templates, one site builder,<br/>stop committing binaries"]
  s3 --> s7
  s2 --> s8["S8 ingest registers 92 to 95<br/>as a seat, manifests at release"]
  s5 --> s8
  s0 --> s9["S9 OWNERS.toml, STATUS.md,<br/>front door"]
  s7 --> s9
```

| Step | What | Touches | Does not touch | Done when | Rollback |
|---|---|---|---|---|---|
| S0 | `schema/vocab.json` with the ten classes, nine labels, five statuses, conflict status and nature; `tools/e142.py validate` reads every register and reports violations, writes nothing | new files only | every register and generator | `e142 validate` runs in under 30 s and lists the AR-02 mismatches | delete the new files |
| S1 | `facts.json` generated from the registers; `e142 check` lists committed prose that restates a fact without a template | new files only | all prose | the D = 51 frontier is a fact; the check lists the 38 files | delete the new files |
| S2 | Move the row literals of `gen_tables.py` into `claims/<SEAT>/*.tsv`, mechanically and losslessly; `gen_tables.py` reads them; a round-trip test proves the four registers are byte-identical | `scripts/gen_tables.py`, new `claims/` | seat reports, papers, `lab/out` | `git diff --exit-code` on the four registers after regeneration; announce a short freeze (about 15 minutes) because other lanes edit the file | restore the old script from git |
| S3 | `build.toml` and `tools/e142.py build`; `justfile` recipes call it; same order as today | `justfile`, new files | scripts keep working | `e142 build tables` equals `just tables` | revert `justfile` |
| S4 | CI hygiene: drop job-level `continue-on-error`, least-privilege permissions, pin actions, split the `lab` job into a matrix, one `no sorry` audit | `ci.yml`, `pages.yml` (shared); edits to the `grok-*.yml` files are proposed to the Grok seat | the checks themselves | a deliberately failing replay turns its job red and nothing else | revert the workflow edit |
| S5 | `evidence/index.tsv` extending the Grok inventory with every certificate family listed in AR-19; adapters, no file moves | new files, `grok-dossier/certs/inventory.py` read-only | all certificate files | each index row replays with `e142 replay ID` | delete the index |
| S6 | `lean/LEAN_MANIFEST.toml` generated from the tree; the workspace root `lakefile.toml`; AR-15 files assigned a tier; mirrors marked | `lean/`, workflow files | other lanes' `.lean` sources | every `.lean` file has exactly one manifest row and `lake build` of the workspace is green | revert `lean/` |
| S7 | Templates for the generated documents; one Pages builder; `site/*.html`, `white-paper/*` and the paper PDFs built in CI and published as artifacts; frozen copies only under release tags | `scripts/make_standard_docs.py`, `site/`, `pages.yml`, `.gitignore` | paper sources, `papers/local-density/` | the live site is identical in content, `verify_academic_pack` runs on the CI build | restore the committed files from git history |
| S8 | Ingest registers 92 to 95 as seat `CLAUDE` in the claims model (aliases keep `E142-C-` ids); manifests produced at release time from inputs | new loader, `make_manifest.py` | our `reconciled/*.csv` inputs | `e142 validate` passes on the ingest; `MANIFEST.sha256` no longer shows as modified after a commit | drop the loader |
| S9 | `OWNERS.toml` with seat, globs and prefixes; generated `docs/STATUS.md`; `AGENTS.md` links to it instead of restating the frontier; one front door | `AGENTS.md` (an edit proposed to the owner), new files | other seats' folders | `e142 check` prints an ownership report; no number in `AGENTS.md` | revert the edit |
| S10 | Retire one-shot scripts into `scripts/history/` and the root loose files into `lab/` with pointers | `scripts/`, root | evidence | `just` and CI still green | `git mv` back |

Why S2 is the only risky step: `scripts/gen_tables.py` is edited by several lanes within the hour (the previous six commits before my read include table regeneration). A round-trip test and a short announced window make it safe; the old script stays in git as the rollback.

### 3.7 Interfaces

| Interface | Shape | Used by |
|---|---|---|
| `e142 <cmd>` | `doctor, validate, merge, build [target], check, replay ID, lean [core\|mathlib], site, release`; exit 0 on success, 1 on a report; `--json` for machines | humans, CI, agents |
| `claims/<SEAT>/*.tsv` | columns of the claim, finding, conflict tables in section 4; one file per topic or date; header row mandatory | seats |
| `evidence/index.tsv` | columns in 3.5 | seats, replay, papers |
| `facts.json` | `{id: {value, claim, evidence_kinds, label}}` | templates, site, papers |
| `build.toml` | targets as in 3.4 | `e142`, CI |
| `OWNERS.toml` | `[seat.GROK] paths = [...]; prefixes = [...]` | `e142 check` |
| legacy views | same paths and columns as today, `GENERATED` header | existing scripts, readers |

---

## 4. Data model

### 4.1 Entities and relationships

The model is consistent with the claim schema in `AGENTS.md` (`id, class, zone, finding, evidence, next, status, label`, plus `object, shape, author_year, source` for a bound; script, command and hashes for a computation; Lean file, theorem and axiom output for a formal claim) and with registers 92 to 95.

```mermaid
erDiagram
  SEAT ||--o{ CLAIM : authors
  SEAT ||--o{ FINDING : authors
  SOURCE ||--o{ EVIDENCE : cited_by
  CLAIM ||--o{ EVIDENCE : backed_by
  CERTIFICATE ||--o{ EVIDENCE : provides
  LEANDECL ||--o{ EVIDENCE : provides
  CLAIM }o--o{ CLAIM : corrects_or_supersedes
  FINDING }o--o| CLAIM : concerns
  FINDING }o--o{ FINDING : corrects
  CONFLICT }o--|{ CLAIM : sides
  DECISION }o--o| CLAIM : about
  DECISION }o--o| CONFLICT : resolves
  ZONE ||--o{ FINDING : lens
  PORTAL }o--|| ZONE : adjacent
  ARTIFACT ||--o{ CERTIFICATE : stored_as
  ARTIFACT }o--|| RELEASE : hashed_at
  FACT }o--|| CLAIM : derived_from
  SEAT {
    string prefix PK
    string model
    string lane
    string owned_paths
  }
  SOURCE {
    string id PK
    string kind
    string ref
    string tier
    date retrieved
    string sha256
  }
  CLAIM {
    string id PK
    string statement
    string kind
    string object
    string label
    string status
    string falsifier
    string fingerprint
    string seat FK
  }
  EVIDENCE {
    string id PK
    string claim FK
    string kind
    string ref
    string checked_by
    date checked_at
    string valid_range
    bool recomputed
  }
  CERTIFICATE {
    string id PK
    string kind
    string path
    string sha256
    string verifier
    string replay
    string toolchain
    string result
  }
  LEANDECL {
    string file PK
    string declaration
    string toolchain
    string mathlib_rev
    string axioms
    int sorry_count
    string tier
  }
  FINDING {
    string id PK
    string class
    string zone FK
    string title
    string severity
    string next
    string status
    string seat FK
  }
  CONFLICT {
    string id PK
    string topic
    string status
    string nature
    string resolution
    string withdrawn_by
  }
  DECISION {
    string id PK
    string kind
    string verdict
    string outcome
    string reason
  }
  ZONE {
    string name PK
    string lens
    string yield
  }
  PORTAL {
    string domain PK
    string tunnel
    string distance
    string type
  }
  ARTIFACT {
    string path PK
    string sha256
    string generator
  }
  RELEASE {
    string tag PK
    string commit
  }
  FACT {
    string id PK
    string value
    string label
  }
```

### 4.2 Column mapping, so nothing is lost

| Existing column | Becomes | Note |
|---|---|---|
| `FINDINGS.tsv` `id, class, zone, finding, evidence, next, status, label` | `FINDING.id, class, zone, title, evidence refs, next, status`; `label` goes to the linked claim when the row asserts one | rows with no mathematical assertion (bugs, gaps) have no claim |
| `BOUND_ZOO.csv` `id, object, bound, author_year, type, shape, label, source` | a `CLAIM` with `kind = bound`, `bound.object, bound.shape, bound.type, bound.author_year`, `evidence.kind = source` | `type` is one of `upper, lower, exact, two-sided, bounded-difference, theorem, bounds, ...` today (12 values, see below) |
| `seats/CONFLICTS.tsv` `id, claim_a, claim_b, type, status, resolution` | `CONFLICT` with `nature = type`, `status` mapped as below | `claim_a`, `claim_b` become `sides` |
| `93_claims_ledger.csv` `global_id` | `CLAIM.id`; `merged_from` becomes `aliases` | |
| `dedup_key` | `CLAIM.fingerprint` | already structured as `TYPE|k|key|author|shape` |
| `statement`, `qualifier` | `CLAIM.statement`, `CLAIM.regime` | |
| `claim_tag` (documentary, paper proof, numerical, conjecture, kernel-checked, certificate-checked) | `EVIDENCE.kind` (`source`, `source`, `run`, none and `claim.kind = conjecture`, `lean`, `certificate`) | the six tags are evidence kinds, not strengths |
| `glm_label` | `CLAIM.label` | same nine values |
| `verify_status` (confirmed, corrected, not-checked, unverified, refuted) | `DECISION.outcome` on a `DECISION` of kind `verification` | `corrected` also writes a `corrects` link |
| `correction_note` | `DECISION.reason` | |
| `sources` | `EVIDENCE` rows of kind `source` and `SOURCE.id` | |
| `where_in_dossier`, `clusters` | `CLAIM.locations`, `CLAIM.tags` | |
| `falsifier` | `CLAIM.falsifier` | |
| `other_models` | `DECISION` rows of kind `cross-model` | |
| `94_gaps_registry.csv` `global_id, class, title, detail, origins, status, next_step, linked_subproblems, glm_finding_ids, clusters, severity, severity_reason` | `FINDING.id, class, title, detail, aliases (origins and glm_finding_ids), status, next, links.subproblems, tags, severity, severity_reason` | the ten classes and five statuses already agree with `FINDINGS.tsv` |
| `95_conflicts_register.csv` `global_id, topic, side_a, side_b, resolution, status, evidence, withdrawn_by, origins` | `CONFLICT.id, topic, sides (text plus claim refs once known), resolution, status in {open, resolved}`, `nature in {source-dependent, equivocation, moving-target, ...}`, `evidence`, `withdrawn_by`, `aliases` | `resolved` to `resolved`; `open` to `open`; the other three to `nature` and `status = open` unless a resolution is written |
| `92_merge_log.csv` `verdict` (agree, partly, disagree, unverifiable, error-in-model, new-to-us), `decision` (adopted, not adopted, open) | `DECISION.verdict`, `DECISION.outcome` of kind `cross-model` | |
| `grok-dossier/certs/inventory.tsv` `id, claim, kind, label, evidence, note` | `CERTIFICATE` rows of the evidence index | `kind` values `witness, cake_lpr, computer-assisted, unchecked` become `certificate.kind` |
| `grok-dossier/lean-coverage/coverage.tsv` `id, source, statement, status, lean, since, note` | `LEANDECL` rows and a `coverage` view; `status` in `proved, decide, partial, statement, open, not formalizable` | the lifecycle states of 1.9 |

Controlled values, from the repository as it is (counts at fb4c61d):

- class: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot (`FINDINGS.tsv`: gap 139, error 100, issue 97, blindspot 49, concern 46, problem 46, conflict 31, bug 23, hole 13, dilemma 9).
- label: verified, proof-checked, paper-only, computer-assisted, conjecture, speculation, reported, derived, unverified.
- status: open, fixed, accepted, refuted, unknown (`FINDINGS.tsv`: open 380, fixed 101, accepted 59, refuted 12, unknown 1).
- bound `type` today has 12 values (exact, upper, bounded-difference, two-sided, lower, theorem, bounds, finite ratio, sandwich, exact asymptotic, exact-partial, window); the model keeps them as an open list in `vocab.json`.

### 4.3 Invariants the validator enforces

| Id | Invariant |
|---|---|
| I1 | Ids are globally unique across all inputs; a legacy id may appear as an alias of exactly one id. |
| I2 | `class`, `label`, `status`, `severity`, conflict `status` and `nature` come from `vocab.json`. |
| I3 | A claim labelled `proof-checked` has at least one evidence of kind `lean` whose `LEANDECL` has `sorry_count = 0` and an `axioms` list inside the allow-list (`propext`, `Classical.choice`, `Quot.sound`, or none), and whose last receipt is not older than the file hash. |
| I4 | A claim labelled `computer-assisted` has at least one evidence of kind `certificate` or `run` with a `replay` command and a `valid_range`; a lone run with no second implementation is permitted but is reported as `single-implementation`. |
| I5 | A claim labelled `verified` states which of `source` (faithful reading) or `recomputed = true` it means; both may hold. |
| I6 | A claim labelled `reported` or `paper-only` has at least one `source` evidence and no `lean` or `certificate` evidence of its own. |
| I7 | Rows are never removed. A status can change only to `refuted`, `fixed`, `accepted` or `unknown` with a dated reason. |
| I8 | Each side of a conflict names claim ids that exist, or free text marked `unresolved-ref` until a seat resolves it. |
| I9 | `corrects` links point from a newer row to an older one, in a different or the same seat, never the reverse; no cycles. |
| I10 | A novelty word ("first", "new", "record", "extends") in a claim requires a prior-art evidence or the token `priority: unverified` (the rule `scripts/novelty_gate.py` enforces today). |
| I11 | A claim's label may not exceed the strongest evidence kind attached to it (order: source, run, certificate, lean). |

### 4.4 JSON Schema sketch

Draft 2020-12. These are sketches of the shapes, not final files.

```json
{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "schema/claim.schema.json",
  "title": "Claim",
  "type": "object",
  "required": ["id", "statement", "kind", "label", "status", "seat"],
  "additionalProperties": false,
  "properties": {
    "id": { "$ref": "defs.schema.json#/$defs/id" },
    "aliases": { "type": "array", "items": { "$ref": "defs.schema.json#/$defs/id" }, "uniqueItems": true },
    "statement": { "type": "string", "minLength": 3 },
    "kind": { "enum": ["bound", "exact-value", "theorem", "conjecture", "construction", "meta", "bug"] },
    "regime": { "type": "string", "description": "k, D, N range, convention (natural log, d>0)" },
    "bound": {
      "type": "object",
      "required": ["object", "shape", "type"],
      "properties": {
        "object": { "type": "string" },
        "shape": { "type": "string" },
        "type": { "type": "string" },
        "author_year": { "type": "string" },
        "source_ids": { "type": "array", "items": { "type": "string" } }
      }
    },
    "label": { "$ref": "defs.schema.json#/$defs/label" },
    "status": { "$ref": "defs.schema.json#/$defs/status" },
    "falsifier": { "type": "string" },
    "fingerprint": { "type": "string", "description": "TYPE|k|key|author|shape, see lab/dedupe.py" },
    "corrects": { "type": "array", "items": { "$ref": "defs.schema.json#/$defs/id" } },
    "seat": { "type": "string", "pattern": "^[A-Z][A-Z0-9]{1,7}$" },
    "tags": { "type": "array", "items": { "type": "string" } },
    "locations": { "type": "array", "items": { "type": "string" } },
    "evidence": { "type": "array", "items": { "$ref": "evidence.schema.json" } }
  }
}
```

```json
{
  "$id": "schema/defs.schema.json",
  "$defs": {
    "id": {
      "oneOf": [
        { "type": "string", "pattern": "^[A-Z]{1,6}[0-9]{1,4}[A-Z]{0,2}$" },
        { "type": "string", "pattern": "^E142-[CGX]-[0-9]{3,5}$" },
        { "type": "string", "pattern": "^[A-Z]{2,8}-[0-9]{4,6}$" }
      ]
    },
    "label": { "enum": ["verified", "proof-checked", "paper-only", "computer-assisted", "conjecture", "speculation", "reported", "derived", "unverified"] },
    "class": { "enum": ["bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"] },
    "status": { "enum": ["open", "fixed", "accepted", "refuted", "unknown"] },
    "severity": { "enum": ["low", "medium", "high"] }
  }
}
```

```json
{
  "$id": "schema/evidence.schema.json",
  "title": "Evidence",
  "type": "object",
  "required": ["kind", "ref"],
  "properties": {
    "kind": { "enum": ["source", "run", "certificate", "lean", "derivation", "manual"] },
    "ref": { "type": "string", "description": "source id, certificate id, Lean file#declaration, or repo path" },
    "recomputed": { "type": "boolean" },
    "checked_by": { "type": "string" },
    "checked_at": { "type": "string", "format": "date" },
    "valid_range": { "type": "string", "description": "e.g. 'D = 39..51' or 'N <= 211'; a finite result states its range" },
    "note": { "type": "string" }
  },
  "allOf": [
    { "if": { "properties": { "kind": { "const": "lean" } } },
      "then": { "required": ["ref"], "properties": { "ref": { "pattern": "^[^#]+\\.lean#[A-Za-z0-9_.']+$" } } } },
    { "if": { "properties": { "kind": { "const": "certificate" } } },
      "then": { "properties": { "ref": { "pattern": "^[A-Za-z0-9_.-]+$" } } } }
  ]
}
```

```json
{
  "$id": "schema/certificate.schema.json",
  "title": "Certificate (one row of evidence/index.tsv)",
  "type": "object",
  "required": ["id", "kind", "path", "sha256", "verifier", "replay"],
  "properties": {
    "id": { "type": "string" },
    "kind": { "enum": ["witness", "cake_lpr", "drat", "exact-rational", "periodic-word", "enumeration", "lean-receipt", "unchecked"] },
    "claims": { "type": "array", "items": { "$ref": "defs.schema.json#/$defs/id" } },
    "path": { "type": "string", "description": "project-relative, must exist" },
    "sha256": { "type": "string", "pattern": "^[0-9a-f]{64}$" },
    "verifier": { "type": "string", "description": "project-relative path of the checker" },
    "replay": { "type": "string", "description": "command that exits 0 on success" },
    "toolchain": { "type": "string" },
    "valid_range": { "type": "string" },
    "result": { "type": "string" },
    "checked_at": { "type": "string", "format": "date" }
  }
}
```

```json
{
  "$id": "schema/finding.schema.json",
  "title": "Finding",
  "type": "object",
  "required": ["id", "class", "zone", "title", "status", "seat"],
  "properties": {
    "id": { "$ref": "defs.schema.json#/$defs/id" },
    "aliases": { "type": "array", "items": { "type": "string" } },
    "class": { "$ref": "defs.schema.json#/$defs/class" },
    "zone": { "type": "string" },
    "title": { "type": "string" },
    "detail": { "type": "string" },
    "claim": { "$ref": "defs.schema.json#/$defs/id" },
    "evidence": { "type": "array", "items": { "$ref": "evidence.schema.json" } },
    "next": { "type": "string", "minLength": 3, "description": "never empty: the lean will" },
    "status": { "$ref": "defs.schema.json#/$defs/status" },
    "severity": { "$ref": "defs.schema.json#/$defs/severity" },
    "severity_reason": { "type": "string" },
    "corrects": { "type": "array", "items": { "$ref": "defs.schema.json#/$defs/id" } },
    "seat": { "type": "string" }
  }
}
```

```json
{
  "$id": "schema/conflict.schema.json",
  "title": "Conflict",
  "type": "object",
  "required": ["id", "topic", "sides", "status", "nature"],
  "properties": {
    "id": { "type": "string" },
    "topic": { "type": "string" },
    "sides": {
      "type": "array", "minItems": 2,
      "items": { "type": "object", "required": ["text"],
        "properties": { "text": { "type": "string" },
                        "claims": { "type": "array", "items": { "$ref": "defs.schema.json#/$defs/id" } } } }
    },
    "status": { "enum": ["open", "resolved", "withdrawn"] },
    "nature": { "enum": ["value", "convention", "strength", "range", "status", "logic", "citation", "revision", "witness", "label", "source-dependent", "equivocation", "moving-target"] },
    "resolution": { "type": "string" },
    "withdrawn_by": { "type": "string" },
    "evidence": { "type": "array", "items": { "$ref": "evidence.schema.json" } }
  }
}
```

### 4.5 What the model makes mechanical

- *Which claims lost evidence since yesterday?* A query over `evidence` and the Lean receipts.
- *What does a coordinated statement of the β₃ frontier mean?* One fact, `beta3.exact_through`, backed by the claim for `D = 39..51` and the certificate `cutoff39` with its `valid_range`.
- *Which conflicts are only vocabulary?* Those with `nature = convention` or `equivocation`.
- *Which rows have an empty "next"?* The `next` minimum length is the machine form of the "lean will" rule of `scripts/lean_wills.py`.

---

## 5. Ergonomics

### 5.1 What each reader needs in the first five minutes, today and in the to-be design

| Minute | New contributor, as-is | New contributor, to-be |
|---|---|---|
| 0 to 1 | Finds nine entry documents; `AGENTS.md` says to read README, then a 61 KB `ATLAS.md`. On the owner's Windows setup Python is not on `PATH`, and `AGENTS.md` suggests `py -3.12 -c "import sys; print(sys.executable)"` to find it. | `README.md` is the one front door: what the project is, what is open, one command. |
| 1 to 2 | `justfile` has 23 recipes and a variable `py := "python"` to override. | `just doctor` (or `py -3.12 tools/e142.py doctor`) reports Python, Lean, pandoc, git and the missing optional tools in one screen. |
| 2 to 3 | To add a finding: edit `scripts/gen_tables.py` (226 KB) at an anchor, or write a patch script. | `e142 new finding` writes a pre-filled row in the contributor's own `claims/<SEAT>/` file. |
| 3 to 4 | Run three generators in the right order, then three manifest commands, then the tests. | `e142 check` runs in under a minute and prints only diagnostics for files the contributor touched. |
| 4 to 5 | Commit; four workflows start; a red run may be hidden by `continue-on-error`. | Commit direct to main; the status page shows what changed and what is red, truthfully. |

| Minute | Reviewer, as-is | Reviewer, to-be |
|---|---|---|
| 0 to 1 | The nine commits from c2aa10b to fb4c61d change 57 files (+6,169 / −1,653 text lines) including a rewritten PDF, ZIP and XLSX. | `e142 review REV` prints the claim-level change: claims added, label upgrades with the evidence that justifies each, refuted rows, conflicts opened. |
| 1 to 3 | Find what changed by diffing TSV rows and reading generated files. | Label upgrades without new evidence are flagged (invariant I11). |
| 3 to 5 | Replay a certificate by finding its verifier in `ci.yml`. | `e142 replay ID` runs the one certificate; the index says how long it takes. |

| Minute | Reader, as-is | Reader, to-be |
|---|---|---|
| 0 to 1 | Home page is the 30 November dossier with a generated status preamble and four companion pages. | Home page opens on one screen of generated status: what is proved (kernel-checked), what is computed (certified), what is open, with the frontier numbers from `facts.json`. |
| 1 to 3 | To trust a number the reader follows prose to a register to a file. | Each number links to its claim, its evidence kind and its replay command. |
| 3 to 5 | Papers, edition and Lean coverage are separate entry points. | One navigation: status, papers, edition, Lean, certificates, glossary, notation. |

Measures that show the design works: time to a green first check under one minute; one place to edit when a frontier number changes (today 38 files); zero hand-typed counts in generated documents (the stale-phrase check); one write target per new claim (today one hot file); CI red means red.

### 5.2 How the design respects the existing rules

| Rule in `AGENTS.md` | How the to-be design keeps it |
|---|---|
| 1 Never fabricate | Every fact carries a claim and evidence. |
| 2 Label every claim | Invariants I2 to I6 and I11. |
| 3 Classify every finding | `class` from the fixed ten; the validator rejects others (the 25 rows reclassified in `GR28` could not recur). |
| 4 Keep all gaps | I7: rows are never removed. |
| 5 Direct to main, nothing required | `OWNERS.toml` and CI report; no required checks, no blocking hooks. |
| 6 Evidence over prose | The evidence object is mandatory for any label above `unverified`. |
| 7 Do not overwrite prior work | Migration is additive; legacy files stay at their paths as generated views; any change to another lane's file is proposed to the owner. |
| 8 Precedence | The owner's explicit instruction comes first; the design is a proposal. |

### 5.3 Open questions for the owner

1. S2 needs a short window in which other lanes do not edit `scripts/gen_tables.py`. Who announces it?
2. Which committed binaries must stay at their current paths for outside readers (the academic edition's ZIP and PDF)? S7 can keep frozen copies under release tags and serve the current build from Pages.
3. Is branch protection configured on GitHub? If so, AR-36 becomes a policy decision.
4. Should the verified Mathlib toolchain follow the core toolchain, or stay at 4.33.1 until the Mathlib receipts are re-run on 4.35.0? I did not elaborate any Lean file in this pass.

---

## 6. Limits of this pass

- I read files and git metadata. I did not run the repository's code, build a snapshot, elaborate any Lean file or read GitHub settings.
- I read the first lines of each Python program and the text of `ci.yml`, `pages.yml`, the four Grok workflows and `grok-certs.yml` (the first 40 to 70 lines of each Grok file), `run_all.sh`, `run.sh`, `lean/lakefile.toml`, `neon4-dossier/lean/lakefile.toml`, `grok-dossier/lean-ci/lakefile.toml`, `make_manifest.py` (main body only), the headers of `gen_tables.py`, `make_standard_docs.py`, `build_white_paper.py`, `lab/dedupe.py`, `site/build_site.py` and `grok-dossier/pages/build.py`. Statements about the inside of those generators (for example what `build_white_paper.py` reads) come from their docstrings.
- Seat ownership is inferred from folder names, id prefixes and documents. No machine-readable ownership file exists to check it against.
- The main branch moves every few minutes. Counts here are for c2aa10b and fb4c61d, which agree.
- The delta workflow's `X2_*.md` file read at the start (`X2_registers-bounds-atlas.md`) agrees with the register counts used here (126 bounds, 88 portals, 80 zones). I did not edit it or any other delta file.
