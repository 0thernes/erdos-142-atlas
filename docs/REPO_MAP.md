# Repository map

Stage the source changes, then run `python -B scripts/repo_map.py`
to regenerate this file. Edit the rule table in the script to change a role.

Run `python -B scripts/repo_map.py --check` to verify the top-level roles.
File counts, byte totals and duplicate groups describe the staged Git tree
at generation time. The role check does not compare those statistics.
The map counts itself as one file and excludes its own bytes. Ignored
build directories have no tracked files. Unstaged edits are excluded.

## The classification rule

- A path named in the explicit rule table wins over every other rule. The rule table is the rule; the fallback rules classify only what the table does not.
- A path with a generator in scripts/ that writes it is generated. gen_tables.py writes the four registers; make_standard_docs.py writes CLAIMS.md; lean_wills.py writes LEAN_WILLS.md; build_white_paper.py writes the pack; build_site.py writes the site.
- A path holding another model's material is evidence. research_notes, tsotchke, opus-dossier, neon4-dossier, grok-dossier, mcode-lab, google-ai-search, erdos142-opus-computation and erdos142-codex-computation are kept as written; the atlas cites them and does not rewrite them.
- A path holding a named research lane's own output is a seat. seats holds one file per contributor charter and report.
- Scripts are tooling, papers are publication, site sources are site. Anything else follows the explicit table.

## Roles

| Role | Meaning |
|---|---|
| `archive` | superseded but retained |
| `config` | settings, manifests and licences |
| `evidence` | prior work or third-party material, kept verbatim |
| `front-door` | the documents a reader opens first |
| `generated` | rebuilt by a script in scripts/; the generator is named |
| `publication` | the papers and the white-paper pack |
| `register` | a live table of claims, bounds, findings, zones or portals |
| `scratch` | not part of the record |
| `seat` | one research lane's workspace |
| `site` | the GitHub Pages sources |
| `tooling` | scripts and automation |

## Top-level paths

| Path | Role | Files | Bytes | Read this first |
|---|---|---:|---:|---|
| `.cursor` | config | 1 | 754 | editor configuration |
| `.editorconfig` | config | 1 | 355 | editor whitespace and encoding settings |
| `.env.example` | config | 1 | 521 | an example of local environment settings |
| `.gitattributes` | config | 1 | 960 | Git file and line-ending rules |
| `.github` | config | 33 | 100,155 | the workflows, issue templates and labels |
| `.gitignore` | config | 1 | 1,479 | files excluded from version control |
| `.gitleaks.toml` | config | 1 | 845 | rules for scanning the tree for exposed credentials |
| `.python-version` | config | 1 | 5 | the Python version used by the project |
| `.zenodo.json` | config | 1 | 1,474 | the shared metadata template for future Zenodo releases |
| `AGENTS.md` | front-door | 1 | 20,361 | the canonical agent entry point and the hard rules |
| `ATLAS.md` | front-door | 1 | 122,207 | the master synthesis: the long read |
| `AUDIT_DELTA.md` | register | 1 | 2,614 | the change in inventory coverage |
| `AUDIT_DOC_MAP.md` | generated | 1 | 58,934 | the generated index of document titles |
| `AUDIT_FINDINGS.tsv` | register | 1 | 2,412 | the audit's own classified findings |
| `AUDIT_INVENTORY.csv` | config | 1 | 302,058 | the dated source inventory |
| `AUDIT_REVIEW.md` | front-door | 1 | 5,272 | the source audit: folder statistics and findings |
| `BOUND_ZOO.csv` | generated | 1 | 258,400 | the live bound register with proof status |
| `CHANGELOG.md` | front-door | 1 | 267,877 | the version history |
| `CITATION.cff` | config | 1 | 2,248 | the citation metadata |
| `CLAIMS.md` | generated | 1 | 681,064 | the falsifiable claim ledger |
| `CLAUDE.md` | front-door | 1 | 11 | agent entry point for Claude-family tools |
| `CODE_OF_CONDUCT.md` | config | 1 | 1,583 | the contributor covenant |
| `CONTRIBUTING.md` | front-door | 1 | 3,182 | the direct-to-main contribution workflow |
| `CROSS_MODEL.md` | register | 1 | 7,759 | the cross-model dedupe register |
| `DEDUPE.md` | register | 1 | 7,659 | the corecursive deduplication specification |
| `ERDOS_142.md` | evidence | 1 | 15,290 | the prior long-form report, kept as evidence |
| `Erdos-142-research-packet.zip` | evidence | 1 | 433,769 | the prior research packet |
| `Erdos-142-research.pdf` | evidence | 1 | 472,197 | the prior PDF report |
| `FINDINGS.tsv` | generated | 1 | 536,165 | the live findings register in ten classes |
| `FORMALIZATION.md` | register | 1 | 33,338 | the formalization audit: vacuity, bugs, statement status |
| `FRONTIER.md` | evidence | 1 | 12,602 | the prior frontier note |
| `GEMINI.md` | front-door | 1 | 13 | agent entry point for Gemini-family tools |
| `Google AI Search Ideas.txt` | evidence | 1 | 373,523 | the raw owner-supplied research dump |
| `HARDENING_LOG.md` | register | 1 | 119,125 | the record of hardening runs and issues |
| `HYPOTHESES.md` | register | 1 | 12,051 | the hypotheses T1-T5, O-C1, D1/D2 and the conjectures |
| `INDEX.md` | front-door | 1 | 22,986 | index of canonical files and their roles |
| `LEAN_WILLS.md` | generated | 1 | 977,972 | the disposition ledger: a lean will for every open item |
| `LICENSE` | config | 1 | 11,358 | the Apache-2.0 licence for the whole repository |
| `LICENSES` | config | 1 | 149 | the licence texts of vendored material |
| `LIMITATIONS.md` | front-door | 1 | 5,386 | what the atlas does not claim |
| `LINK_STATUS.tsv` | config | 1 | 2,237 | the link-check record of the white-paper pack |
| `MANIFEST.sha256` | config | 1 | 1,165,659 | the SHA-256 manifest of every tracked file |
| `MEGA_REPORT.md` | archive | 1 | 26,439 | retained output or note without a current generator |
| `MYTHS.md` | register | 1 | 5,831 | the misreadings the atlas corrects |
| `NOTICE` | config | 1 | 2,538 | the copyright notice and third-party licence summary |
| `PORTALS.csv` | generated | 1 | 9,012 | the 88 adjacent domains |
| `PREFIX_AND_GAP.md` | front-door | 1 | 11,007 | prefix profiles and persistent gaps with proof scope, replays and open questions |
| `PREREGISTRATION.md` | archive | 1 | 2,140 | retained output or note without a current generator |
| `PROGRAMS.md` | register | 1 | 13,582 | the research programs with first experiments and value of information |
| `README.md` | front-door | 1 | 145,834 | the front door: the problem, the frontier and the map |
| `RELEASE_MANIFEST.sha256` | config | 1 | 1,165,818 | the SHA-256 manifest of the release assets |
| `RELEASE_v0.11.0.md` | archive | 1 | 2,046 | retained output or note without a current generator |
| `REPLICATION.md` | front-door | 1 | 5,372 | how to reproduce the verification chain |
| `REPORT FROM ABLITERATED GLM 5.3.txt` | evidence | 1 | 53,562 | the prior GLM atlas sweep |
| `RESEARCH_ROUTES.md` | evidence | 1 | 18,715 | the prior research routes note |
| `REUSE.toml` | config | 1 | 1,192 | the REUSE licence-compliance metadata |
| `ROADMAP.md` | front-door | 1 | 4,730 | now, next and later |
| `SCALE_COMPARISON.md` | evidence | 1 | 10,934 | the prior scale-comparison note |
| `SECURITY.md` | config | 1 | 790 | how to report a security issue |
| `SELF_MODEL.md` | register | 1 | 6,098 | the three fixed points and the self-audit |
| `SHA256SUMS.txt` | archive | 1 | 564 | retained output or note without a current generator |
| `SORRY_ALLOWLIST.json` | archive | 1 | 2,814 | retained output or note without a current generator |
| `SOURCES.md` | register | 1 | 22,818 | the source spine with dates, tiers and links |
| `SUPPORT.md` | front-door | 1 | 987 | where to ask a question |
| `THIRD_PARTY_NOTICES.md` | archive | 1 | 3,517 | retained output or note without a current generator |
| `VERSION` | config | 1 | 7 | the single source of the version number |
| `ZONES.csv` | generated | 1 | 10,058 | the 80 views: 20 zones by 4 lenses |
| `_site` | scratch | 0 | 0 | the generated Pages build output; git-ignored, rebuilt by the site build |
| `atlas-suite` | site | 2808 | 142,668,227 | the public four-atlas views, shared catalogue ledger and refresh tooling |
| `build_report.py` | evidence | 1 | 3,297 | the generator of the prior PDF report |
| `data` | register | 1 | 3,127 | the machine-readable registers and their manifests |
| `docs` | front-door | 142 | 2,955,739 | architecture, methods, notation, verification and the research record |
| `e2e-results.txt` | archive | 1 | 3,654 | retained output or note without a current generator |
| `erdos142-codex-computation` | evidence | 6 | 42,953 | the verified finite-range certificates |
| `erdos142-opus-computation` | evidence | 306 | 5,625,052 | another lane's code, data and certificates |
| `evals` | tooling | 1 | 4,422 | the regression evals, including citation integrity |
| `examples` | evidence | 1 | 1,142 | worked examples kept for reference |
| `formalization.yaml` | config | 1 | 10,714 | Palomar-compatible formalization provenance and trust-base disclosure |
| `google-ai-search` | evidence | 9 | 219,725 | the owner-supplied search dump and its fidelity table |
| `grok-dossier` | evidence | 310 | 3,362,037 | another lane's dossier, certificates and Lean project |
| `half-extension.png` | archive | 1 | 84,041 | retained output or note without a current generator |
| `half_extension.json` | evidence | 1 | 44,674 | the output of the local-maxima experiment |
| `half_extension.py` | evidence | 1 | 5,652 | the local-maxima experiment generator |
| `justfile` | tooling | 1 | 5,486 | the one-word command recipes |
| `lab` | tooling | 3562 | 117,529,196 | the computational lab: exact values, certificates and regression tests |
| `lean` | tooling | 657 | 61,170,705 | the canonical Lean project and its finite theorems |
| `llms.txt` | archive | 1 | 5,713 | retained output or note without a current generator |
| `mcode-lab` | evidence | 48 | 574,763 | an independent re-implementation and its cross-validation |
| `neon4-dossier` | evidence | 269 | 16,336,635 | another lane's claims, Lean project and paper |
| `opus-dossier` | evidence | 35 | 273,857 | another lane's lab, vacuity proof and source captures |
| `palomar-package` | tooling | 10 | 138,491 | standalone zero-import Palomar comparator package verified across six independent Lean kernels |
| `papers` | publication | 341 | 14,521,740 | the five-paper suite and the local-density paper |
| `period19.py` | evidence | 1 | 1,989 | the exhaustive period check at cutoff 19 |
| `plot_halves.py` | evidence | 1 | 2,266 | the figure generator |
| `repo-checklist` | config | 11 | 283,317 | the Build Standard audit and its item-level results |
| `repo-standard.schema.json` | config | 1 | 5,417 | the schema of the declarations above |
| `repo.yaml` | config | 1 | 9,812 | the Build Standard declarations |
| `reports` | evidence | 1 | 283,878 | the long-form reports of the contributing lanes |
| `requirements.lock` | config | 1 | 24,027 | the hash-locked dependency set |
| `requirements.txt` | config | 1 | 969 | the pinned build and audit dependencies |
| `research_notes` | evidence | 343 | 18,121,062 | the research notes of another lane, kept as written |
| `scripts` | tooling | 81 | 1,457,676 | the generators, checkers and audit scripts |
| `seats` | seat | 61 | 2,085,685 | one charter and report per contributing lane |
| `site` | site | 21 | 1,554,506 | the GitHub Pages sources for the research dossier |
| `tests` | tooling | 1 | 5,478 | regression tests for the replay scripts, including SP-13(c) negative controls |
| `tsotchke` | evidence | 33 | 545,536 | a vendored third-party tree, mapped but not modified |
| `tsotchke_repos.py` | tooling | 1 | 632 | the script that maps the vendored third-party repositories |
| `verify_halves.py` | evidence | 1 | 3,362 | the independent verifier of that experiment |
| `white-paper` | publication | 19 | 15,222,940 | the canonical multi-format white-paper pack |

## Duplicate content

Byte-identical files of at least 1 KiB are kept where each lane's copy carries
its own provenance. The groups below are the largest; the tree holds
5,612,997 redundant bytes in duplicated content.

| Group | Copies | Paths |
|---|---:|---|
| `cfc7749b96f6` | 18 | `LICENSE`<br>`lab/adjacent_coefficients/LICENSES/Apache-2.0.txt`<br>`lab/five_fronts/transfer/LICENSE`<br>`lab/joint_frontier_v3/LICENSES/Apache-2.0.txt`<br>`lab/local_curvature/LICENSES/Apache-2.0.txt`<br>`lab/omni_ag35_concrete_drat_71/LICENSE` |
| `930767a4e29d` | 8 | `erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension.json`<br>`erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension_regen_timed.json`<br>`erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension_regenerated.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_extension.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_extension_regen.json`<br>`half_extension.json` |
| `4accc4a03196` | 6 | `erdos142-codex-computation/certificates.json`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_generate/certificates.json`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_verify/certificates.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_generate/certificates.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/certificates.json`<br>`mcode-lab/probe/certificates.json` |
| `c1c95374f121` | 6 | `erdos142-codex-computation/finite_range.py`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_generate/finite_range.py`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_verify/finite_range.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_generate/finite_range.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/finite_range.py`<br>`mcode-lab/probe/finite_range.py` |
| `d7d11b6bb0fb` | 6 | `erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension.py`<br>`erdos142-opus-computation/cross_model_audit/copies/period19_run/half_extension.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_extension.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_p19/half_extension.py`<br>`half_extension.py`<br>`mcode-lab/probe/half_extension.py` |
| `5b8ce2eadb65` | 4 | `erdos142-codex-computation/constraint_cores.json`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_verify/constraint_cores.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/constraint_cores.json`<br>`mcode-lab/probe/constraint_cores.json` |
| `459b26be102f` | 4 | `erdos142-codex-computation/constraint_cores.py`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_verify/constraint_cores.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/constraint_cores.py`<br>`mcode-lab/probe/constraint_cores.py` |
| `6285238d3db8` | 4 | `erdos142-opus-computation/cross_model_audit/copies/half_extension_run/verify_halves.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/verify_halves.py`<br>`mcode-lab/probe/verify_halves.py`<br>`verify_halves.py` |
| `a4e95b1de410` | 4 | `lab/adjacent_coefficients/LICENSES/MIT.txt`<br>`lab/joint_frontier_v3/LICENSES/MIT.txt`<br>`lab/local_curvature/LICENSES/MIT.txt`<br>`lab/prime_thresholds/LICENSES/MIT.txt` |
| `a30d030b11a7` | 3 | `NOTICE`<br>`lab/triangle_criterion/NOTICE`<br>`white-paper/NOTICE` |
| `9b773016f168` | 3 | `atlas-suite/proof-packets/4c-composite-incidence-core-2026-12-26/invariant-core/lower-cert.json`<br>`atlas-suite/proof-packets/4c-dflow-crtcover-variable-seam-2026-12-26/variable-seam/lower-cert.json`<br>`atlas-suite/proof-packets/4c-thicklift-correlated-norm-2026-12-26/quantized-graph/lower-cert.json` |
| `d253e020ce09` | 3 | `atlas-suite/proof-packets/4c-enclosure-composition-score-2026-12-25/Dot-4c-Triangle11-DualClasses-2026-12-25/line-rows.json`<br>`atlas-suite/proof-packets/4c-radial-triangle-c07-cover-2026-12-25/Dot-4c-Triangle12-ConvexOrder-2026-12-25/line-rows.json`<br>`atlas-suite/proof-packets/4c-radial-triangle-c07-cover-2026-12-25/Dot-4c-Triangle12-ExactFarkas-2026-12-25/line-rows.json` |

## Largest files

| Path | Bytes |
|---|---:|
| `atlas-suite/proof-packets/m03-2026-12-25/density-band/upper57.drup` | 18,182,510 |
| `atlas-suite/proof-packets/4c-physical-child-integration-cyclic-reset-2026-12-25/Dot-C07-PhysicalChildIntegrationAudit-2026-12-25/guard-dictionary.json` | 9,609,118 |
| `atlas-suite/proof-packets/4c-radial-triangle-c07-cover-2026-12-25/Dot-C07-Interval7-EventCover-Sealed-2026-12-25/cover.json` | 7,149,939 |
| `atlas-suite/proof-packets/4c-enclosure-composition-score-2026-12-25/Dot-4c-Triangle11-DualClasses-2026-12-25/pertriangle-dual-certs.json` | 5,732,556 |
| `lab/neon_frontier_chain/k5_N28_MF_dag.json` | 5,133,672 |
| `white-paper/history/893e2a61c8d2/ERDOS_142_ATLAS.zip` | 4,207,600 |
| `lab/neon_spectral_sos/results/lrat/z4_3_ge37.lrat.xz` | 3,618,488 |
| `lab/cutoff22-future/cutoff22.ap4.xz` | 3,593,468 |
| `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.pdf` | 3,537,542 |
| `lab/neon_spectral_sos/results/lrat/z2_z4_z8_ge33.lrat.xz` | 3,324,112 |
| `atlas-suite/proof-packets/4c-physical-child-integration-cyclic-reset-2026-12-25/Dot-C07-PhysicalChildIntegrationAudit-2026-12-25/audit-receipt.json` | 3,324,034 |
| `atlas-suite/proof-packets/4c-radial-triangle-c07-cover-2026-12-25/Dot-4c-RadialHalfFiberGrid-2026-12-25/q4-n2-target17.drup` | 3,254,326 |
| `lab/interval_l2_13/upper59.txt` | 3,150,934 |
| `lab/behrend_depth5/upper.txt.xz` | 2,853,508 |
| `lab/nonabelian_atlas/order32_z0_lrat.json` | 2,769,967 |

Every top-level path is classified.
