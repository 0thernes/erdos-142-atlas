# Grok seat: full-tree audit of the Erdős #142 atlas (round 4)

- **Seat:** Grok (Grok Bot executor), for owner Alex Donahue (0thernes). Authorization: owner message pt2u, 2026-11-30.
- **Target:** `Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142` = github.com/0thernes/erdos-142-atlas. The audit snapshot is the full worktree at e403bc5 (2026-11-30 01:27 PT; commits since the round-2 merge 6bece1f are d2ebafd, 5b89380 and e403bc5). Before committing, every finding was rechecked against de70a2e (06:38 PT): 7 new commits cffba7a..de70a2e landed during the audit, and line numbers and statuses below are updated to de70a2e. All commits are by 0thernes.
- **Method:** the whole working tree was zipped on MSI, including untracked and ignored files and .git. It was hashed on both sides (all 897 sha256 values match) and unpacked on the box with UTF-8 names. Every text file was machine-scanned line by line for encoding, control characters, EOL, URLs, arXiv ids and DOIs. Canonical docs, seat reports, code and Lean were read by hand. The Opus registers were scanned and keyword-deduplicated, not hand-read (see s10). All code paths with a CLI were run.
- **Rules followed:** AGENTS.md (never fabricate, label every claim, keep every gap, append-only, direct to main). Only my own paths are edited: seats/grok-audit*.{md,tsv}, the GR block of scripts/gen_tables.py, the regenerated FINDINGS.tsv, CP rows appended to seats/CONFLICTS.tsv, an append to seats/MERGE_LOG.md, and the regenerated checksum manifests. No other seat's file was edited. lab/dedupe.py was **not** edited: the GR attribution bug was already fixed in 5b89380, and the new dedupe bugs (GR74, GR75) change outputs, so they are owner decisions.

## 1. Summary counts

- Files audited: **897** (40,220,077 bytes). Text: **845** files, **237,420** lines (wc -l; the scanner counted 238,152 including final unterminated lines). Binary: 52.
- Git status (e403bc5 worktree snapshot): tracked 569, untracked 187, ignored 136, tracked-modified 5.
- New FINDINGS rows: **25** (GR72–GR96). New CONFLICTS rows: **7** (CP18–CP24).
- Severity: high 2, medium 10, low 13. Class: issue 7, error 6, gap 5, bug 2, problem 2, conflict 2, blindspot 1.
- Labels: verified 20, derived 4, reported 1.

## 2. Manifest by top-level directory

| dir | files | bytes | lines | git status |
|---|---:|---:|---:|---|
| `(root)` | 52 | 1,904,489 | 12,238 | tracked 51, tracked-modified 1 |
| `.cursor` | 1 | 754 | 18 | tracked 1 |
| `.github` | 4 | 3,917 | 143 | tracked 4 |
| `docs` | 3 | 8,887 | 145 | tracked 3 |
| `erdos142-codex-computation` | 6 | 43,790 | 1,370 | tracked 6 |
| `erdos142-opus-computation` | 310 | 6,061,654 | 85,003 | ignored 74, tracked 188, untracked 48 |
| `grok-dossier` | 45 | 598,525 | 2,909 | ignored 8, tracked 37 |
| `lab` | 65 | 764,093 | 21,988 | ignored 9, tracked 56 |
| `lean` | 13 | 331,746 | 716 | tracked 13 |
| `mcode-lab` | 34 | 554,054 | 10,264 | ignored 3, tracked 22, tracked-modified 3, untracked 6 |
| `neon4-dossier` | 116 | 10,975,994 | 17,213 | ignored 17, tracked 99 |
| `opus-dossier` | 60 | 5,666,788 | 27,331 | ignored 25, tracked 35 |
| `reports` | 1 | 46,317 | 249 | untracked 1 |
| `research_notes` | 166 | 13,012,786 | 56,151 | tracked 33, tracked-modified 1, untracked 132 |
| `scripts` | 2 | 90,056 | 573 | tracked 2 |
| `seats` | 19 | 156,227 | 1,109 | tracked 19 |

Extensions: .md 153, .json 134, .csv 133, .py 124, .log 86, .txt 63, .lean 30, .hash 27, .c 13, .jsonl 11, (none) 10, .pyc 10, .pdf 9, .sha256 9, .exe 9, .ilean 9, .olean 9, .trace 9, .gz 7, .err 7, .html 6, .tsv 5, .yml 4, .png 4, .cpp 3, .pdb 3, .rs 3, .toml 2, .mdc 1, .cff 1, .zip 1, .sh 1, .tex 1.

Per-file rows (path, size, sha256, lines, text, git status, file type, msi_match): `seats/grok-audit-manifest.tsv`.

**Uncommitted work, not mine and not touched:**
- Tracked but modified: `Google AI Search Ideas.txt` (the HEAD blob is empty; the working copy is a 3,644-line paste), `mcode-lab/ERDOS_142_INTEGRATION_CHECKLIST.md`, `mcode-lab/HANDOFF.md`, `mcode-lab/WHITE_PAPER_Erdos142.md`, and `research_notes/Erdős 142 Opus research dossier/X_other_opus_dossier.md`.
- Untracked: the Opus research dossier (132 files), `reports/`, `erdos142-opus-computation/lean_drafts/` and `plateau_d19/`, `mcode-lab/notes/REVIEW_REQUEST_ISSUE.md`, and `mcode-lab/probe/_*.py`. See GR72.

**Binaries tracked (26):**
- 6 .exe and 3 .pdb under `erdos142-opus-computation/`.
- .olean, .ilean, .hash, .trace and .c files under `lean/.lake` and `neon4-dossier/lean/.lake`.
- In addition, 55 tracked files match ignore rules. See GR78 and GR80.

## 3. Per-area audit

| area | audit result |
|---|---|
| root docs (README, ATLAS, AGENTS, FRONTIER, HYPOTHESES, FORMALIZATION, SOURCES, CROSS_MODEL, CHANGELOG, VERSION, CITATION, LICENSE) | Read in full. Problems found: README.md:71 (GR96), README.md:97 (GR73), ATLAS.md:197-198 (GR84), and VERSION drift (GR82). The earlier GR rows GR11, GR25, GR33, GR37, GR50, GR54 and GR55 are still unapplied in ATLAS/AGENTS (see MERGE_LOG). The falsifiers exist in ATLAS, not in a CLAIMS.md (GR81). |
| generated tables (FINDINGS.tsv, BOUND_ZOO.csv, ZONES.csv, PORTALS.csv) | gen_tables.py reproduces them byte-identically after EOL normalization (284 rows at de70a2e, 309 after this round). FINDINGS has near-duplicates: B30/M29, B03/B26, and B05/B11 (GR74). BOUND_ZOO B046 is stale (GR73). The other stale BOUND_ZOO rows are already covered by GR rows and correction rows (B006R, B032R, B035R, B037R, B038R, B039R, B040R; B023 is historical vs B052). Id gaps: B048 and B051 are unused. |
| seats/ | Read all 19 files. opus-report.md uses invalid classes (GR83). There are 31 CONFLICTS rows at de70a2e, and dedupe.py ignores them (GR75). MERGE_LOG is append-only and intact. |
| scripts/ | gen_tables.py is deterministic. make_manifest.py hard-codes the v0.1.0 date (GR82). MANIFEST.sha256 and RELEASE_MANIFEST.sha256 had 572 entries at e403bc5, and all matched the HEAD blobs; they are refreshed in this commit. |
| lab/ (python, tests, out) | 27 unit tests pass at e403bc5 (31 at de70a2e). analysis.py output differs only in EOL. dedupe.py is idempotent but cannot merge anything (GR74, GR75, GR76). finite_range verify, constraint_cores verify, astra_sparse (unittest, census, pair_check), verify_k6_pairs, astra_step27_lower --verify-only, astra_step27 replay (81 necklaces; 1559/5265, 517/1746), astra_phase_breaks replay (16/55, 25/86; result.json sha d60e0d6b… matches), and astra_saturation4.py all pass. lab/out has two 0-byte JSON files (GR77). sparse_formal/replay_constant.py was not run because it needs a checkout argument (GR95). |
| lean/ | Rebuilt from an empty .lake on Lean v4.35.0. leanchecker --fresh exits 0. The axioms match lean_axioms.log; erdos_142_patched and erdos_142_patched_three carry sorryAx by design. Comment errors at lines 15 and 101 (GR93). A fidelity question remains open (GR93; Opus E142-G-0056). |
| neon4-dossier/ | Lean builds in 3.4 s, and leanchecker --fresh exits 0. All 23 theorems use standard axioms. NegativeTamperTest fails as intended. neon_plateau_replay gives an identical transcript. The 27-word avoids steps 1–26 and fails at step 27 (independent check). Tracked .lake output (GR80). |
| erdos142-opus-computation/ and erdos142-codex-computation/ | C++ verifiers built with g++ 14 and replayed. verify_halves passes. Opus finite certificates are consistent with BOUND_ZOO. 49 cross_model_audit logs are git-ignored (GR78). 6 .exe and 3 .pdb are tracked (GR80). lean_drafts and plateau_d19 are untracked (GR72) and need Mathlib (not built). |
| opus-dossier/ | Read DOSSIER, DOSSIER_ROUND3 and the lab notes. sparse_formal needs Mathlib (not built, GR95). |
| mcode-lab/ | Read all 34 files plus the uncommitted diffs. The Roth-escape tail is closable (GR90). pollard_codex_excerpt.txt contains control characters (GR87). The 6/19 and 21-word claims were independently confirmed. |
| grok-dossier/ | This is my own earlier seat. The status mismatch for R20 and R64 is still there (see MERGE_LOG round 2). Nothing changed this round. |
| research_notes/ and reports/ | The Opus research dossier (untracked) holds about 4,100 register rows plus a merge log and reconciled/. These were scanned: 2 dead links (GR89) and 1 colliding arXiv-shaped tag (GR86). It also holds results that canonical FINDINGS lacks: Theorem D, E142-X-339, Strjker, and the Mazzanti grammar point (GR72, GR73, GR90, GR92, GR93). |
| Google AI Search Ideas.txt | Uncommitted owner paste. It has 5 factual errors at lines 223, 294, 389, 1083 and 3625 (GR88). |
| .github/, justfile, .gitignore, .editorconfig, .cursor/ | CI gaps (GR85). justfile clean conflicts with the evidence rule (GR79). The *.log rule conflicts with the evidence comment (GR78). The index EOLs are clean (507 LF, 28 binary, 39 no-EOL), but the worktree has 288 CRLF and 30 mixed files because autocrlf=true (GR82). |

## 4. Issues (new rows; every row is also in FINDINGS via scripts/gen_tables.py)

| id | sev | class | zone | label | finding | evidence (file:line) | next |
|---|---|---|---|---|---|---|---|
| GR72 | high | gap | Meta | verified | At e403bc5 the largest body of work was uncommitted on the owner's Z: drive: the Opus research dossier (132 untracked files, about 11 MB, roughly 4,100 register rows), reports/, lean_drafts, plateau_d19, mcode probe and notes files, and the Google AI paste. This was a single-disk loss risk, and canonical FINDINGS was stale against it. Commits cffba7a..de70a2e (2026-11-30 06:21-06:38 PT) committed most of it (overlaps AU02). At de70a2e, in-progress untracked work remains: the Neon wave3 lab, Lean files Base5Saturation4 and PatchedGrammarRefutation, repo.yaml, docs/BUILD_STANDARD_COMPLIANCE.md, and scripts/audit_* files. | git status at e403bc5 and at de70a2e; seats/grok-audit.md s2 | owner: commit or discard the remaining in-progress files deliberately |
| GR73 | medium | error | Distorted | derived | BOUND_ZOO B046 (label computer-assisted), README.md:101 and FINDINGS D12 still state /states(beta_3(D))/ = I_3(2D) 'for D=1..16'. ATLAS.md:138 already states it as a Theorem with proof; lab/out/dedupe.json verifies D=1..19 (V(19)=14,273,328). Edge count also has a closed form E(D) = I_3(2D+1): a 3-AP inside a window of length 2D+1 has step <= D, so edges = 3-AP-free windows of length 2D+1; matches OEIS A051013 for D=1..19 incl. B052's 19,925,242 edges. Same result as Opus Theorem D (E142-C-0447, E142-C-1688). | BOUND_ZOO.csv:49; README.md:101; FINDINGS D12; ATLAS.md:138-142; lab/out/dedupe.json state_identity_V_eq_I3_2D_D1_19 | relabel B046 derived (proof) and add the edge identity |
| GR74 | high | bug | Nothing | verified | lab/dedupe.py can never merge two FINDINGS rows. The fingerprint key includes witness_dep (dedupe.py:158-178 at de70a2e; the key also now includes status and proof_status), and ingestion sets witness_dep to f'FINDINGS:{cid}' (dedupe.py:620) or f'OPUS:{cid}' (:642), which is unique per row. Result: duplicates_merged=0 and subsumption_edges=0 by construction over 323 claims at de70a2e, while near-verbatim pairs B30/M29 ('Four targets ... exponent, constant, multiplicative, relative', Jaccard 0.86) and B03/B26 (1/9 superseded by Raghavan 1/6) stay separate. The idempotence test passes vacuously. | lab/dedupe.py:158-178,620,642; lab/out/dedupe.json counts; FINDINGS B30,M29,B03,B26,B05,B11 | owner: derive witness_dep from evidence, not the row id; re-run tests (not edited here: changes outputs) |
| GR75 | medium | bug | Illogical | verified | lab/dedupe.py docstring (line 6) says pass 1 ingests seats/CONFLICTS.tsv; no code reads that file (line 6 is the only mention). conflicts_retained = 1 (internal FO12 vs N05) against 31 CONFLICTS rows at de70a2e. Related to AU10. | lab/dedupe.py:6; lab/out/dedupe.json counts.conflicts_retained | implement CONFLICTS ingestion or fix the docstring |
| GR76 | low | issue | Meta | verified | dedupe.py seat inference: the GR->GLM misattribution reported in round 2 is fixed in 5b89380 (dedupe.py:613 at de70a2e maps GR to Grok), but every prefix other than AS/GR still defaults to GLM, so 166 claims incl. S/D/X/B rows written by other seats are attributed to GLM. | lab/dedupe.py:613; git show 5b89380 | map prefixes to seats from seats/PROVENANCE.md |
| GR77 | medium | problem | Creepy | verified | lab/out/beta3_D19.json and lab/out/beta3_D20.json are tracked 0-byte files; the matching .err files hold Python MemoryError traces. An empty JSON in the evidence folder looks like a result. The true values (8/27) exist only via B052 (Neon Rust + C++ replay). Opus E142-G-0628 notes the MemoryError only. | lab/out/beta3_D19.json (0 B); lab/out/beta3_D20.json (0 B); lab/out/beta3_D19.err; beta3_D20.err | replace with a stub saying 'run failed, see B052' or remove from the index (owner) |
| GR78 | medium | conflict | Meta | verified | .gitignore:22 '*.log' contradicts .gitignore:38 'Keep lab/out: it is evidence': 85 of 86 .log files on disk are ignored, incl. 49 in erdos142-opus-computation/cross_model_audit/logs and lab/out/analysis_run.log, entropy_run.log, beta_extension.log, lean_axioms.log. 55 tracked files also match ignore rules (neon4 .lake build tree, rust). | .gitignore:22,38; git ls-files -i -c --exclude-standard (55); git status --ignored | un-ignore lab/out/*.log and cross_model_audit/logs or move logs to .txt |
| GR79 | medium | conflict | Meta | verified | justfile:35-37 'clean' runs rm -rf lab/out and deletes BOUND_ZOO.csv, ZONES.csv, PORTALS.csv, FINDINGS.tsv. This contradicts AGENTS never-delete and the evidence rule; rm also fails in PowerShell, the owner's shell. | justfile:35-37; AGENTS.md rules | make clean remove only caches; or drop it |
| GR80 | medium | issue | Uncanny Valley | verified | 26 build binaries are tracked (6 .exe, 3 .pdb >1 MB, 9 .olean, plus .ilean/.hash/.trace/.c in lean/.lake and neon4-dossier/lean/.lake despite neon4's own .gitignore). With tracked .lake, 'lake build' is a 0.16 s no-op replay, so a stale or tampered olean would pass. Rebuilt from empty .lake on the box (Lean v4.35.0): lean/ and neon4-dossier/lean build; leanchecker --fresh exits 0 for both (58 s, 61 s); axioms as logged. | git ls-files '*.exe' '*.pdb' '*.olean'; neon4-dossier/lean/.gitignore; box replay 2026-11-30 | untrack .lake, .exe, .pdb; keep hashes in a manifest instead |
| GR81 | medium | gap | Meta | verified | Build-standard compliance (I:/All GH Repos/Repo Checklist/build-standard/audit-checks.tsv, mechanical rules): core 14 pass / 12 FAIL / 8 manual / 4 n/a; recommended 10/18/4/5; advanced 2/5/3/5. At de70a2e there is no tracked repo.yaml and no audit entry in HARDENING_LOG; a concurrent lane has untracked repo.yaml, docs/BUILD_STANDARD_COMPLIANCE.md and scripts/audit_build_standard.py in progress. Core FAILs: A04 usage heading, A08 tags, A24 binaries, A33 config doc, A40 docs/ai.md budget, B01 justfile reproduce, B04 CLAIMS.md, B16 sanitizers, B34 evals/, B37 SHA256SUMS in CI, B42 falsifiers in CLAIMS.md, B43 REPLICATION.md. B37 and B42 have substance elsewhere (MANIFEST.sha256; ATLAS falsifiers) but not where the standard looks. | seats/grok-audit.md s7; audit-checks.tsv | owner chooses which checks to adopt |
| GR82 | low | issue | Weird | verified | Version drift: VERSION, README and the RELEASE_MANIFEST header (hard-coded in scripts/make_manifest.py:37) say v0.1.0 2026-11-29, but content changed through 2026-11-30 06:38 PT (de70a2e) and the repo has no git tags. 'sha256sum -c RELEASE_MANIFEST.sha256' fails on the Windows worktree (288 CRLF files under core.autocrlf=true; 30 mixed-EOL); it passes on a fresh LF clone (all 572 entries match HEAD blobs). | VERSION; scripts/make_manifest.py:37; RELEASE_MANIFEST.sha256:1; git tag (empty) | bump version or tag; document LF-clone verification |
| GR83 | low | error | Meta | verified | seats/opus-report.md puts labels in the class column: FO05, FO06, FO07, FO09, FO21, FO25, FO26 ('derived') and FO28 ('speculation'). Same defect type as GR28. | seats/opus-report.md:11,12,13,15,27,31,32,34 | map to a ten-class value; keep the label in its own column |
| GR84 | low | error | Distorted | verified | ATLAS.md:263 (de70a2e) dates Elkin's construction 2008; the paper is Israel J. Math. 184 (2011) (DOI 10.1007/s11856-011-0061-1; SODA 2010 version). ATLAS.md:262-263 print Behrend's natural-log constant 2*sqrt(2 ln 2) = 2.354820 as 2.354 (truncated; rounds to 2.355). | ATLAS.md:262-263; Crossref 10.1007/s11856-011-0061-1 | Elkin 2011; 2.3548 |
| GR85 | medium | gap | Meta | verified | CI (.github/workflows/ci.yml) runs gen_tables, analysis, dedupe, unittest, verify_halves and a few lab checks, but not astra_saturation4.py, neon_plateau_replay, sparse_formal/replay_constant.py, or any Lean build, #print axioms, or leanchecker. Formal claims are never re-checked in CI. | .github/workflows/ci.yml:20-49 | add report-only Lean and replay jobs |
| GR86 | low | error | Bizarre | verified | 'hexagon:2610.00151v1' (Opus 06_analogues_comparative_landscape.md:261; 93_claims_ledger.csv:310, row E142-C-0309) collides with an unrelated arXiv id: 2610.00151 is 'Intrusion Detection for Agentic Processes'. Same pattern as X34. All 279 arXiv ids elsewhere resolve. | research_notes/.../06_analogues_comparative_landscape.md:261; 93_claims_ledger.csv:310; arXiv API 2026-11-30 | rename the local tag so it cannot parse as an arXiv id |
| GR87 | low | issue | Unusual | verified | mcode-lab/notes/pollard_codex_excerpt.txt contains NUL and other control characters (lines 10, 137, 138, 152, 173, 175, 181, 182, 185), so git treats it as binary: it is not diffable or greppable on GitHub. | mcode-lab/notes/pollard_codex_excerpt.txt:10,137,138,152,173,175,181,182,185 | strip control chars (owner/mcode lane) |
| GR88 | low | error | Nonsense | verified | 'Google AI Search Ideas.txt' (a 3,644-line paste of AI answers, committed unlabelled in cffba7a) contains factual errors: L3625 'Kushal Raghavan' (the author is Rushil Raghavan); L223 and L1083 put the base-2 constant 2.667 inside N exp(-c sqrt(log N)) (natural-log value is 2.220); L294 says the finite-field model is 'where #142 was solved' (#142 is open; teorth problems.yaml); L389 'Lower bound alpha_4 = 1/3' contradicts Rankin's 1/ceil(log2 k) = 1/2 for k=4, given in its own next column. | Google AI Search Ideas.txt:223,294,389,1083,3625 | label the file as unverified AI output; do not cite it |
| GR89 | low | issue | Unknown | verified | Link and citation check: 1261 URLs (1077 unique non-capture), about 1008 return HTTP 200. Dead: old.renyi.hu/~szemered/pub.html and the www2.math.ethz.ch EJC mirror v13i1r99.pdf (both in Opus dossier files, committed in cffba7a). The rest are 403 bot blocks or plain http:// (HTTP 500 from box egress) and stay unverified. 279/279 arXiv ids resolve; all 149 DOI strings resolve or are regex artifacts (Crossref 404s for real DOIs such as 10.19086/da.91076 were confirmed on the publisher site). | research_notes/.../12_conceptual_blockbusting_divergent.md:170; .../07_connections_portal_tunnels.md:340; seats/grok-audit.md s5 | replace dead mirrors (EJC canonical URL) |
| GR90 | medium | problem | Opposite | derived | mcode's open 'Roth-escape tail p > 60' closes effectively. With mcode's own convention (step p/2 forbidden for even p), a 3-AP-free A in Z_p lifts to a p-periodic integer set avoiding every step not divisible by p, in particular steps 1..p-1, so cap_3(Z_p)/p <= beta_3(p-1) <= beta_3(19) = 8/27 < 6/19 for every p >= 20 (beta_3 non-increasing; B052). The D=12 Roth-escape verdict therefore holds over all periods p >= 13, and 'Roth is ineffective' is not the obstacle. FINDINGS MC03 records the dichotomy for 1<=D<=16 but not the tail. Overlaps Opus E142-X-339. | mcode-lab/WHITE_PAPER_Erdos142.md:264; FINDINGS MC03; mcode-lab/notes/REVIEW_REQUEST_ISSUE.md:43; BOUND_ZOO B052 | mcode lane: cite the bound and drop the tail caveat |
| GR91 | low | blindspot | Strange | derived | arXiv 2611.20408 (Cheong, Pham, Quang-Ham; equilateral-triangle-free sets in F_p^2), Prop 1.2: F(p) >= 6^{-2 log_3/C/} p^{2 log_3/C//n} for any cap set C in F_3^n. The FunSearch capacity 2.2202 gives exponents 1.452008666 and 1.726004333 (reproduced). Since cap sets are supermultiplicative, Lu's capacity 2.2292 (unrefereed) would give 1.4593734 - eps and 1.7296867 - eps. This is a finite-field Roth cousin, not #142 itself. It is absent from the atlas and the Opus registers. | arXiv:2611.20408 Prop 1.2; local recomputation | add to the adjacent-problem portal; conditional on Lu |
| GR92 | low | issue | Unknown | reported | Strjker (Zenodo 10.5281/zenodo.24664164, 29 Nov 2026): mu = 44111015246018168349116613089/518400000000000000000000000000 ~ 0.08509069 exceeds EHPS 49/576 by 2.12e-5 (below the one-cell resolution 1/41472 = 2.41e-5), giving C = sqrt(2 ln(1/mu)) = 2.2199269 (base 2: 2.666404). It is weaker than 555tery ((73/250)^2 = 0.085264 > mu). It appears in 73 Opus dossier rows but not in canonical BOUND_ZOO/FINDINGS. Candidate history row for teorth PR #483 (owner's call). | Zenodo 24664164; exact rational arithmetic | owner: add a history row to BOUND_ZOO and PR #483 or not |
| GR93 | low | error | Distorted | derived | lean/Erdos142Patched.lean:15 says 'The single sorry', but the file has two (lines 128 and 133: erdos_142_patched and erdos_142_patched_three). Line 101 says floor truncation 'is harmless for asymptotics'. That is false: pow(const 2, log var) evaluates to 2^floor(log2 N), which ranges over [N/2, N] and is not RelOne-related to N. An untracked, in-progress Neon file (neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean, seen at 06:4x PT) formalizes the same 2^log2 counterexample. Opus E142-G-0056 / E142-X-216 also record (reported, not checked here) that the grammar {+, monus, floor-div, x^y} expresses every Kalmar-elementary function (Mazzanti 2002). That would make r_k itself expressible and reopen the vacuity. | lean/Erdos142Patched.lean:15,101,128,133; E142-G-0056 | fix the comments; decide the grammar question before upstreaming |
| GR94 | medium | gap | Meta | verified | White-paper playbook s8 (43 items): met or verified on the box are #2 (forbidden-token grep: only the documented sorries in lean/; the neon hit is a comment), #3 axioms, #6 clean build from empty .lake, and s1 step 4 leanchecker --fresh. Not met: #4 axioms pasted in README and regenerated in CI, #5 lint, #7 lake check --paranoid (could not run on the box: bwrap cannot create /run/user), #9 comparator, #11 blueprint, #13 cake_lpr, #26 timestamps, #27 tag, #28 attestation, #29 DOI/SWHID, #41 outside reproduction, #42 10-pass log. The s9 six-class taxonomy conflict is GR36. | I:/White Papers/DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md s1,s8,s9; box logs | owner: pick release-gate items |
| GR95 | low | gap | Meta | verified | Not executed or verified in this audit (kept as gaps): Mathlib/FormalConjectures Lean (opus-dossier/lab/sparse_formal, erdos142-opus-computation/lean_drafts); sparse_formal/replay_constant.py (needs a checkout argument); lake check --paranoid; 403 and http:// links; the EHPS 'Duke Math. J., to appear' status. The Opus registers (~4,100 rows) were machine-scanned and keyword-deduplicated, not hand-read. GR49 (no Lean toolchain) is resolved for the two core-only projects. The delta e403bc5..de70a2e (288 files, +88,300/-3,942 lines: AUDIT_*, white-paper/ pack, MCode seat merge, dedupe.py rewrite) landed during this audit. It was checked only against these rows and was not audited line by line. | seats/grok-audit.md s10 | future seat |
| GR96 | low | issue | Meta | verified | README.md:75 lists seats for 'Astra, Fable, Neon, GLM' only; seats/ also has grok.md, grok-report.md, opus-report.md, mcode.md and mcode-report.md, and the Grok, Opus and MCode lanes have rows in FINDINGS. | README.md:75; seats/ | update the README seat list |

### New conflicts (seats/CONFLICTS.tsv)

| id | claim A | claim B | type | status | resolution |
|---|---|---|---|---|---|
| CP18 | BOUND_ZOO B046 / README:101 / D12: state identity 'computer-assisted, D=1..16' | ATLAS s3.5:138 Theorem with proof; dedupe.json 19/19; E(D)=I_3(2D+1) (GR73) | label | open | relabel derived; extend range |
| CP19 | lab/dedupe.py:6 ingests seats/CONFLICTS.tsv and merges duplicates | no code reads CONFLICTS.tsv; witness_dep=row id makes merges impossible (GR74, GR75) | logic | open | fix code or docstring |
| CP20 | .gitignore:38 'Keep lab/out: it is evidence' | .gitignore:22 '*.log' ignores 85 evidence logs (GR78) | convention | open | un-ignore evidence logs |
| CP21 | AGENTS: never delete; lab/out is evidence | justfile:35-37 clean does rm -rf lab/out and deletes the four tables (GR79) | convention | open | narrow clean to caches |
| CP22 | mcode WHITE_PAPER:264: periods p > 60 not closed; Roth bound ineffective | cap_3(Z_p)/p <= beta_3(19) = 8/27 < 6/19 for all p >= 20 (GR90; Opus E142-X-339) | value | open | closed by derivation, pending mcode lane |
| CP23 | lean/Erdos142Patched.lean:15 'single sorry'; :101 'truncation is harmless' | two sorries (128, 133); 2^floor(log2 N) is not RelOne-related to N (GR93) | logic | open | fix comments |
| CP24 | VERSION/README/RELEASE_MANIFEST: v0.1.0 2026-11-29 | commits through 2026-11-30 01:27 PT; no tags (GR82) | version | open | bump or tag |

## 5. Citation and link verification

- **arXiv:** 279 distinct ids found and all 279 resolve through the arXiv API. Titles were compared with context, and no fabricated id was found. One local tag is arXiv-shaped and collides with an unrelated paper (GR86).
- **DOI:** 149 DOI-shaped strings found. Every real DOI resolves, either via Crossref or, where Crossref returns 404, on the publisher page (e.g. 10.19086/da.91076). The remaining no-hits are regex artifacts: trailing ':' or a truncated '(08'. Elkin was checked against Crossref (GR84).
- **URLs:** 1261 total, 1077 unique non-capture, about 1008 return HTTP 200.
  - Dead: 2, both in untracked Opus files (GR89).
  - Plain http:// links return 500 from the box's egress, so they are inconclusive.
  - 403 responses are bot blocks; those links are unverified.
  - The FormalConjectures 140.lean 404 is intentional: that file does not exist.
- **Teorth:** problems.yaml #142 shows status open, last_update 2025-08-31, prize $10000. teorth/optimizationproblems PR #483 (the owner's) is open with 0 comments at head b73e5b6.
- **Zenodo:** Kıral 24643030 has a single version, created 2026-11-29 05:31 UTC (2026-11-28 21:31 PT). Strjker 24664164 is covered in GR92.

## 6. Run results (box: Linux, Python 3.13, g++ 14, Lean v4.35.0 via elan)

| what | result |
|---|---|
| scripts/gen_tables.py | byte-identical after EOL normalization at e403bc5 and at de70a2e; 309 FINDINGS rows after this round |
| lab/analysis.py | EOL-only diff |
| lab/dedupe.py | idempotent; 353 claims after this round, 0 merges (GR74) |
| unittest lab/tests | 27 OK at e403bc5; 31 OK at de70a2e after this round |
| finite_range / constraint_cores verify | pass |
| verify_halves.py | pass |
| astra_sparse unittest/census/pair_check, verify_k6_pairs | pass |
| astra_step27_lower --verify-only; astra_step27 replay | pass; 81 necklaces |
| astra_phase_breaks replay | 16/55, 25/86 in 49 s; result.json sha matches |
| astra_saturation4.py | pass |
| neon_plateau_replay | identical transcript |
| lean/ from empty .lake | builds; leanchecker --fresh exit 0 (58 s) |
| neon4-dossier/lean from empty .lake | builds; 23 theorems standard axioms; leanchecker --fresh exit 0 (61 s); NegativeTamperTest fails as intended |
| lake check --paranoid | not run: bwrap cannot create /run/user on the box (read-only) |
| Mathlib Lean (opus sparse_formal, lean_drafts) | not built (gap) |
| sparse_formal/replay_constant.py | not run (needs a checkout argument) |

**Independent re-derivations:**
- Neon 27-word: avoids steps 1–26 and fails at step 27.
- Astra 28-word: density 2/7 and avoids steps 1–27. {0,1,3,4,9,10,12,13} mod 28 is a unit dilation of it.
- The 21-word and the 6/19 word are both confirmed.
- Marker inequalities: 55O ≤ 16N+278 and 172O ≤ 50N+996 both hold.
- Width check: 25/86 − 2/7 = 3/602.
- Strjker μ is checked in exact rationals.
- 2611.20408 exponents reproduced.
- Window identities V(D) = I_3(2D) and E(D) = I_3(2D+1) match OEIS A051013 for D = 1..19.

## 7. Build-standard compliance (audit-checks.tsv, mechanical rules)

| tier | pass | FAIL | manual | n/a |
|---|---:|---:|---:|---:|
| core | 14 | 12 | 8 | 4 |
| recommended | 10 | 18 | 4 | 5 |
| advanced | 2 | 5 | 3 | 5 |

FAIL ids: A02 (Badge ribbon), A04 (Usage examples), A05 (Demo media), A08 (Semantic version, tags and a single version source), A11 (Releases), A21 (Architecture Decision Records), A24 (No secrets, build output or huge files committed), A25 (Cross-platform CI), A26 (Social preview image), A27 (Pages demo or docs site), A30 (Labels for the finding classes), A33 (Environment and configuration documented), A35 (Data, migrations, backups and an offsite repo mirror), A39 (Third-party licensing and attribution), A40 (AI components pinned, evaluated and budgeted), A44 (FAQ and glossary), B01 (Reproducible build from a clean clone), B04 (CLAIMS.md ledger), B13 (Mutation testing), B15 (Fuzzing), B16 (Sanitizers and runtime checkers), B23 (Design model checking), B25 (Bounded model checking of real code), B32 (Pre-registration of hypotheses), B34 (AI hallucination and regression evals), B35 (Security scanning, report-only, with optional SBOM), B36 (Threat model), B37 (Release hashes and checksums), B38 (Build provenance and attestations), B39 (Data checksums and dataset versioning), B40 (Audit trail), B42 (What would prove us wrong), B43 (Replication protocol), B44 (Independent replication), B45 (Peer and red-team review). The rules are the standard's own file and grep checks. Substance that exists outside the expected location is noted in GR81.

## 8. White-paper playbook compliance

See GR94. Of the 43 items in §8, the following were verified on the box: #2, #3, #6, and §1 step 4 (leanchecker). Partial: #1 (FINDINGS and the labels act as a ledger, but there is no CLAIMS.md), #15 (literature logs exist), #16 (references resolve; see s5), #19 (negative results are kept), and #25 (MANIFEST.sha256). Not met: #4, #5, #7, #9, #11, #13, #26–#29, #41, #42. §9 asks for the six-class taxonomy, which conflicts with the repo's ten classes (GR36, already logged).

## 9. Research pass (angles not in GR01–GR71)

- **Roth-escape tail closure:** GR90, derived. It depends on B052, which is computer-assisted.
- **Edge-count identity:** E(D) = I_3(2D+1), GR73, derived. Opus has the same result in untracked work.
- **arXiv November 2026 frontier scan:** the only relevant paper not yet in the repo is 2611.20408 (GR91).
- **Strjker constant:** placed in the bound order (GR92).
- **Patched Lean statement:** fidelity and comment errors (GR93).
- **Dedupe engine:** structural no-op (GR74).

No citation in this file was taken from memory without a live check on 2026-11-30.

## 9b. Overlap with the concurrent audit (AUDIT_REVIEW.md, AUDIT_FINDINGS.tsv AU01–AU12, committed in cffba7a/5c125d3)

- **GR72 vs AU02:** AU02 counts untracked files. GR72 records the content at risk and that it has since been committed.
- **GR74 vs AU10:** AU10 reports 8 schema violations and says 'enforce six-key merge'. GR74 shows why no merge can ever happen (the witness_dep key).
- **GR77 and GR80 vs AU01:** AU01 covers tracked generated artifacts. GR77 is the 0-byte JSONs; GR80 is compiled binaries and .lake, which AU01 does not cover.
- **No other AU row duplicates a GR72–GR96 row.**
- **AU rows sit outside FINDINGS.tsv:** they live in a separate AUDIT_FINDINGS.tsv, and lab/dedupe.py does not ingest them. This is noted here, not as a new row.

## 10. Coverage and gaps (kept)

- **All files:** all 845 text files were machine-scanned on every line and character, covering BOM, NUL and control characters, mojibake, ZWSP/NBSP, EOL, URLs, arXiv ids and DOIs.
  - 0 BOMs.
  - 1 'Â', which is a legitimate A-hat at Opus 12_*.md:728.
  - ZWSP/NBSP appear only in arXiv HTML captures.
  - Control characters appear only in pollard_codex_excerpt.txt.
- **Hand-read:** root docs, seats, scripts, lab code, Lean sources, mcode docs and the diffs since 6bece1f.
- **Scanned only, not hand-read:** the Opus registers, about 4,100 rows. Dedup against them was by keyword.
- **Not built or run:** Mathlib/FormalConjectures Lean, replay_constant.py, and lake check --paranoid.
- **Not audited line by line:** the delta e403bc5..de70a2e (288 files, +88,300 lines, committed 06:21–06:38 PT while this audit ran). It was checked only against GR72–GR96 (see GR95).
- **Not verifiable from the box:** 403 and http:// links, and the EHPS 'Duke Math. J., to appear' status.
- **Binaries (.exe, .pdb, .olean, .pdf, .png, .gz, .zip):** described by type and hash only. The PDFs (9) were text-extracted with poppler and scanned.
