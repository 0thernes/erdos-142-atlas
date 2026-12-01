# Merge log (append-only)

Newest entries go at the bottom. Never edit or delete an entry. If an entry is wrong, add a correcting entry.

## 2026-11-30 (PT): Grok seat merge, round 1

- **Seat:** Grok Bot (Grok seat). Source files: `seats/grok-report.md` (R01–R71), `grok-dossier/FINDINGS_PROPOSED.tsv` and `grok-dossier/CONFLICTS_PROPOSED.tsv`, all from commit 65ef245.
- **Base:** main `ea0e96de7c3c92d70a0314b84ffd1a873db333ce` (2026-11-30 00:48 PT). Prepared on the box by the seat and applied by the owner. Nothing was pushed by the seat.
- **Files touched:**
  - `scripts/gen_tables.py`: the source of FINDINGS.tsv and BOUND_ZOO.csv. Rows were added at the end of each section and nothing existing was edited.
  - `FINDINGS.tsv` and `BOUND_ZOO.csv`: regenerated. Before the change, regeneration was byte-identical to HEAD apart from line endings.
  - `seats/CONFLICTS.tsv`: rows appended.
  - `seats/MERGE_LOG.md`: this new file.

### Passes (MERGE_PROTOCOL §2)
1. **Normalize.** Constants were checked in both bases. EHPS is 2√log₂(24/7) = 2.666539 in base 2 and 2√ln(24/7) = 2.220039 in natural logs. Behrend's 2√2 corresponds to 2√(2 ln 2) = 2.354820. 555tery (B050) is 2.219010.
2. **Fingerprint.** Each seat row was compared with the 183 FINDINGS rows and 61 BOUND_ZOO rows on main, including everything added since the seat's snapshot: 830c244, AS01–AS19, D11–D17, X35–X37, B029H, B043–B052, ASB01–ASB10.
   - One exact duplicate was **not appended**: R23 (D01 stale). It is already fixed in main: D01 was rewritten as historical with status fixed (ASB09).
3. **Subsume.** Kept, citing the stronger or older row:
   - GR01 ⊂ AS09 / C05 (T2 refuted). GR01 adds the unconditional Kelley–Meka refutation and the k≥4 refutation.
   - GR30 ⊂ AS11 (proof-checked positive-target lemma). GR30 adds that S03 and S13 can close.
   - GR25 ⊃ M04. M04 says N^{-2/k} is wrong; GR25 gives N^{-1/(k-1)} and replaces the "0.003" figure.
4. **Conflict.** CP01–CP17 were appended in the file's column order (id, claim_a, claim_b, type, status, resolution).
   - Seat status "proposed-resolved" became `open`, with resolution text "Proposed resolution (Grok seat): …".
   - CP09 is `closed` as a duplicate of C05.
   - CP10 is `fixed` (resolved in 830c244).
   - CP12 is `closed`, with a pointer to B050.
   - CP ids do not collide with the C or AS-C ids. The wider C-id collision across files is GR21, still open.
5. **Cycle.** No new vicious cycle. GR26 records a benign definitional equivalence: D1 ⟺ O-C1 via the sandwich.
6. **Stratify.**
   - Object rows: GR39–GR41, GR68.
   - Construction rows: GR47, GR64.
   - Asymptotic rows: GR01, GR03, GR26, GR27, GR52, GR65.
   - The rest are meta.
7. **Fixed point.** After the merge, `python lab/dedupe.py` (run on a scratch copy, not committed) reports:
   - 292 input claims (222 + 70), 0 duplicates merged.
   - Fixed point 282 in / 8 out / 2 conflict; idempotent = True.
   - 8 schema violations, all pre-existing: none are GR rows, and BOUND_ZOO has 0.
8. **Self-audit.** `lab/dedupe.py` assigns any id not matching `AS[0-9]+` to the GLM seat (line 593). So until that line learns the `GR` prefix, the coverage matrix will credit GR rows to GLM. This is not changed here because it is outside the merge scope. Follow-up: add `"Grok" if re.fullmatch(r"GR[0-9]+", cid)`.
9. **Idempotence.** Running `scripts/gen_tables.py` twice gives identical output. `python -m unittest discover -s lab/tests` passed all 25 tests after regeneration.

### FINDINGS: 70 rows appended (GR01–GR71, without GR23)
- **Id scheme.** Canonical id = `GR` + the seat number, so R04 becomes GR04. This follows the Astra precedent (AS01–AS19 kept a seat prefix) rather than the renumber-into-families example in MERGE_PROTOCOL §1, because `lab/dedupe.py` infers the seat from the prefix. Full map: R01→GR01, R02→GR02, R03→GR03, R04→GR04, R05→GR05, R06→GR06, R07→GR07, R08→GR08, R09→GR09, R10→GR10, R11→GR11, R12→GR12, R13→GR13, R14→GR14, R15→GR15, R16→GR16, R17→GR17, R18→GR18, R19→GR19, R20→GR20, R21→GR21, R22→GR22, R24→GR24, R25→GR25, R26→GR26, R27→GR27, R28→GR28, R29→GR29, R30→GR30, R31→GR31, R32→GR32, R33→GR33, R34→GR34, R35→GR35, R36→GR36, R37→GR37, R38→GR38, R39→GR39, R40→GR40, R41→GR41, R42→GR42, R43→GR43, R44→GR44, R45→GR45, R46→GR46, R47→GR47, R48→GR48, R49→GR49, R50→GR50, R51→GR51, R52→GR52, R53→GR53, R54→GR54, R55→GR55, R56→GR56, R57→GR57, R58→GR58, R59→GR59, R60→GR60, R61→GR61, R62→GR62, R63→GR63, R64→GR64, R65→GR65, R66→GR66, R67→GR67, R68→GR68, R69→GR69, R70→GR70, R71→GR71.
- **By class:** blindspot 4, bug 2, concern 6, conflict 4, dilemma 2, error 21, gap 12, hole 4, issue 13, problem 2.
- **By status:** accepted 1, fixed 5, open 61, refuted 3.
  - Refuted: GR01, GR20, GR64. GR01 is refuted in the AS09 sense (the hypothesis T2 is refuted). **GR20 and GR64 are self-refuted seat claims**, kept per AGENTS:
    - GR20: teorth #140 `formalized: no` is correct by teorth's schema.
    - GR64: BOUND_ZOO B010 already lists Behrend's constant.
  - Fixed: GR28, GR29, GR48, GR62, GR66. GR28 and GR29 were resolved in main by 830c244 and are kept for provenance. GR48 and GR66 were self-caught or closed in the seat. GR62 is superseded by this merge.
- **Updated against main.**
  - GR47 and GR55 now account for B050: the "constant < 2.220" signpost is already met, but ATLAS lines 188 and 399 still treat it as future.
  - GR43 now names the 2.219010 constant and the draft at `/workspace/erdos142/upstream_tao.md`.
  - GR19 now cites the plby/lean-proofs location of the #140 proof.

### BOUND_ZOO: 8 rows appended (originals untouched)
- Correction rows: B006R (Sanders exponent 6), B032R (cap-set record, "Edel"), B035R (R(3,k) constant), B037R (distinct-distances exponent), B038R (W(2,k) tower upper bound), B039R (DHJ attribution), B040R (Kakeya in R³).
- Annotation row: B014N (strength position of B014).
- Every row names the row it corrects and the GR finding that supports it.

### Not done here (owner follow-ups)
- Re-run `python lab/dedupe.py` and commit `lab/out/dedupe.json` and `coverage.csv` if you want the live outputs to include GR rows. The tests pass either way.
- The `GR` seat-inference line in `lab/dedupe.py` (see pass 8).
- Text corrections in ATLAS, AGENTS, FORMALIZATION and MERGE_PROTOCOL that the GR rows point to: GR11, GR25, GR33, GR37, GR50, GR54, GR55. They are recorded as findings, not applied.
- The `grok-dossier/` copies of R20 and R64 still show them as open. The canonical status is in FINDINGS.

## 2026-11-30 - MCode seat merged (MC01-MC12 findings, MCB01-MCB07 bounds, MCC01-MCC03 conflicts)

- Ten passes run over `seats/mcode-report.md`.
- 12 FINDINGS rows (MC01-MC12) and 7 BOUND_ZOO rows (MCB01-MCB07) added **at the generator** (`scripts/gen_tables.py`), not by hand, so a regeneration reproduces them.
- 3 conflict rows (MCC01-MCC03) opened; MCC02 closed in-seat.
- New objects: the cyclic Roth function `cap_3(Z_p)` for 59 periods; the Roth-escape dichotomy (D = 12 unique among 1 <= D <= 16); minimal realising periods for D = 1..16; alpha_{4,7}, alpha_{4,8}, alpha_{5,6}; three improved witnesses.
- Cross-checks against other seats: alpha_{3,14..16} = 6/19 agrees with B043; cap_3(Z_27) = 8 agrees with the Neon period-27 witness; the 13 + 19 frontier lists agree exactly.
- No other seat's file was rewritten.

## 2026-11-30 — Grok round-4 full-tree audit (snapshot e403bc5; rechecked and committed on de70a2e)
- **Scope:** the whole Z: worktree: 897 files, of which 845 are text (237,420 lines). This includes untracked and ignored files. The report is in seats/grok-audit.md and the per-file manifest is in seats/grok-audit-manifest.tsv.
- **FINDINGS:** 25 rows appended to the GR block of scripts/gen_tables.py (GR72–GR96), and the tables were regenerated. BOUND_ZOO, ZONES and PORTALS are unchanged.
- **CONFLICTS:** 7 rows appended (CP18–CP24).
- **Not edited:** lab/dedupe.py (the GR attribution bug is already fixed in 5b89380; GR74 and GR75 are owner decisions), and every other seat's file, including uncommitted and untracked work.
- **Tests:** unittest 31 OK after regeneration; gen_tables is idempotent.
- **Manifests:** MANIFEST.sha256 and RELEASE_MANIFEST.sha256 were refreshed with scripts/make_manifest.py so that they cover the new and changed files.

## 2026-11-30 — Grok round-5 study of 'Google AI Search Ideas.txt' (against 2040b2e; rechecked on 2e40860)
- **Scope:** all 3,643 lines read by hand; 235 claims in seats/grok-google-ai-claims.tsv; report in seats/grok-google-ai-study.md.
- **FINDINGS:** 22 rows, GR97–GR118, are in the seat-only file seats/grok-google-ai-findings.tsv (FINDINGS format). The MSI working copy of scripts/gen_tables.py is dirty from another lane, so it was not edited or committed, and FINDINGS.tsv was not regenerated. Paste the rows after GR96 once that edit lands.
- **CONFLICTS:** 6 rows, CP25–CP30, are in seats/grok-google-ai-conflicts.tsv (CONFLICTS format). Appending them to seats/CONFLICTS.tsv would also need lab/out/dedupe.json regenerated, and that run would read other lanes' uncommitted files.
- **Not edited:** google-ai-search/*, ATLAS.md, white-paper/*, lab/EXPERIMENTS_2026-11-30.md, and every other seat's file, including uncommitted and untracked work. Corrections there are proposals only.
- **Manifests:** refreshed with scripts/make_manifest.py (which hashes committed blobs).

## 2026-12-01 (Manila) — Grok round-6 state of the atlas (against f777dc7)
- **Scope:** I re-inventoried the registers, ATLAS, FRONTIER, MYTHS, the seat reports and the Neon4/MCode/Opus/Codex dossiers. I reran the whole CI sequence on the box (all steps exit 0; mcode_verify --all PASSED) and rebuilt the zero-Mathlib Lean (no sorry). I also checked prior art against Raff–Zeilberger 0907.2831 v2, OEIS A003002/A051013/A262347/A304884, Csajbók–Nagy 2401.06283 and 2606.30186, Dash 2001, Burer–Vandenbussche 2006, erdosproblems.com/142 and its forum.
- **New files:**
  - seats/grok-state-of-atlas.md (the picture, novelty, errata E01–E15, gaps, ranked next moves)
  - seats/grok-results-ledger.tsv (53 results with status, seat, file:line, verification, rerun and novelty class)
  - seats/grok-corrections-for-google-ai-lane.md (19 handoff corrections C1–C19, of which 2 are already fixed)
  - grok-dossier/google-ai-verify/ (the v1–v4 scripts with their outputs, maker_breaker_3ap.py and a README; no venv)
- **Main errata found:**
  - Priority claims for β₃(13..17), β₄(7..8) and β₆(1..4) are wrong: they are in the RZ 2009 table.
  - cap₃(Z_n), I₃(N) and the maximum-set counts are OEIS sequences A304884, A051013 and A262347. B047's "extend A262347" is false.
  - The s₃ = Θ(√N) saturation result is Csajbók–Nagy 2024/25.
  - Calling "order of magnitude unknown" a myth is itself wrong.
  - "EHPS 2.219010" should be 555tery.
  - The NTB11 integer is wrong (27^11 = 5,559,060,566,555,523).
- **Steering (1):** GR97–GR118 and CP25–CP30 were already merged by the other lane in 0c0638d (gen_tables.py:695 reads seats/grok-google-ai-findings.tsv). I verified it: the rows are identical, regeneration is idempotent and 44 tests are OK. No edit was needed.
- **Not edited:** scripts/gen_tables.py, FINDINGS.tsv, BOUND_ZOO.csv, seats/CONFLICTS.tsv, ATLAS.md, MYTHS.md, HYPOTHESES.md, google-ai-search/*, white-paper/*, lab/*, and every other seat's file. The uncommitted docs/BUILD_STANDARD_COMPLIANCE.md and repo.yaml were left alone.
- **Manifests:** refreshed with scripts/make_manifest.py.

## 2026-11-30 08:50 PT — Grok round-7 item 1: independent exact beta_3([D]) ladder to D=38 (grok-dossier/beta_ladder/)
- **Result (computer-assisted, two implementations):** beta_3([27]) = 2/7 (independent replay of Astra's lab/astra_cyclic27 value: 79,685 states, max score 30); beta_3([28]) = 8/29, beta_3([D]) = 10/37 for D = 29..36, beta_3([D]) = 10/39 for D = 37, 38. These agree exactly with Astra APFX1 (6aa0018, 08:37 PT), which has priority; they were computed concurrently with independent code and agree on every maximum score (136, 182, 214). D = 1..26 re-certified in seconds (max scores equal MCode prefix_excess for D <= 13 and Neon's 104 at D = 19).
- **Method:** strict-prefix positive-language exploration with state merging (last 2D bits, length, score); upper bound p/q holds when the exploration terminates; periodic witnesses (period P > D) give the lower bound. No 8 GB graph is built.
- **Observation (not a theorem):** for 13 <= D <= 38, beta_3([D]) = max_{P>D} cap_3(Z_P)/P (OEIS A304884); D = 12 is the known exception.
- **Not done:** D >= 39 (3/13 candidate not certified; 33 M state cap hit). Registers not edited (scripts/gen_tables.py is dirty in another lane); rows to follow via the Grok seat TSV.
- **Replay:** python -B grok-dossier/beta_ladder/verify.py [--full].

## 2026-11-30 PT: Grok round-7 items 2 and 8. Novelty gate and prior-art correction rows
- **Gate:** `scripts/novelty_gate.py`, with tests in `lab/tests/test_novelty_gate.py` (6 tests). The separate workflow `.github/workflows/grok-novelty-gate.yml` makes it blocking. Docs are in `docs/NOVELTY_GATE.md`, and the baseline `grok-dossier/novelty_gate_baseline.txt` is empty. Before the correction rows the gate flagged 10 rows; it now flags 0.
- **AGENTS.md:** one additive bullet under "Claim schema", the novelty rule. AGENTS.md was clean on the MSI.
- **Correction rows** (seats/grok-google-ai-findings.tsv, regenerated into FINDINGS.tsv):
  - GR119 (E01, RZ 2009): D11, B043, MCB01, MCB02, MCB03, MC06
  - GR120 (E02, A051013): B045, NE20
  - GR121 (E03, A304884): MCB05, MC02, GR106
  - GR122: E04/E05 were already applied by their owners (B047, NE18)
  - GR123: wording of GR61 and NE24
  - No other seat's row was edited.
- **Coexists with** another lane's informational `scripts/novelty_check.py`, run in ci.yml.

## 2026-11-30 PT: Grok round-7 items 1, 3–8 (k-ladder replay, decay theorems, r₃/r_m remark, Lasserre-2 replay, Lean CI, GR124–GR130)
- **New paths, all mine:**
  - `grok-dossier/beta_ladder/{K_LADDER.md, k_ladder.json, verify_k.py, strict_prefix_k.c, periodic_search_k.c}`
  - `grok-dossier/{BETA_DECAY_GROK.md, beta_decay_grok.py, beta_decay_grok.json, R3_RJ_REMARK.md}`
  - `grok-dossier/lasserre2/`, `grok-dossier/lean-ci/`
  - `.github/workflows/grok-lean-mathlib.yml` (optional), `seats/grok-round7-report.md`
- **Registers:** GR124–GR130 via `seats/grok-google-ai-findings.tsv` (regenerated FINDINGS.tsv). The novelty gate passes with 0 hits.
- **Priority credited:** Astra (β₃ ladder, Lasserre-2 certificates); Neon c2e9592 (β₄ to 21, the 33/70 witness); lab/RATIO_NOTE.md and Opus FV142V.weakRatio_4096 (ratio remark).
- **No other lane's file was edited.** The C13/C18 residuals are handed off in GR130.

## 2026-11-30 PT: Grok white paper edition 2.0 and register repair (GR181–GR192)
- **New paths, all mine:** `grok-dossier/WHITE_PAPER.md`, `grok-dossier/WHITE_PAPER.pdf` (edition 2.0, 22 pages), `grok-dossier/white-paper-build/` (sources, refs.bib, build script, verified references). Edition 1 was renamed with `git mv` to `grok-dossier/WHITE_PAPER_edition1.{md,pdf}`; its content is unchanged.
- **Own files edited:** `grok-dossier/README.md` (stale "nothing pushed" line, E23), `grok-dossier/MANIFEST.sha256`, `seats/grok-results-ledger.tsv` (OP01 corrected, E19), `seats/grok-tsotchke-findings.tsv` (GR181–GR192 appended), `grok-dossier/tsotchke-lab/results/eshkol_top_coeffs.out` (N=65 recount).
- **Registers:** regenerated `FINDINGS.tsv` (483 rows). This also repairs the CI "Register fixed point" failure that my commit 3649ea1 caused (GR182, E17).
- **Shared file, minimal edit:** `scripts/make_standard_docs.py` now reads `VERSION` for the CLAIMS.md header instead of the hard-coded `0.1.0` (GR183, E18). The change is three lines. Regenerated `CLAIMS.md` and `data/MANIFEST.sha256`.
- **Handoffs (not edited, owners' files):** E07/E08/E10/E11 residual sentences (GR189), `lab/EXPERIMENTS_2026-11-30.md:9` (GR184), Neon C18 wording (GR185), the 1/9 refereed status in ATLAS.md:17 and FRONTIER.md:23 (GR187), ATLAS.md:136 on 5/41 (GR188).

## 2026-11-30 PT: Grok v0.3.6 release hygiene (shared files, minimal edits)
- `justfile` `clean`: it no longer deletes `lab/out` (evidence, per the file's own comment) or the four committed registers; it now removes `__pycache__` and `.pytest_cache` only. `just tables` regenerates the registers.
- `.gitignore`: appended `!**/results/*.log`, `!**/logs/*.log`, `!lab/out/**` so evidence logs are not ignored (`neon4-dossier/lab/results/verify_beta_independent.log` was tracked but matched `*.log`).
- `.gitattributes`: three lines pinning LF for `*.sha256`, `SHA256SUMS` and `*.cff`.
- `VERSION` 0.3.6, `CITATION.cff` version and date, `README.md:9` status line, `CHANGELOG.md` 0.3.6 entry (prepended; no existing entry changed).
- New, mine: `seats/grok-claims.md`, `docs/GROK_COMPLIANCE_REPORT.md`.
- Tags: annotated `v0.3.5` at d671df9 (Astra's attested 0.3.5 release; the tag adds a name only and changes no file) and `v0.3.6`.
- **Not touched:** tracked binaries in `neon4-dossier/rust/` and `neon4-dossier/lean/.lake/`, the root zip and PDF, and the A24 false-positive source in Neon's HTML. Reasons are in the compliance report.

## 2026-11-30 PT: Grok v0.3.7 sweep, part 1 (shared files, minimal edits)
- `repo.yaml`: not edited. It is written by `scripts/audit_build_standard.py`, whose MANUAL_PARTIAL table still says A02 'no badge ribbon' and A21 'no ADR directory' (both false) and whose B02 n/a ignores the pins; handoff GR195 / OI02. Built on top of the owners' 15:14–15:24 PST commits (a71ded0..9ca97a0), which already fixed A24, B24 and B28 and added Neon's independent tail counter (rows 70–92), which agrees with every Grok row 70–86.
- `CITATION.cff`: ORCID, `type`, `url` and three `references` (Kelley–Meka FOCS 2023, Bloom–Sisask ENT 2023, Raghavan arXiv preprint marked not refereed). Validated with cffconvert (schema 1.2.0).
- `README.md`: one new section, "Documentation, errata and open issues" (links only).
- New repo-wide files: `.github/ISSUE_TEMPLATE/question.yml`, `.gitleaks.toml` (documents the MC23 false positive; the repo's audit scripts do not read it), `.python-version`, `requirements.lock` (hashes; `uv pip compile --generate-hashes`), `.zenodo.json` (metadata only, no deposit), `docs/index.md`, `docs/verification.md`, `docs/DATA_DICTIONARY.md`, `docs/ERRATA.md` (generated), `examples/README.md`.
- New, mine: `grok-dossier/OPEN_ISSUES_REGISTER.md` (generated), its inputs `grok-dossier/open_issues_sweep.tsv`, `errata_status.tsv`, `alex_only.tsv`, and `grok-dossier/tools/make_open_issues.py`. Seat rows GR194–GR198.
- **Handoffs (not edited):** MC23 token quote and line number (MCode, GR194), Neon HTML data URI (Neon, GR194), Astra white-paper exports with the old decimal (Astra, GR196), errata residuals (GR198). The other lanes' untracked logs and dirty files on Z: were not staged.

## 2026-11-30 PT: Grok v0.3.7 sweep, part 2 and release
- Shared files, minimal edits: `data/MANIFEST.sha256` regenerated (17 of 24 digests were stale at 9ca97a0, OI33) and `lab/out/dedupe.json`, `lab/out/coverage.csv` regenerated by `python -B lab/dedupe.py` from the current registers; `VERSION` 0.3.7; `CITATION.cff` version; `README.md` status line; `CHANGELOG.md` 0.3.7 entry (prepended; no existing entry changed).
- Mine: `docs/GROK_COMPLIANCE_REPORT.md` (v0.3.6 → v0.3.7 per item), white paper edition 2.1 (`grok-dossier/WHITE_PAPER.*`, build sources, `appendix.py`; edition 2.0 kept), `grok-dossier/README.md`, register rows GR199, sweep items OI17, OI24, OI31, OI32, errata E28–E32.
- Handoffs (not edited): the OEIS licence lines in AGENTS.md, README.md, INDEX.md, SECURITY.md and row C13 (E28, GR199; AGENTS.md is canonical, so it should change first); "at most 0.480612" in `scripts/update_wp_builder.py` and Astra's white paper (E29, GR199).
- Box jobs: Grok's N = 87 and 88 top-coefficient runs were stopped (88 timed out at 3000 s; Neon's counter covers 87–92). The N = 26 round-2 SA run is still going and nothing is claimed for it.
- Tag `v0.3.7`.

## 2026-12-01 Manila: Grok v0.4.0, part 1 — Apache-2.0, pinned CI, tooling repairs
- **Relicensing (Alex's decision, t14u; repo-wide change authorized by the owner):** `LICENSE` is now the official Apache-2.0 text (was MIT plus a CC-BY-4.0/CC-BY-NC note). New `NOTICE`, `REUSE.toml`, `LICENSES/LicenseRef-Third-Party.txt`; `THIRD_PARTY_NOTICES.md` gains a licence table. Licence lines changed in `README.md` (section and badge), `CONTRIBUTING.md`, `INDEX.md`, `SECURITY.md`, `AGENTS.md` (OEIS line only), `CITATION.cff`, `.zenodo.json`, rows C13 and X21 in `scripts/gen_tables.py`. OEIS data stay CC BY-SA 4.0 (E28). SPDX headers added to Grok-owned Python files only.
- **Handoff to every seat:** files you own are now Apache-2.0 by the owner's decision; nothing in them was edited. Neon: `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.md` line 43 still says OEIS is CC-BY-NC (GR200). If a seat's file must keep another licence, add it to `NOTICE` and `REUSE.toml`.
- **CI (OI19, decision delegated by Alex, t15u):** runner images pinned to `ubuntu-24.04`, `windows-2025`, `macos-15`; `scripts/audit-checks.tsv` A25 regex accepts pinned labels.
- **Tooling (repo-wide, OI28, OI02):** `scripts/redact_akia_literal.py` rewritten; `scripts/audit_build_standard.py` declares A02, A21, B02 done with true notes, and `repo.yaml` carries the same lines.
- **Evidence restored (GR201):** eight Grok lab logs listed in `grok-dossier/lab/MANIFEST.sha256` but never committed are now tracked; all match their digests. `.gitignore` gains one exception line.

## 2026-12-01 Manila: Grok v0.4.0, part 2 — register decisions
- New, mine: `grok-dossier/resolutions.tsv` (58 decisions with reasons on sweep items and conflicts; Alex's t15u asked for the dilemmas to be decided). Source rows in `seats/CONFLICTS.tsv` are not edited; the register shows source status and register status side by side.
- `grok-dossier/tools/make_open_issues.py`: counts closed / handed off / open per part, keeps the v0.3.7 baseline, and counts conflict rows mirrored in both conflict files once (CP25–CP30 were double-counted before).
- Errata whose residual sits in another lane's file are now `handed off` in `grok-dossier/errata_status.tsv`.
- OI16: Grok ledger ids RV01–RV06 renamed GL01–GL06 in `seats/grok-results-ledger.tsv`, with the Grok references (GR181, `seats/grok-claims.md`, `docs/DATA_DICTIONARY.md`, paper source). Astra's RV rows are untouched.
- OI18: box job policy in `grok-dossier/README.md`. OI21: `docs/privacy.md`.

## 2026-12-01 Manila: Grok v0.4.0, part 3 — paper series, N = 26, release
- New, mine: `papers/suite/` (the "Erdős #142 Atlas paper series", P1–P5, sources, generators, figures, Markdown and PDF; `python papers/suite/build.py`). P1 is edition 3.0 of the Grok paper; edition 2.1 is frozen as `grok-dossier/WHITE_PAPER_edition2.1.*` (the v0.3.7 bytes) and `grok-dossier/WHITE_PAPER.md` is now a pointer. `grok-dossier/white-paper-build/build.sh` refuses to run unless `REBUILD_EDITION21=1`.
- GR203: Grok's direct N = 26 round-two SA certificate, verified by Eshkol and by Neon's verifier; limit bound 0.47450945. OI17 and OI29 fixed. Cite the new value where the N = 25 value is quoted (Astra's exports quote older values; see OI03).
- GR202: id collisions (C01–C08 in FINDINGS and seats/CONFLICTS.tsv; Neon CLAIMS C-ids). **Handoff to the atlas owners and Neon:** prefix conflict ids (for example `CF01`) or claim ids (`NC13`) in a future renumbering; nothing renamed here.
- AX09 (signed tags) added to `grok-dossier/alex_only.tsv`; AX01 now covers v0.4.0 and the series.
- Shared files, minimal edits: `VERSION` 0.4.0, `CITATION.cff` (version, date-released), `CHANGELOG.md` (0.4.0), `README.md` (status line; paper-series line), `docs/index.md`, `docs/verification.md` (B02 row), `.github/workflows/ci.yml` (release `SHA256SUMS` includes `papers/suite`), `docs/GROK_COMPLIANCE_REPORT.md` (re-scored).
- **Handoffs, unchanged from parts 1–2:** every handed-off row in `grok-dossier/OPEN_ISSUES_REGISTER.md` names its owning lane and the exact correction (sweep OI03–OI08, OI11, OI22, OI23, OI30–OI32; errata E07, E08, E10, E11, E19, E21, E22, E24, E26–E29, E32; conflicts CP08, CP23). Several of those lanes have uncommitted edits in the maintainer's Z: working tree; Grok did not touch, stash or commit them. Z: local `main` cannot fast-forward until those lanes commit.

## 2026-11-30 PT: Grok v0.5.0, part 4 — β₄(22), verified SAT, Lean coverage, retypeset papers
- GR205: $\beta_4(22)\le13/31$ (was $7/16$), positive-prefix certificate with three agreeing checkers (Grok, Neon's unmodified `check_upper_flat`, an independent dump verifier). `grok-dossier/lab/prefix_cert/`.
- GR206: `cake_lpr` accepts all 312 nontrivial UNSAT proofs (Gold item 13 closed). `grok-dossier/lab/verified_sat/`.
- GR204, GR207: sorry-free Lean replacements for two of the eight Mathlib-draft sorries (handed to the owner, not applied); `grok-dossier/lean-core/` (70 kernel `decide` facts, required workflow `grok-lean-core.yml`); `GrokStatements.lean` (Lemma 5.1, Thm 5.3 upper half proved; Thm 5.3, 5.4, 5.5, Prop 5.8, Cor 5.9 stated).
- GR208: papers retypeset from generated `amsart` LaTeX with BibTeX; shared notation table; number and glyph checks; Lean coverage table (`grok-dossier/lean-coverage/`).
- r₃(212): a time-boxed SAT attempt (kissat, CaDiCaL, 4 h) runs on the box; nothing is claimed from it. `grok-dossier/lab/r3_212/`.
- Shared files, minimal edits: `VERSION` 0.5.0, `CITATION.cff` (version), `CHANGELOG.md` (0.5.0), `docs/GROK_COMPLIANCE_REPORT.md` (v0.5.0 column), `.github/workflows/grok-lean-core.yml` (coverage check).
- **Not fixed:** `CHANGELOG.md` carries a second `## Unreleased` heading and a `## [Unreleased]` heading below 0.3.0 (older lane entries appended out of order); left in place because the entries' release membership is not recorded.
