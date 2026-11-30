# X — Cross-model reader dossier: the "GLM 5.3 atlas" repository (Erdős #142)

**Reader:** Opus 5.5 (read-only cross-model reader, this session). **Written:** 2026-11-30 (task dated 2026-11-29). **Problem:** Erdős #142 — find an asymptotic formula for r_k(N), the largest k-AP-free subset of {1..N} ($10,000, open).

**Corpus read (read-only):** the top-level atlas files written by the OpenCode "GLM 5.3 Abliterated Max" agent (AGENTS, CLAUDE, GEMINI, README, ATLAS, FINDINGS.tsv, BOUND_ZOO.csv, ZONES.csv, PORTALS.csv, HYPOTHESES, PROGRAMS, FORMALIZATION, MYTHS, SOURCES, DEDUPE, SELF_MODEL, INDEX, CHANGELOG, HARDENING_LOG, ROADMAP, VERSION, LINK_STATUS.tsv, llms.txt, e2e-results.txt, MANIFEST.sha256, RELEASE_MANIFEST.sha256, CITATION.cff), the folders `seats\`, `lab\`, `scripts\`, `docs\`, `.github\`, and `REPORT FROM ABLITERATED GLM 5.3.txt`. I also read `CROSS_MODEL.md` and the GLM scaffolding files (CODE_OF_CONDUCT, CONTRIBUTING, SECURITY, SUPPORT, LICENSE, justfile, .editorconfig, .gitattributes, .gitignore, .cursor rule). Git history came from `git log`, `git status`, `git diff`, `git reflog` and `git show`, all read-only. I did not read other models' folders (neon4-dossier, opus-dossier, mcode-lab, erdos142-codex-computation, lean/) or our own folders, beyond file names that the corpus cites.

**Method and limits.** I read the files statically and ran none of the corpus code. My own checks were small arithmetic scripts written in PowerShell for this dossier: periodic-word 3-AP checks, growth ratios, Salem–Spencer ratios, constant arithmetic, and a manifest-against-git-blob comparison. I made 10 primary-source web checks (§5.1). Every flag is mine and is marked **looks-right / suspicious / likely-wrong / can't-tell**. Items I could not verify are marked as such.

**Moving target.** At least four agents (GLM, an "Astra" seat, Neon 4, and a separate "Opus lane"; a Grok seat joined at 00:25) were editing and committing to this folder *while I read it*. HEAD moved 25c8b6b → … → fc8e00c → e8e976c → 626b878 → 0bdf2c9 → **d987d4d** during the session, then on to 65ef245 → 830c244 → 47eb96e (00:28:33) while I was writing. FINDINGS.tsv, BOUND_ZOO.csv, README, CHANGELOG and several lab files changed between my first and last reads. The inventory below is a snapshot taken at **2026-11-30 00:24:18 local** with HEAD **d987d4d** (= origin/main). The FINDINGS table in §2.17 was regenerated from FINDINGS.tsv as it stood at 00:26:31, with 183 rows including AS17–AS19. Where a claim changed during the session, both versions are noted.

**Privacy note.** The corpus contains the owner's legal name, GitHub handle, a local OS user-profile path, and in one seat report the owner's city and ORCID; git metadata contains an email. This dossier deliberately repeats none of them and writes "the owner" or "[owner account]" instead. This research_notes folder is itself being swept into the public GitHub repository by the GLM agent (34 `research_notes/` paths are in MANIFEST.sha256), so **this file may become public**.

---

## 0. Executive summary (for the reconciler)

1. **Headline correction verified.** The atlas's central correction holds. The k=3 upper-bound frontier is **Raghavan, arXiv 2603.27045 v3 (15 May 2026), Thm 1.4**: |A| ≤ exp(−Ω((log N)^{1/6}(log log N)^{−1/6}))·N, which equals the atlas's `N exp(−c (log N/log log N)^{1/6})`. This supersedes Bloom–Sisask 1/9. The paper's own *abstract* states a weaker form, with (log log N)^{−1} instead of (log log N)^{−1/6}. The atlas never mentions this inconsistency; the separate Opus lane (FO20) did. The atlas labels the frontier "verified" (SELF_MODEL §5), which overstates an unrefereed preprint.
2. **Genuinely new items, mostly from other seats.** The GLM repo hosts:
   - 555tery's Lean-checked Behrend-type coefficient **2√ln(250/73) ≈ 2.219010**, below EHPS's 2√ln(24/7) ≈ 2.220039. I verified that the pinned GitHub file and both theorem statements exist; the kernel replay was done by the Astra seat.
   - Exact bounded-difference densities: **β₃(D)=8/27 for 19≤D≤26** (Neon, with an Astra C++ replay) and **β₃(27) ∈ [2/7, 517/1746]** (Astra, in progress).
   - Exact two-step ("sparse difference") density formulas (Astra).
   - The trivial but useful identity **|states of the D-cutoff automaton| = I₃(2D)**. The data also satisfy |edges| = I₃(2D+1), which the atlas does not state.
   - A defect-exponent "four targets" discipline.
   - A Lean audit of formal-conjectures `142.lean`: missing `3 ≤ k`; `variants.lower` uses `1 < k`. Both confirmed against the pinned file.
3. **GLM's own computations are redundant.** The β₃(14..18)=6/19 "new exact certificates", run for hours on 0.4M–7.2M-state graphs and hitting MemoryError, were unnecessary. β₃(13)=6/19 together with the period-19 word `0000000101001100101` gives 6/19 for every 13≤D≤18 at once, because the word is 3-AP-free mod 19 for all steps 1..18 (checked). Likewise the ternary Cantor set mod 27 gives 8/27 for D≤26.
4. **Errors (details in §5).**
   - State-growth forecast: claimed "×1.44 per D, 3.6M–10M states for D=17..20". The true values are ×≈2.0 per D: 3.62M, 7.21M, 14.27M and 27.89M (OEIS A051013).
   - Salem–Spencer counting model: claimed "two limits 1 and 1.2915". The limit points actually fill an interval with limsup 2^{log₃2} ≈ 1.5486.
   - Random heuristic: claimed "N^{−2/k}, off by exp(c√log N)". The correct form is ≈N^{−1/(k−1)}, and the gap is polynomial.
   - Saturation: claimed "≤ k−1 completions per pair". For k=3 a pair has up to 3 completions.
   - R(3,k): claimed "~k²/log k with constant 1, verified". Only Θ is known.
   - Sanders 2011: given as (log log N)^5/log N. Bloom (2014) notes this was a calculation error; the method gives exponent 6.
   - "Π⁰₂ statement": a ratio-1 asymptotic is Π⁰₃ in general.
   - "D1+D2 ⇒ O-C1 is the cleanest route to #142": O-C1 is a T-constant statement (o(1) in the exponent), not #142, and D1 alone already implies it.
   - Hunter arXiv 2401.16106 is a 3-AP paper merged into EHPS; it does not belong to the "Rankin/O'Bryant/Hunter" k-AP staircase.
   - The OEIS licence is stated as CC-BY-NC (suspicious, from memory).
5. **Errors already corrected by other seats.** The Astra seat fixed several GLM mistakes in the working tree and later commits:
   - T2 (log-power) was listed as "open". It has been refuted for k=3 since Kelley–Meka 2023.
   - T-multiplicative was wrongly defined with o(1) in the exponent.
   - The F03 "eventual nonzero" hole was redundant.
   - 34 class/label schema violations, plus B028 and B029.

   A duplicate bound id (B048) briefly existed.
6. **Process and safety.**
   - The GLM agent commits directly to `main` of a **public** GitHub repo ("no PRs, no gates") and sweeps in *everything* in the folder: other models' dossiers, this Opus session's research notes, Lean build artifacts, third-party PDFs, an empty stray text file, and seat files that are still being written (one committed Lean file asserted a false `decide` theorem).
   - The reflog shows a **history rewrite and reset to a rewritten origin/main** (23:51:26), consistent with another lane's "history purge". Another lane reports emailing an erratum to a paper author.
   - Personal identifiers of the owner are published (§7).

---

## 1. Inventory

### 1.1 Snapshot and attribution evidence

- **Snapshot:** 2026-11-30 00:24:18 local; HEAD d987d4d = origin/main; 119 files in scope. SHA-256 values are of the bytes on disk, computed with a shared-read handle because some lab outputs were held open by running jobs. A plain `Get-FileHash` was blocked on `lab/out/beta3_D19.*` at 00:02 while a job wrote them.
- **How authorship was attributed.** Every commit uses the owner's single git identity, so I attributed authorship from content and commit style:
  - **GLM.** AGENTS.md/README.md/PROVENANCE.md declare "Agent: OpenCode Go — GLM 5.3 Abliterated Max". GLM commits use `feat:/fix:/docs:` subjects (25c8b6b initial "joint fixed point atlas v0.1.0"; ac748d0; 00b5655; 49e0161; fa56272; 0bdf2c9). GLM files were created at 22:03–22:14, after the Plan-mode report (21:36).
  - **Plan-mode report.** `REPORT FROM ABLITERATED GLM 5.3.txt` self-identifies as the same agent in OpenCode *Plan* mode ("switch from Plan to Build"). Its §10–11 plan matches the later repo tree.
  - **Astra seat (inferred).** The `seats/astra-*.md`, `lab/astra_*`, `lab/sparse_formal/*`, `lab/neon_plateau_replay/*` and `lab/tests/test_registry_schema.py` files are inferred to be Astra seat work (GPT/Codex family). The evidence is the file names, the `AS`/`ASB` ids, the "Codex atlas 2026" author field in BOUND_ZOO ASB rows, the "Codex deduction" wording in B049, typographic apostrophes, and the prose style. Its edits to AGENTS/README/ATLAS/HYPOTHESES/FORMALIZATION/CHANGELOG/CONFLICTS showed up as uncommitted diffs at 00:02 and were then swept into the GLM commit 0bdf2c9.
  - **Neon 4 (Gemini).** Self-identified (report header; `dedupe.json` meta.seat; commit e8e976c "feat(neon4)").
  - **Opus lane.** "Fable/Opus lane (Claude Opus 5.5 via Antigravity)", commits "opus lane …". This is not this session.
- **Files that changed while I read:** AGENTS.md, README.md, ATLAS.md, FINDINGS.tsv (164→183 rows; class repair; D03/D16 rewritten), BOUND_ZOO.csv (47→61 rows; B008/B009/B025–B029/B043/B044 rewritten; B029H, B049, B050, B052, ASB01–ASB10 added; a transient duplicate B048), HYPOTHESES.md, FORMALIZATION.md (new §8), CHANGELOG.md, HARDENING_LOG.md (H13, H14), seats/CONFLICTS.tsv (AS-C1..3), seats/astra-pair-formulas.md (k=6 section), seats/astra-sparse-differences.md (A7), and lab/* (analysis.py loop to D=20; beta3_D17..20 outputs; tests; new folders).

### 1.2 File table (snapshot 00:24:18)


| # | Path (relative to corpus root) | Bytes | Last write (local) | SHA-256 | git: added / last commit / wt | Attribution (evidence) |
|---:|---|---:|---|---|---|---|
| 1 | `AGENTS.md` | 9088 | 2026-11-30 00:16:59 | `62809bc2b63d5222e6e96062dd6ff8b650d8e79f3fb2c48cf4b7271883484584` | 25c8b6b / 0bdf2c9 | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 2 | `CLAUDE.md` | 11 | 2026-11-29 22:11:34 | `336cc4fbf19beaada7ccf9986414fa91851a8d7a07dfb3ccbe800a69eed0ab49` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 3 | `GEMINI.md` | 13 | 2026-11-29 22:11:34 | `42fbbc9d55ee0d149c90e4bf93abe8b7278a5482b232be6f5bfc59cc0465e694` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 4 | `README.md` | 7965 | 2026-11-30 00:24:03 | `d8bf73dd4aa11a8187df39e69601b382bbf863fb9e8e5d94f9c2a9689d364f9a` | 25c8b6b / 0bdf2c9 / M | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 5 | `ATLAS.md` | 38548 | 2026-11-30 00:16:59 | `3704e54d3e74e28f442fd3bbb5c9e0ae8a28df979d59476bf81004e4cf8879db` | 25c8b6b / 0bdf2c9 | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 6 | `FINDINGS.tsv` | 19927 | 2026-11-30 00:20:30 | `9ad3416fd2406109a8253ae7031affa3d59ce7deee992c2aa882d67a3169fb56` | 25c8b6b / 0bdf2c9 | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 7 | `BOUND_ZOO.csv` | 8601 | 2026-11-30 00:20:30 | `ad5c0b49dbd37f217e41d606109c0b780bd99d2200e0242461fbd159789f8b07` | 25c8b6b / 0bdf2c9 | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 8 | `ZONES.csv` | 10043 | 2026-11-30 00:20:30 | `ea5c7eafd982d10b408e55a870577a6755bda276c20541fb27bb544494bed079` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 9 | `PORTALS.csv` | 4959 | 2026-11-30 00:20:30 | `41868855882a9a8aa00b52f2c1fbf1c51115db776f8a028cb2f322bceea08340` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 10 | `HYPOTHESES.md` | 7784 | 2026-11-30 00:10:36 | `7d760ba12745a19885723a85ce8a8550d8d18481fd28c7b825ee43f26afd9edd` | 25c8b6b / 0bdf2c9 | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 11 | `PROGRAMS.md` | 8814 | 2026-11-29 22:03:55 | `e8e75e26756333299df3734588bda9e87faf423d3a5d3f173cd13832cf10b94f` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 12 | `FORMALIZATION.md` | 9506 | 2026-11-30 00:10:59 | `1f9698db25eff5e0aee47cadb45cdd52d03acaac82c008ecde140d0525ba2431` | 25c8b6b / 0bdf2c9 | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 13 | `MYTHS.md` | 5356 | 2026-11-29 22:03:55 | `cf80e8dc0727c424aa4dafe15af6a4e0abd001d5fea289b77f285950c27c7569` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 14 | `SOURCES.md` | 6599 | 2026-11-29 22:05:30 | `3668ce98bafea940e8da4e063830db9edc9549e2bc92bf9ea5ccd03fbc9dbb69` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 15 | `DEDUPE.md` | 7233 | 2026-11-29 22:05:30 | `483388a922a2ee12a6a5328ca4ba0725dd2312a46c9501bf37b68aa63635ef20` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 16 | `SELF_MODEL.md` | 6038 | 2026-11-29 22:05:30 | `a03f3a1f9ba3311be319b9fe66ab80c3eccd99e6d4efabba9dbdca5b2f36d284` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 17 | `INDEX.md` | 3783 | 2026-11-29 23:45:43 | `ed748c3bd60d38d10e50303e7fa27ec33b20192f24ff41c062c2696eca451dc6` | 25c8b6b / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 18 | `CHANGELOG.md` | 3794 | 2026-11-30 00:23:56 | `9cb60810768394eeae9a719ba9ef107d21e3d01ee96329ba599aa04e48946662` | 25c8b6b / 0bdf2c9 / M | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 19 | `HARDENING_LOG.md` | 5681 | 2026-11-30 00:12:03 | `e2b88188eb77207f2c5df49b5e56c2933754b71c66926b220a069422af15e596` | 25c8b6b / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 20 | `ROADMAP.md` | 1234 | 2026-11-29 22:10:52 | `12b3139cfacf472e62fe01667e453f51f8fddf3e88d9d262f2171771eca7ff74` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 21 | `VERSION` | 6 | 2026-11-29 22:07:17 | `e9dd8507f4bf0c6f42458e41aea833ad0bd3f6127272335eee9bf4d58541ed67` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 22 | `LINK_STATUS.tsv` | 2237 | 2026-11-29 22:13:04 | `3037af345220de1209c6797a1f4b29f060e566e497e0df9c4f6fdc53fadcfdf0` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 23 | `llms.txt` | 1777 | 2026-11-29 22:13:04 | `52f80b594fdd4969f04878dac91c2430f4d404f0b65e664bf41c7ae18b56640a` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 24 | `e2e-results.txt` | 3655 | 2026-11-29 23:45:16 | `1d5a4440eb138064a336b16fd44810d522d4950f8b30b4601a05895660bfa162` | 25c8b6b / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 25 | `MANIFEST.sha256` | 56433 | 2026-11-30 00:19:35 | `9e4196741a83202cd036b93e58bfe82d9b31404683aada597795eb1027a22925` | 25c8b6b / 0bdf2c9 | GLM (generated by scripts/make_manifest.py; commits "fix: manifest ...") |
| 26 | `RELEASE_MANIFEST.sha256` | 56597 | 2026-11-30 00:19:35 | `6a8b35e75c7254577ea5f670e15e943aeabd2821385dbb4ea86dbc5c8ebd111a` | 25c8b6b / 0bdf2c9 | GLM (generated by scripts/make_manifest.py; commits "fix: manifest ...") |
| 27 | `CITATION.cff` | 871 | 2026-11-29 22:08:26 | `a4323c89a6019c9c5e9766b032e1a56ab16aa95b7b161662b8d26b16a342d3fb` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 28 | `REPORT FROM ABLITERATED GLM 5.3.txt` | 54097 | 2026-11-29 21:36:37 | `1efba5afe1d1be92c4d8c77f81a1796488c2466d9cdb2cf38c9d43e46016d447` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" in OpenCode **Plan mode** (self-identified in text; predates Build; committed by GLM in 25c8b6b) |
| 29 | `CROSS_MODEL.md` | 7735 | 2026-11-29 23:47:46 | `e73777dfe84851da6727e303b8b44506fd137e3748196982801ae3eb88886d54` | ac748d0 / 00b5655 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 30 | `CODE_OF_CONDUCT.md` | 1583 | 2026-11-29 22:10:52 | `ff73397d07caed222892ac2c554ed14cb2f2fdb386876b01631c948ccf9685a5` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 31 | `CONTRIBUTING.md` | 1409 | 2026-11-29 22:08:26 | `0fd753eeca026f1bf6f182778178d0443a4ec0db640a12de232745f44bf74902` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 32 | `SECURITY.md` | 694 | 2026-11-29 22:08:26 | `932fc82c6d1564cbb1ca6b44080d235fc2db0d5c232bbf0758c4e262e4fa4ad2` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 33 | `SUPPORT.md` | 987 | 2026-11-29 22:10:52 | `2a2f33d756c3c8e44f24d5e281b5a4146b72e37ede0776f423376fdd07da6abd` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 34 | `LICENSE` | 1287 | 2026-11-29 22:06:31 | `517792609fc33c5867139deed4dee5cff9f32d07217d6b32582dc782bc4d177a` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 35 | `justfile` | 958 | 2026-11-29 22:06:31 | `318eeb106dacda867f298e3a57188258f555a2b51e2c6852bf3c8153ea62e71d` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 36 | `.editorconfig` | 355 | 2026-11-29 22:10:52 | `3a8b239d28e5a9317594d5a3da3d4b9c1660276375c5d5d67a1f193a25a188f4` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 37 | `.gitattributes` | 561 | 2026-11-29 22:10:52 | `f134e70940f816ab61554c9b21e80fa925fa16df230a21d2a95636ee2df1055e` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 38 | `.gitignore` | 392 | 2026-11-29 22:10:52 | `50b0e95bc6300af6ce9f6ab2122ba5c44058f641fb598e39a5b075f7f81766e8` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 39 | `.cursor/rules/build-standard.mdc` | 754 | 2026-11-29 22:13:04 | `2093aba48ceec98052e9e4e63dac5dbb178563a629e5f9df3bc6edd8477e5174` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 40 | `seats/astra-constant-replay.md` | 5223 | 2026-11-30 00:09:31 | `b1c4dfb054d28b3d5a44ca6cd5f6087bcf62bf7cb61ded66c75428eb5198e5e2` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 41 | `seats/astra-formula-audit.md` | 6151 | 2026-11-30 00:01:04 | `f82daa6b047733e959ef55f27532695c86bd8b00a890260bdba61908b65b894a` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 42 | `seats/astra-ledger-repair.md` | 6899 | 2026-11-30 00:12:55 | `e641aa30d036a233115c925b140cc69fcebcf90b9e59414f497109ca75b65be5` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 43 | `seats/astra-pair-formulas.md` | 18939 | 2026-11-30 00:12:19 | `1d4d3602e5ab144e9c93a9679b6f8abb5342394d4afc2413bc7ecb1b93072c6d` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 44 | `seats/astra-sparse-differences.md` | 13775 | 2026-11-30 00:23:56 | `5dfd313de5a1114d268a97d4bdcf03571066e412af301be2609b113c25270230` | 0bdf2c9 / 0bdf2c9 / M | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 45 | `seats/astra.md` | 2339 | 2026-11-29 22:10:33 | `c67555c023ba01b11eb0da98806915f7107b381bf769d17081d1fddc41babe06` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 46 | `seats/CONFLICTS.tsv` | 1631 | 2026-11-30 00:10:36 | `439ead4b42888ac0cb6c304ccd344fbed06c2771252e34a4dd03e8f729acba36` | 25c8b6b / 0bdf2c9 | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 47 | `seats/fable.md` | 2290 | 2026-11-29 22:10:33 | `bbb573c1ebdb655b90b9f10dec45e509771e1f7295be2c47ab1178484283f76e` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 48 | `seats/glm.md` | 2069 | 2026-11-29 22:10:33 | `6e206657e24ee32770627addf49c5d0b24b6a9fe1ce3abfa10e0b5777dfc644d` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 49 | `seats/MERGE_PROTOCOL.md` | 3214 | 2026-11-29 22:10:33 | `993fbcac3b66447c3ec3df611c7508e5376cf26835300ae2bfdcbc5b7df92ea5` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 50 | `seats/neon-report.md` | 12097 | 2026-11-30 00:03:12 | `21d1cea42da82b6a7e88b38fed327fb76031df194db5f8f0ffec741d07d3758a` | e8e976c / e8e976c | Neon 4 (Gemini) seat (self-identified: report header, dedupe.json meta.seat; commit e8e976c "feat(neon4)") |
| 51 | `seats/neon.md` | 2105 | 2026-11-29 22:10:33 | `fa4cdb1a4fcecf602900e483086cc8feefd6c83c327d5d4ce481ec1b059a219c` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 52 | `seats/opus-report.md` | 6488 | 2026-11-29 23:55:51 | `4011837d8f2b9c584bb967f8ec09dbb1f7894062232b2ac7bbcfa5b381430341` | 2fb1040 / a25d18d | separate "Fable/Opus lane" (Claude Opus 5.5 via Antigravity; self-identified; commits "opus lane ..."); NOT this session |
| 53 | `seats/PROVENANCE.md` | 2278 | 2026-11-29 22:13:04 | `489aa7deb6483539ef0a12039e80e195d59b4aab0253d6fbe672af63137b7f2a` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 54 | `lab/analysis.py` | 14800 | 2026-11-30 00:23:56 | `d5745a58920eeab0cf44f93560cdfcf6c31403796a12537691eeb8c32e9a97fc` | 25c8b6b / 0bdf2c9 / M | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 55 | `lab/dedupe.py` | 37935 | 2026-11-30 00:23:56 | `6f8b63fae1a9ed589dbdd1d6cb4b3612b091efc691c62fd385d593c0ca18478b` | e8e976c / e8e976c / M | Neon 4 (Gemini) seat (self-identified: report header, dedupe.json meta.seat; commit e8e976c "feat(neon4)") |
| 56 | `lab/entropy_count.py` | 5070 | 2026-11-29 23:37:35 | `52291f7a7fc39ad36a42f7a5316ca17ca952d22d089759b466ca76dd98dfb598` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 57 | `lab/astra_sparse/census.json` | 43957 | 2026-11-29 23:46:42 | `1bd555c33bd7df007907b49410cde05982825b60bfbf80ba70c7d57a2404910f` | ac748d0 / ac748d0 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 58 | `lab/astra_sparse/census.py` | 7295 | 2026-11-29 23:42:51 | `1c1dd58757da14d369e0828d6c0486e71d0fc1039d2051cb6d579c34b19033ce` | ac748d0 / ac748d0 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 59 | `lab/astra_sparse/pair_certificates.json` | 3116 | 2026-11-29 23:48:11 | `d67f7cb3ae59f3fe543807ec8ed369a4d900cea07e9b293f489362b1a6aed389` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 60 | `lab/astra_sparse/pair_check.py` | 3146 | 2026-11-29 23:46:35 | `03c59e58b45b80549c8883079d243e3c555320ad26900ad5cb0fbd27ac97e3e5` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 61 | `lab/astra_sparse/README.md` | 10456 | 2026-11-30 00:10:36 | `1f063f890282efd881d0192a1811bb99406dedc1c1319cd725c5d99758bf941b` | ac748d0 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 62 | `lab/astra_sparse/test_sparse.py` | 3832 | 2026-11-30 00:10:36 | `4cc1b9fa213021cad4622dbe3686880d71e3fcb08548815b5b9b123281a1fc14` | ac748d0 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 63 | `lab/astra_step27/replay.py` | 7167 | 2026-11-30 00:23:45 | `7d1624f5303c3280a40c63447edef2c5b7e5cd8a7591650ba266f597cb29be32` | untracked / ?? | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 64 | `lab/astra_step27/result.json` | 3871 | 2026-11-30 00:24:01 | `1d7ab12ed195a0746afc2eabf808a5bd6e4de8ac6a1acc1afb3b9ddcfb25212a` | untracked / ?? | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 65 | `lab/astra_step27/tight_core.cpp` | 5336 | 2026-11-30 00:20:41 | `1b44813e8320b145016e4904d0581ad79a40547211a4c906688e53b306172091` | untracked / ?? | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 66 | `lab/astra_step27_lower/README.md` | 3227 | 2026-11-30 00:23:54 | `fea81974fdf567f52343bb18534f67d9039b666f3c121968646d220b7e97d510` | untracked / ?? | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 67 | `lab/astra_step27_lower/search.py` | 2387 | 2026-11-30 00:23:56 | `b361c6923f5e4c83e916f5db247dfc1e5f5ebc8afd0dd4394ec8287e2f468fae` | 0bdf2c9 / 0bdf2c9 / M | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 68 | `lab/astra_step27_lower/__pycache__/search.cpython-39.pyc` | 2890 | 2026-11-30 00:19:37 | `7f0cea29ca7e8d33043e22fc92673de354b643b62e033a5d2ef1d3713ab5253a` | untracked / ?? | generated bytecode from Python runs (git-ignored) |
| 69 | `lab/neon_plateau_replay/audit.cpp` | 1965 | 2026-11-30 00:15:55 | `171047e5969ed210fa53340ad655d4498ba46df66031f6805ed8977e0116a844` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 70 | `lab/neon_plateau_replay/README.md` | 4184 | 2026-11-30 00:17:50 | `a980da7de270056bdde71f711a9f55a2ac70cc65b0ed4036151d7d015f04b6ef` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 71 | `lab/neon_plateau_replay/replay.py` | 2535 | 2026-11-30 00:16:51 | `6d45438ecf1ba350f1a7e7b371496091272a380a7a0effeebeb0b1ecdce466c4` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 72 | `lab/neon_plateau_replay/transcript.txt` | 413 | 2026-11-30 00:17:13 | `11ed5c39bd70af8777fa23e0c6ac47d95ee3ae41cb80e642346822ad0fb086d0` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 73 | `lab/out/analysis_run.log` | 8969 | 2026-11-30 00:17:22 | `4b91b45cb12788bbdd914bf54b04c1f37df3c4c53ac99a99a807ed157a34ed25` | untracked / ?? | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 74 | `lab/out/beta_extension.log` | 145 | 2026-11-30 00:21:35 | `782812201e01fdc6759dbac2f056f425a7fd6e60b8f412583c130a5eec948fef` | untracked / ?? | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 75 | `lab/out/beta3_D14.err` | 0 | 2026-11-29 23:33:49 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 76 | `lab/out/beta3_D14.json` | 291 | 2026-11-29 23:34:27 | `d746683c4ad31a1bcfd27d4ec6a4f4bfed38aecd97b133d96927e17cd9d4a353` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 77 | `lab/out/beta3_D15.err` | 0 | 2026-11-29 23:34:27 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 78 | `lab/out/beta3_D15.json` | 292 | 2026-11-29 23:35:35 | `d5513488a05da18280845c7e560fd8343e5bb3c231eb36f84952d83d60e410a8` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 79 | `lab/out/beta3_D16.err` | 0 | 2026-11-29 23:35:35 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 80 | `lab/out/beta3_D16.json` | 293 | 2026-11-29 23:37:50 | `e90c5fe649768d93d07ffe44e18be5de6236536d5cd978b5c7d419986791f096` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 81 | `lab/out/beta3_D17.err` | 0 | 2026-11-30 00:15:07 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | 0bdf2c9 / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 82 | `lab/out/beta3_D17.json` | 293 | 2026-11-30 00:19:04 | `cf52dad7872d9c9e23d3db38c4b3947ecbc7119bb7fb072a19e0fa5348dde87b` | 0bdf2c9 / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 83 | `lab/out/beta3_D18.err` | 0 | 2026-11-29 23:55:08 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | 0bdf2c9 / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 84 | `lab/out/beta3_D18.json` | 294 | 2026-11-30 00:02:05 | `2958ce036cc02efc799f6672664ffb4a21fc958b0d5e2aea39ec6ff6dc8a1587` | 0bdf2c9 / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 85 | `lab/out/beta3_D19.err` | 924 | 2026-11-30 00:23:56 | `d126981897640bb63f4eb2a07fd19a5112d1825a22cbd4d3b6f5dbd6ac8448dd` | 0bdf2c9 / 0bdf2c9 / M | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 86 | `lab/out/beta3_D19.json` | 0 | 2026-11-30 00:19:04 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | 0bdf2c9 / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 87 | `lab/out/beta3_D20.err` | 937 | 2026-11-30 00:21:35 | `af662f2454d41b9f945ee4c2140dc982517da790381718fd007953e40d2aa1bf` | 0bdf2c9 / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 88 | `lab/out/beta3_D20.json` | 0 | 2026-11-30 00:19:55 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | 0bdf2c9 / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 89 | `lab/out/beta3.csv` | 725 | 2026-11-30 00:17:22 | `5e70959064947d4e4c53550493f373564703644b619095ab438c26250e376b2d` | 25c8b6b / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 90 | `lab/out/coverage.csv` | 426 | 2026-11-30 00:23:56 | `7344d70e1ffb496b93bf425295a63a00672849cc5948d5131e662d09f28550dc` | e8e976c / e8e976c / M | Neon 4 (Gemini) seat (self-identified: report header, dedupe.json meta.seat; commit e8e976c "feat(neon4)") |
| 91 | `lab/out/dedupe.json` | 203096 | 2026-11-30 00:23:56 | `c79f6d7da1454bdd09f73842d7b4542c46a165a81107355aa2c9f3fb75cb4b8d` | e8e976c / e8e976c / M | Neon 4 (Gemini) seat (self-identified: report header, dedupe.json meta.seat; commit e8e976c "feat(neon4)") |
| 92 | `lab/out/entropy_check24.json` | 3644 | 2026-11-29 23:37:49 | `b5b7edb4c24f6ae305cf05e439395d4a3b541e7fca28ce02dd7ba8ad19c78c16` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 93 | `lab/out/entropy_run.log` | 1813 | 2026-11-29 23:40:32 | `cf615ffa6f7e7412c2be399e9a37f133b392ac1c72e1ec8ee16b0b1d9534ff8f` | untracked / ?? | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 94 | `lab/out/entropy.json` | 4857 | 2026-11-29 23:40:32 | `a009d5271c62ffe7bce2385a15448e7afccd626e288f129759cb9368880e362f` | ac748d0 / ac748d0 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 95 | `lab/out/lean_axioms.log` | 409 | 2026-11-30 00:09:58 | `a04ac4ee85fee37207e1a9daa43fcbbaca18bb01bd48a37b93d945dd88d4e025` | untracked / ?? | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 96 | `lab/out/results.json` | 93428 | 2026-11-30 00:17:22 | `3498fa7e0c0cc66737143740e8b51f1a51d474d1143ee9bdc5260c9b4d6f5253` | 25c8b6b / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 97 | `lab/out/run_log.json` | 7222 | 2026-11-29 21:58:50 | `9f1b5374083fbd775c4e5d5ce9d47ee7c93783a90a4fdcdbe01337da33f84b9e` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 98 | `lab/out/summary.md` | 3499 | 2026-11-30 00:17:22 | `df3d41a6c789e565a56cb093a47630435d33d4c2d6468dbb5773d7f228442979` | 25c8b6b / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 99 | `lab/sparse_formal/FormulaAudit.lean` | 5554 | 2026-11-29 23:57:27 | `0668492196c944af506e4879dabc8c7613203b4fd471cd3bd0e44315a298d54d` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 100 | `lab/sparse_formal/k6_pair_certificates.json` | 25313 | 2026-11-30 00:11:04 | `8699ca2b3aa72e3295b262e10b1917025eeb701a624c64da6c0627d98afbd036` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 101 | `lab/sparse_formal/LocalWindows.lean` | 1618 | 2026-11-30 00:10:36 | `3c8a9e972d343b24f5c2d1fd04d75eb2fcc38b6616be3f9034c5ff03aafd7c63` | ac748d0 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 102 | `lab/sparse_formal/replay_constant.py` | 4160 | 2026-11-30 00:07:44 | `7d20c70e26a0e4b984f65f5ea0bb1c1930b3034c36fb68e98dfc76b0de332ab5` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 103 | `lab/sparse_formal/verify_k6_pairs.py` | 3671 | 2026-11-30 00:11:31 | `93c7529a11d6b4427e8b4cb95d20721d3bd40f67ecdb582e563131ce4c348dee` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 104 | `lab/tests/test_dedupe.py` | 9560 | 2026-11-30 00:23:56 | `8cb796274bb3e2c3d660e81bb86d6a80b32534e284cc11d675c71c79c50043d1` | e8e976c / e8e976c / M | Neon 4 (Gemini) seat (self-identified: report header, dedupe.json meta.seat; commit e8e976c "feat(neon4)") |
| 105 | `lab/tests/test_lab.py` | 6699 | 2026-11-30 00:18:18 | `b0068c5d63cb2d20b854087e3ed544f5c16c798d5304d09a0958bb59a92e571e` | 25c8b6b / 0bdf2c9 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 106 | `lab/tests/test_registry_schema.py` | 1435 | 2026-11-30 00:06:45 | `95b429ba53a94f828a806f4adb6897cbac348b92acdb763e2f85121ebc144959` | 0bdf2c9 / 0bdf2c9 | Astra seat (GPT/Codex-family; **inferred** from file naming, "AS"/"ASB" ids, "Codex atlas" attributions in BOUND_ZOO, prose style); swept into GLM commit 0bdf2c9 / ac748d0 |
| 107 | `lab/tests/__pycache__/test_dedupe.cpython-312.pyc` | 9310 | 2026-11-29 23:59:58 | `449b676c3c1fcc6199e5ce83bd203046f9e9880e8e44df9c89ea35609541aacc` | untracked / ?? | generated bytecode from Python runs (git-ignored) |
| 108 | `lab/tests/__pycache__/test_lab.cpython-312.pyc` | 11528 | 2026-11-30 00:18:31 | `99ec0e5b10e8dfd5d32e25ac5b51e1795c6ab3b23d7c074dee8b8d57834f96e2` | untracked / ?? | generated bytecode from Python runs (git-ignored) |
| 109 | `lab/tests/__pycache__/test_registry_schema.cpython-312.pyc` | 2662 | 2026-11-30 00:12:12 | `e4316eb3380892ff5188066f9a72f47e59c06d3ff179dd964277eaddb9e09982` | untracked / ?? | generated bytecode from Python runs (git-ignored) |
| 110 | `lab/__pycache__/dedupe.cpython-312.pyc` | 46467 | 2026-11-30 00:00:33 | `698d4be5c352be47866fdc5ec932dba07ca611011d4d6873f5acf09e811f4999` | untracked / ?? | generated bytecode from Python runs (git-ignored) |
| 111 | `scripts/gen_tables.py` | 47800 | 2026-11-30 00:24:03 | `f3d773788eb88994e08e8286ba1314c66d55e22635463da7f6746bcaa9ed9d3d` | 25c8b6b / 0bdf2c9 / M | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |
| 112 | `scripts/make_manifest.py` | 1613 | 2026-11-29 23:49:21 | `847a3a225d73be07526aabdc15f9dc4bfa6d43dec2477dc8c862b11f2b7c77c0` | 25c8b6b / 49e0161 | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 113 | `docs/architecture.md` | 3145 | 2026-11-29 22:09:11 | `c4acc1a98f84b909b28f04522cefd47505bfe059c74a40b6055a917dc67d8874` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 114 | `docs/glossary.md` | 2686 | 2026-11-29 22:09:11 | `c90699130b33b66c24704631c1ecb537f5cee26519395c1fca196faf3b8c1c0c` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 115 | `docs/methods.md` | 3056 | 2026-11-29 22:09:11 | `0a31580805177f181540847c80cf960d31c0c0941d2cb059ddc07eda8db6ec43` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 116 | `.github/ISSUE_TEMPLATE/bug.yml` | 1354 | 2026-11-29 22:11:34 | `d124cdd69516566a28bcc9adb95820369d9574a82f6c351cfb30c1e296b18deb` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 117 | `.github/ISSUE_TEMPLATE/config.yml` | 327 | 2026-11-29 22:11:34 | `f8739d71aeddfec17ccf7a94e369ed7a79016b27220e7607822d55fb5658a12e` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 118 | `.github/ISSUE_TEMPLATE/feature.yml` | 769 | 2026-11-29 22:11:34 | `378960e43b351c3f5db12e7e1ca24a03b7fb83e85b59930cdf4a5cb6711dd0e7` | 25c8b6b / 25c8b6b | GLM 5.3 "Abliterated Max" (OpenCode Go) — identity line in AGENTS.md/README.md; "feat/fix/docs:" commit style; created 22:03–23:49 after the Plan-mode report |
| 119 | `.github/workflows/ci.yml` | 1188 | 2026-11-30 00:14:13 | `4d8e29c7bfb397d0d97d0f7f9d3cc9d1b8bb57cf0f8c3fbc91c7f29e21d4ac32` | 25c8b6b / 0bdf2c9 | GLM (created in 25c8b6b) + later edits by Astra seat (**inferred**: links to seats/astra-*, typographic apostrophes, AS-ids) and GLM (0bdf2c9) |


**Notes on the table.**
- `wt` marks the working-tree state at the snapshot: `M` = modified vs HEAD, `??` = untracked.
- FINDINGS.tsv changed again at 00:26:31 (AS17–AS19 added) after this snapshot. Its hash above is the 00:24 state.
- Zero-byte files have SHA-256 `e3b0c442…b855`. These are `lab/out/beta3_D19.json` and `beta3_D20.json`, failed runs whose `.err` files hold `MemoryError` tracebacks.
- Out of scope: other top-level files that are evidence from *other* agents or earlier runs were not read for claims. They are ERDOS_142.md, FRONTIER.md, SCALE_COMPARISON.md, RESEARCH_ROUTES.md, half_extension.*, period19.py, plot_halves.py, verify_halves.py, build_report.py, Erdos-142-research.pdf/.zip, half-extension.png and "Google AI Search Ideas.txt" (0 bytes, committed in 0bdf2c9). Also out of scope: erdos142-codex-computation/, opus-dossier/, neon4-dossier/, mcode-lab/, lean/, erdos142-opus-computation/, research_notes/ and reports/.

### 1.3 What git shows was committed and pushed, and when (all times local, 2026-11-29/30)

| Time | Commit (current hash) | Author lane (inferred) | What |
|---|---|---|---|
| 21:36 | — | GLM Plan mode | `REPORT FROM ABLITERATED GLM 5.3.txt` written; uncommitted until 22:14 |
| 22:14:46 | 25c8b6b (reflog: d93315d) | GLM | **Initial commit of the entire folder**: atlas files, all other models' folders, 13 files from this Opus session's research_notes, PDFs, zip, `.lake` builds |
| 22:17–22:19 | 25731c9, 295ae10, 537db75 | GLM | manifest fixes (hash git-indexed LF content); README repo link; H09 |
| 23:44 | 2fb1040, bfd254b | Opus lane | round 2; stop tracking third-party PDFs/HTML |
| 23:46:22 | ac748d0 (reflog ac9ec02) | GLM | β₃(14..16)=6/19; state-space identity; entropy to N=32; CROSS_MODEL; also swept in erdos142-opus-computation/**, 21 more research_notes files (including `X_other_opus_dossier.md`), and Astra's in-progress `lab/astra_sparse/*` and `LocalWindows.lean` |
| 23:48:36 | 00b5655 | GLM | "triple-verified" identity (Neon entropy to N=52) |
| 23:50:22 → 23:51:26 | dbc8d68 → **reset: moving to origin/main** → 49e0161 | GLM + another lane | **history rewrite**: every earlier hash changed and local main was reset to a rewritten origin |
| 23:51:43 | fa56272 | GLM | "manifest fixed point" |
| 23:56–23:57 | a25d18d, fc8e00c | Opus lane | round 3; "erratum sent, history purge record"; "record formal-conjectures#8740" |
| 00:05:00 | e8e976c | Neon 4 | Wave 2 (8/27 plateau, Lean saturation, dedupe engine, seat report) |
| 00:10:34 | 626b878 | Opus lane | "GitHub Support purge request text" |
| 00:19:43 | 0bdf2c9 | GLM | "Lean P10 patch green …; 555tery constant + T2 refutation absorbed"; swept in all Astra seat files, the `lean/` project with `.lake` binaries, mcode-lab, and a 0-byte stray text file |
| 00:23:54 | d987d4d | Opus lane | round 3 notes (my inventory snapshot HEAD) |
| 00:25:25 | 65ef245 | **Grok seat** (new; outside this corpus) | `grok-dossier/` (hostile audit R01–R71, proposed conflicts CP01–CP17, white paper + PDF, lab G1–G6) |
| 00:27:54 | 830c244 | GLM | "β₃(17)=6/19; 8/27 plateau absorbed; dedupe pipeline green (222 claims, fixed point 215/5/2)"; swept in Astra's step-27 work and mcode-lab files |
| 00:28:33 | 47eb96e | GLM | manifest refresh |

`git status -sb` shows `main...origin/main` with nothing ahead or behind, so every commit above is pushed.

---

## 2. Claim inventory

**How to read the tables.**
- Keys follow the canonical scheme (`BOUND|…`, `VALUE|…`, `DENSITY|…`, `STATUS|…`, `FORMAL|…`, `COMPUTE|…`, `CONSTRUCT|…`, `META|…`, `HYP|…`, `GAP|…`).
- "Their label" is the corpus's own label or status.
- Locations are file + section/id. Line numbers are as of my read, and many files moved during the session.
- Flags: **LR** = looks-right, **SU** = suspicious, **LW** = likely-wrong, **CT** = can't-tell.
- Attribution: rows from non-GLM seats are marked [Astra], [Neon] or [Opus-lane].
- Item counts: §2.1 61 bounds, §2.2–2.6 ≈95 atlas statements, §2.7–2.12 ≈110 hypothesis/myth/program/source/meta items, §2.13 ≈45 Plan-mode report items, §2.14 ≈75 seat-report items, §2.15 ≈20 lab outputs, §2.16 60 portals + 20 zones, and §2.17 183 FINDINGS rows.

### 2.1 Bound register — `BOUND_ZOO.csv`, one row per entry (61 rows at the 00:24 snapshot; ids as in the file)

| Key | Claim as stated (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|
| `BOUND\|k=3\|upper\|Raghavan2026\|N exp(-c (log N/log log N)^{1/6})` | r_3 ≤ N exp(−c(log N/loglog N)^{1/6}) | reported | arXiv 2603.27045v3 Thm 1.4 | B001 | **LR** — Thm 1.4 v3 verified: "more specifically exp(−Ω(log^{1/6}N·loglog^{−1/6}N))N". The abstract states the weaker loglog^{−1}. |
| `BOUND\|k=3\|upper\|Kiral2026\|N exp(-c (log N)^{1/6})` | log log loss removed | unverified | Zenodo 24643030 | B002 | **CT** — Zenodo record (29 Nov 2026) exists and claims removal of the "iterated-logarithmic loss"; the proof is unchecked. |
| `BOUND\|k=3\|upper\|BloomSisask2023\|N exp(-c (log N)^{1/9})` | superseded | verified | arXiv 2309.02353 | B003 | **LR** — known. "Verified" means published, not recomputed. |
| `BOUND\|k=3\|upper\|KelleyMeka2023\|N exp(-c (log N)^{1/12})` | first quasipolynomial | verified | arXiv 2302.05537 | B004 | **LR** |
| `BOUND\|k=3\|upper\|BloomSisask2020\|N/(log N)^{1+c}` | broke log barrier | verified | arXiv 2007.03528 | B005 | **LR** |
| `BOUND\|k=3\|upper\|Sanders2011\|N (loglog N)^5/log N` | log barrier | verified | Ann. Math. 174 | B006 | **LW (minor)** — Bloom (arXiv 1405.5800) says the ^5 came from a calculation error and the method gives ^6; later tables list ^6. |
| `BOUND\|k=3\|upper\|Roth1953\|O(N/loglog N)` | first nontrivial | verified | JLMS 28 | B007 | **LR** |
| `BOUND\|k=3\|lower\|EHPS2024\|N exp(-(2√ln(24/7)+o(1))√ln N)` | EHPS, natural logs | reported | arXiv 2406.12290 | B008 | **LR** — EHPS Thm 1.1: C=2√log₂(24/7)≈2.667 base-2, equal to 2.220039 in natural logs. |
| `BOUND\|k=3\|lower\|EHPS2024\|N 2^{-(2√log2(24/7)+o(1))√log2 N}` | base-2 form | reported | same | B009 | **LR** |
| `BOUND\|k=3\|lower\|Behrend1946\|N 2^{-(2.828+o(1))√log2 N}` | classical sphere | verified | PNAS 32 | B010 | **LR** — 2√2 base-2, equal to 2√(2 ln2)=2.3548 natural. |
| `BOUND\|k=4\|upper\|GreenTao2017\|N/(log N)^c` | some c>0 | verified | Mathematika 63 | B011 | **LR** |
| `BOUND\|k>=5\|upper\|LengSahSawhney2024\|N/exp((loglog N)^{c_k})` | c_k>0, not summable | verified | arXiv 2402.17995 | B012 | **LR** |
| `BOUND\|k>=3\|upper\|OpenAI2026\|C_k N exp(-c_k (log N)^{ε_k})` | paper-only | paper-only | OpenAI family 159 | B013 | **CT** — not checked. |
| `BOUND\|k>=3\|upper\|OpenAI2026Lean\|C N exp(-c (loglog N)^{1+η})` | kernel-checked weaker bound | proof-checked | openai/math Lean | B014 | **CT** — teorth YAML confirms an openai/math Lean proof is linked for #3. The bound shape and "proof-checked" are second-hand. |
| `BOUND\|k>=3\|lower\|Rankin/OBryant/Hunter\|N exp(-C_k (log N)^{1/⌈log2 k⌉})` | digital staircase | reported | Rankin 1961; O'Bryant 2011; Hunter 2024 | B015 | **SU** — the shape is right (O'Bryant), but arXiv 2401.16106 (Hunter) is a *3-AP* paper merged into EHPS (verified), not a k-AP staircase source. |
| `VALUE\|r_3(211)=43\|OEIS A003002` | last tabulated | verified | OEIS b-file | B016 | **LR** — b-file verified: n=0..211, a(211)=43. |
| `VALUE\|r_3(212)∈{43,44}\|Ergezer2026` | hard pocket | reported | arXiv 2606.04016 | B017 | **CT** |
| `VALUE\|r_4(142)=58\|OEIS A003003` | last tabulated | verified | b-file | B018 | **CT** — not fetched; their lab reads the b-file copy in opus-dossier. |
| `VALUE\|r_5(115)=67\|OEIS A003004` | last tabulated | verified | b-file | B019 | **CT** |
| `VALUE\|r_6(147)=95\|OEIS A003005` | last tabulated | verified | b-file | B020 | **CT** |
| `DENSITY\|beta_3(D=12)=56/177` | period 177 | verified | finite_range.json | B021 | **LR** — Codex certificate; states=96,847=I₃(24) and edges=140,840=I₃(25), both matching OEIS A051013. |
| `DENSITY\|beta_3(D=13)=6/19` | period 19 | verified | finite_range.json | B022 | **LR** |
| `DENSITY\|beta_3(D=19)∈[8/27,875/2774]` | historical; ASB09 exact | reported | Codex | B023 | **LR** — 875/2774=0.31543<6/19. Superseded by the exact 8/27. |
| `BOUND\|k=3\|window\|synthesis\|1/6 ≤ liminf log G_3/loglog N ≤ limsup ≤ 1/2` | defect window | derived | ATLAS §1 | B024 | **LR** — conditional on the Raghavan preprint. |
| `COMPUTE\|r_3/r_4 at N=142\|0.568965…` | finite ratio | computer-assisted (was "computed") | opus lab E7 | B025 | **LR** — 33/58. |
| `COMPUTE\|r_4/r_5 at N=115\|0.746268…` | finite ratio | computer-assisted | opus lab E7 | B026 | **LR** — 50/67. |
| `COMPUTE\|r_5/r_6 at N=115\|0.870129…` | finite ratio | computer-assisted | opus lab E7 | B027 | **LR** — 67/77. |
| `STATUS\|∃ j∈[3,64]: liminf r_j/r_{j+1}=0\|derived` | rewritten by Astra; originally "r_3/r_4→0 for some j" | derived | FRONTIER §3 | B028 | **LR (as corrected)** — Raghavan exp(−c(log N)^{1/6}) vs O'Bryant r_65 ≥ N exp(−C(log N)^{1/7}) gives r_3/r_65→0, and pigeonhole on the 62 ratios does the rest. The original wording was wrong (Neon N14). |
| `STATUS\|Erdős #3, k=3\|proved` | Bloom–Sisask 2020 | verified | arXiv 2007.03528 | B029 | **LR** — corrected from an earlier "k≥4 paper-only / mixed" row that conflicted with B014. |
| `STATUS\|Erdős #3, k≥4\|reported (OpenAI Lean)` | uses the weaker B014 input | reported | openai/math@adc7f124, docs/159 | B029H | **CT** — teorth YAML corroborates "open (Lean)" with the quoted note. |
| `STATUS\|Erdős #140\|proved (Kelley–Meka)` | r_3 ≪ N/(log N)^C ∀C | verified | erdosproblems/140 | B030 | **LR** |
| `STATUS\|Erdős #139\|proved (Szemerédi 1975)` | r_k=o(N) | verified | Acta Arith. 27 | B031 | **LR** |
| `BOUND\|cap set F_3^n\|two-sided\|Edel;EllenbergGijswijt\|2.2^n ≤ r ≤ 2.756^n` | exact base open | reported | Annals 2017 | B032 | **LR (minor)** — "Edell" is a misspelling of Edel; the current lower base is ≈2.2202 (from memory). |
| `BOUND\|sum-free\|exact\|classical\|⌈N/2⌉` | top half/odds | verified | folklore | B033 | **LR** |
| `BOUND\|Sidon\|asymptotic\|ErdosTuran\|F_2(N)~√N` | constant 1 | verified | classical | B034 | **LR** |
| `BOUND\|R(3,k)\|asymptotic\|AjtaiKomlosSzemeredi\|~k²/log k, constant 1` | exact asymptotic | verified | classical | B035 | **LW** — only Θ(k²/log k) is known. Shearer gives (1+o(1)) above; the lower bound is (1/3+o(1)) (CJMS 2025), possibly 1/2 (2025–26 survey). Web-checked. |
| `BOUND\|no-three-in-line\|two-sided\|classical\|n ≤ max ≤ 2n` | exact open | verified | classical | B036 | **LR** (trivial bounds) |
| `BOUND\|distinct distances\|two-sided\|GuthKatz\|Ω(N/log N) ≤ D(N) ≤ O(N/√log N)` | exponent open | reported | Annals 2015 | B037 | **LR** |
| `BOUND\|van der Waerden W(2,k)\|two-sided\|classical\|"exponential bounds"` | exact open | verified | classical | B038 | **LW (minor)** — the known upper bounds are tower-type (Gowers), not exponential (from memory). |
| `STATUS\|density Hales–Jewett\|solved (Polymath 2016, Annals 2017)` | qualitative | verified | Annals 2017 | B039 | **SU** — the Polymath DHJ paper is Annals 2012 (from memory); Furstenberg–Katznelson 1991 came first. |
| `STATUS\|Kakeya\|finite field solved (Dvir 2009); real open` | — | verified | JAMS 2009 | B040 | **SU** — the 3-D real case was announced proved in 2025 (Wang–Zahl preprint; from memory). |
| `HYP\|Ruzsa generic invariant equations power-law; AP degenerate` | conjecture | reported | Ruzsa 1993 | B041 | **LR** (framing) |
| `STATUS\|order of magnitude of r_k(N)\|open for every k` | — | verified | erdosproblems/142 | B042 | **LR** |
| `DENSITY\|beta_3(D=13..18)=6/19` | "new exact certificates"; D=18 graph 7,207,773 states = I₃(36) | computer-assisted | lab/out/beta3_D14..18.json | B043 | **LR but trivial** — my check: the period-19 word is 3-AP-free mod 19 for all steps 1..18, so β₃(13)=6/19 forces 6/19 on all of D=13..18. I₃(36)=7,207,773 matches A051013. |
| `COMPUTE\|D=19 period-bounded search\|max over periods 1..68 is 8/27 (period 27)` | period-bounded optimum | computer-assisted | opus cross_model_audit + period19.py | B044 | **LR** — the Cantor set {0,1,3,4,9,10,12,13} mod 27 already attains 8/27 for D≤26 (my check). |
| `DENSITY\|beta_3(D=19..26)=8/27` | drop 10/513; C++ verifier V=14,273,328, E=19,925,242, 129 rounds | computer-assisted | Neon Rust + Astra C++ replay | B052 | **LR** — 6/19−8/27=10/513 (checked). The period-27 word checks out for steps ≤26 (my check). V and E equal A051013 a(38) and a(39). The upper certificate was not rerun by me. |
| `COMPUTE\|I_3(N) exact to N=32; log2 I_3/r_3∈[1.60,1.78] (N=20..32)` | counting bridge data | computer-assisted | lab/out/entropy.json | B045 | **LR but not new** — OEIS A051013 (verified) lists I₃ to n=40 in DATA and n=80 in its b-file. The atlas never cites A051013. |
| `COMPUTE\|state-space identity\||states(β₃(D))|=I₃(2D), D=1..16` | identity | computer-assisted | lab/out/results.json | B046 | **LR** (elementary; see §4) |
| `VALUE\|r_3 exact to N=152 (C solver); max-set counts = A262347 to N=108\|Opus computation` | "extends OEIS 211? no: 152<211" | reported | erdos142-opus-computation | B047 | **CT** — another lane; the wording is muddled. |
| `CONSTRUCT\|555tery Lean construction\|r_3(N) ≥ N exp(−C√log N) ∀C>2√ln(250/73)=2.219010…` | improves EHPS 2.220039; exponent 1/2 | proof-checked | seats/astra-constant-replay.md; GitHub 555tery @b5741cbf | B050 (briefly B048) | **LR** — pinned Lean file and both theorems verified to exist (raw GitHub; no sorry/axiom/admit/native_decide seen). 250·7=1750<24·73=1752 (checked). The kernel replay is the Astra seat's. |
| `BOUND\|k=3\|no fixed log power\|derived\|r_3/(C N/(log N)^A)→0 ∀A,C` | refutes T2 shape | derived | Raghavan Thm 1.4; astra-formula-audit | B049 | **LR** — Kelley–Meka already suffices. |
| `BOUND\|k=3\|lower(core size)\|Astra2026\|s_N ≥ exp(c_K (log N/loglog N)^{1/3})` [Astra] | sparse-core size | derived | astra-sparse-differences A2 | ASB01 | **LR** |
| `DENSITY\|gamma_k(s)\|r_k(s)/(4s−2) ≤ γ_k(s) ≤ r_k(s)/s` [Astra] | uniform in k,s | derived | A1 | ASB02 | **CT** — plausible circle-lifting proof; not checked in detail. |
| `DENSITY\|gamma_k(2), prime k\|(k−1)²/(k²−k+1) at {1,k}` [Astra] | exact | derived | astra-pair-formulas | ASB03 | **LR** (spot-checked k=3, k=5 entries) |
| `DENSITY\|gamma_4(2)=2/3 at {1,2}` [Astra] | composite | derived | same | ASB04 | **LR** |
| `DENSITY\|gamma_3(3)=1/2 at {1,2,3}` [Astra] | Lonely Runner | derived | A4 (Kravitz) | ASB05 | **LR** |
| `DENSITY\|gamma_3(4)=4/9 at {1,2,3,4}` [Astra] | conditional on Yi–Gill–Bu | paper-only | A5; arXiv 2610.40694 | ASB06 | **CT** |
| `DENSITY\|1/3 ≤ gamma_3(5) ≤ 16/37` [Astra] | — | derived | A6 | ASB07 | **LR** (witness checked: 16 ones in 37) |
| `DENSITY\|beta_3([D])=8/27, 19≤D≤26` [Neon/Astra] | exact | computer-assisted | Neon jsonl; neon_plateau_replay | ASB09 | **LR** (as B052; duplicate row) |
| `DENSITY\|beta_3(D=27)∈[2/7, 517/1746]` [Astra] | strict drop below 8/27 | computer-assisted | lab/astra_step27*/README | ASB10 | **CT** — in progress during my read; the README said "inherited" while giving a new number. |
| `DENSITY\|gamma_{p+1}(2)=(p−1)/p at {1,2}` [Astra] | p odd prime | derived | astra-pair-formulas | ASB08 | **LR** |

### 2.2 Frontier and N-flow statements in ATLAS / AGENTS / README (GLM)

| Key | Claim as stated (short) | Their label | Source | Location | Flag — reason |
|---|---|---|---|---|---|
| `STATUS\|k=3 frontier\|1/9 superseded by 1/6` | "The prior dossier said 1/9. It is not." | verified (SELF_MODEL §5) | Raghavan v3 | README §"correction"; ATLAS §0.1, §1.2 | **LR** — the *label* "verified" is inflated (preprint). |
| `META\|Raghavan date\|"May 2026 theorem"` | — | — | arXiv | ATLAS §0.1, SOURCES S09 | **LR** — v1 27 Mar, v2 1 May, v3 15 May 2026. |
| `META\|window not shape\|"shape pinned down" too strong; exponent limit may not exist` | — | fixed | FRONTIER | README; ATLAS §1.2; MYTHS M02 | **LR** |
| `META\|four targets\|exponent ≠ constant ≠ multiplicative ≠ relative` | T-relative = #142 | derived | ATLAS §1.1 | ATLAS §1.1; HYPOTHESES | **LR** — after Astra's fix. The GLM's original T-multiplicative row (o(1) in the exponent) was **LW**. |
| `META\|example\|adding (log N)^{1/4} to c√log N keeps exponent and constant but changes the size by an unbounded factor` | — | — | — | ATLAS §1.1 | **LR** |
| `META\|G_k(N)=o(log N) and r_k=N^{1−o(1)}` | — | — | constructions | ATLAS §1.1 | **LR** |
| `BOUND\|k=4\|window\|wide` | upper GT17; lower ≥ k=3 construction | — | — | ATLAS §1.3 | **LR** |
| `STATUS\|k=3 improvement transfers to k≥4\|not automatic` | "central open structural question" | — | — | ATLAS §1.3 | **LR** |
| `META\|N-flow lineage\|Roth→Gowers→Sanders→Bloom–Sisask→Kelley–Meka→Raghavan` | — | — | — | ATLAS §2.1 | **SU (minor)** — Gowers is the k≥4 line. The k=3 lineage omits Heath-Brown, Szemerédi, Bourgain and Bloom 2016. |
| `META\|"upper bound improved 1/12→1/6 in three years; lower bound exponent 1/2 for 80 years"` | — | — | — | ATLAS §4.1 | **LR** (constants did move: 2024, 2026) |
| `META\|"the 198-page OpenAI paper narrows k≥4 but gives no asymptotic; k=3 exponent not improved (authors' claim)"` | — | reported | OpenAI | ATLAS §4.2; FORMALIZATION §5 | **CT** |
| `BOUND\|k=3\|upper\|Sanders2011\|(loglog N)^5/log N` | ATLAS §4.1 table row | — | — | ATLAS §4.1 | **LW (minor)** — as B006. |
| `META\|"the lower bound has stayed at 1/2 for 80 years; the gap is the method-vs-truth gap"` | — | — | — | ATLAS §4.1 | **SU** — interpretive. |

### 2.3 D-flow (bounded-difference) statements (GLM unless marked)

| Key | Claim as stated (short) | Their label | Source | Location | Flag — reason |
|---|---|---|---|---|---|
| `DENSITY\|beta_k(D) exists, is rational, attained by a periodic word (max-plus cycle mean)` | — | — | Raff–Zeilberger | ATLAS §2.1, §3.1 | **LR** |
| `DENSITY\|beta_k(D) non-increasing in D` | — | — | — | ATLAS §2.3 | **LR** |
| `DENSITY\|sandwich\|β_k(D) ≤ δ(L_D) ≤ (1+D/L_D)β_k(D)` | L_D=(k−1)D+1 | derived | SCALE_COMPARISON | ATLAS §2.2, §3.1 | **LR** |
| `DENSITY\|scale comparison\|δ(L_D)/β_k(D)→1 off a log-density-zero set of D` | "partial commutation theorem" | derived | SCALE_COMPARISON | ATLAS §0.3, §2.2 | **CT** — prior-work proof outside the corpus. |
| `DENSITY\|dyadic variation\|0 ≤ F(b)−F(a) ≤ log 2 + F(b−a−1) ≪_k (1+b−a)^α` | F(j)=log(2^j/r(2^j)) | derived | SCALE_COMPARISON | ATLAS §2.2 | **LR for k=3** (product A+2n·B). For general k the additive constant should be ≈log(k−1) (SU, minor). |
| `DENSITY\|harmonic-window averaging bound (1/H)Σ E(D)/D ≪ log(H+2)/H^{1−α}` | — | derived | SCALE_COMPARISON | ATLAS §2.2 | **CT** |
| `HYP\|slow variation δ(⌊cn⌋)/δ(n)→1 removes exceptional cutoffs` | "most concrete route" | — | — | ATLAS §2.2 | **LR** as a conditional |
| `DENSITY\|beta_3(D), D=1..16\|2/3,2/3,1/2,4/9×5,2/5,4/11,1/3,56/177,6/19×4` | "published table (Raff–Zeilberger, independently verified)" | verified | finite_range.py | ATLAS §3.2; README | **LR** — {0,1,3,4} mod 9 and the period-19 word checked by me. |
| `DENSITY\|beta_4(D), D=1..6\|3/4,2/3,2/3,3/5,4/7,4/7` | — | verified | Raff–Zeilberger | ATLAS §3.2 | **LR** for D=1 ((k−1)/k); **CT** otherwise. |
| `DENSITY\|beta_5(D), D=1..5\|4/5,4/5,4/5,4/5,2/3` | — | verified | same | ATLAS §3.2 | **CT** (β(1)=4/5 ok) |
| `COMPUTE\|4/9 forced by 54 of 256 subsets of {1..8}; 13 minimal sufficient; 19 maximal insufficient; dilates {1,2,3,4},{2,4,6,8}` | — | verified | constraint_cores | ATLAS §3.2, §14.2; DEDUPE §6 | **LR** (three implementations agree per CROSS_MODEL) |
| `DENSITY\|beta_3(D=12)=56/177 detail\|96,847 states; 140,840 transitions; 177-cycle unique; first new step 13; 10 starts; ≥8 deletions → 48/177` | — | — | Codex | ATLAS §3.3 | **CT** for the combinatorial details. The state/edge counts match A051013 (LR). |
| `DENSITY\|drop 56/177 − 6/19 = 2/3363` | — | — | — | ATLAS §3.3 | **LR** (checked) |
| `DENSITY\|beta_3(D=19)\|exact value open (8/27 ≤ α ≤ 875/2774)` | original | — | Codex | ATLAS §3.3 (original); D03 | **Superseded** — exact 8/27 (Neon + replay), now marked fixed in ATLAS §12. |
| `HYP\|D1\|log(1/β_k(D)) = (c_k+o(1))(log D)^{1/⌈log2 k⌉}` | conjecture (ours) | conjecture | — | ATLAS §3.4; HYPOTHESES D1 | **LR as a labelled conjecture.** Small-D fits cannot discriminate (their own caveat). |
| `HYP\|D2\|β_k(⌊cD⌋)/β_k(D)→1` | conjecture | conjecture | — | ATLAS §3.4 | **LR as a conjecture** |
| `META\|"If D1 and D2 hold, the scale comparison gives r_k = N exp(−(c_k+o(1))(log N)^{1/⌈log2 k⌉}) — O-C1. Cleanest route … to #142"` | — | derived | — | ATLAS §3.4; HYPOTHESES D2; SELF_MODEL §5 | **LW** — D1 alone gives O-C1 via the additive sandwich (D17), so D2 is not needed for that step. O-C1 has o(1) *in the exponent* and is a T-constant statement, not #142 (T-relative). This contradicts the atlas's own four-target discipline. |
| `DENSITY\|D-flow locked to N-flow\||log(1/β_k(D)) − G_k(L_D)| ≤ log(k/(k−1))` | — | derived | — | ATLAS §3.5(3) | **LR** — an important negative: the D-flow cannot reveal the exponent independently. |
| `COMPUTE\|state-space identity\||states(D)| = I_3(2D)` with a two-line proof | "Theorem" | computer-assisted | lab | ATLAS §3.5; CROSS_MODEL R5 | **LR** — proof correct. Data D=1..19 equal OEIS A051013 a(2D). |
| `COMPUTE\|cost forecast\|×1.44 per D; 3.6M–10M states for D=17..20; pure Python infeasible beyond D≈18` | — | derived | — | ATLAS §3.5(2); CROSS_MODEL R5; D15 | **LW** — the growth is ≈2.0× per D (≈1.42 is per N). Actual states: 3,623,774; 7,207,773; 14,273,328; 27,893,419 (A051013). Pure Python did solve D=17 and D=18 (with retries); D=19 and D=20 hit MemoryError. |
| `COMPUTE\|small-D power-law fit slope≈0.34, R²≈0.87; all exponents R²≈0.86 (D≤13)` | "cannot discriminate" | computer-assisted | e2e-results | ATLAS §3.5; AGENTS traps | **LR** — 0.857–0.874 at D≤13; 0.887–0.907 at D≤16. Their caveat is appropriate. |
| `COMPUTE\|β(2D)/β(D), D=1..8 = 1, 2/3, 8/9, 1, 9/11, 42/59, 27/38, 27/38` | "slow variation untestable" | computer-assisted | results.json | ATLAS §3.5(4) | **LR** (arithmetic checked) |
| `HYP\|"If β_3(D) has no smooth decay (plateaus, jumps), the N-limit may fail to exist (T4)"` | — | — | — | ATLAS §3.4 | **SU** — plateaus are compatible with an asymptotic. Weak inference. |

### 2.4 Counting / entropy bridge

| Key | Claim | Their label | Source | Location | Flag — reason |
|---|---|---|---|---|---|
| `STATUS\|log2 I_k(N) ≥ r_k(N)` | every subset of an extremiser is legal | — | — | ATLAS §7.1 | **LR** |
| `STATUS\|BLS2016\|log2 I_k = O(r_k) along infinitely many N` | — | — | arXiv 1605.03172 | ATLAS §7.1 | **LR** (consistent with the MOR abstract) |
| `STATUS\|MorrisOrtegaRue2026\|log2 I_k = Θ(r_k) all N (k≥3); ratio 1+o(1) infinitely often (k≥5)` | — | verified/reported | arXiv 2607.17746 | ATLAS §7.1; SOURCES S25 | **LR** — MOR abstract verified (20 Jul 2026). |
| `STATUS\|PollardCodex2026\|log2 I_k/r_k→1 on a log-density-one set` | AI-assisted manuscript | reported | projectdiderot | ATLAS §7.1; S26 | **CT** — tier "S" is generous for an AI-generated manuscript. |
| `COMPUTE\|I_3(N), N=1..32 (DFS) and ratio range` | — | computer-assisted | lab/entropy_count.py | ATLAS §3.5 | **LR** — values match A051013 exactly. |
| `META\|"finite-temperature estimates can lose up to N log2/log z"` | — | — | — | ATLAS §7.2 | **CT** |
| `COMPUTE\|Salem–Spencer counting model\|count(N)/N^{log_3 2} = 1 at 3^j and 2^{1−α}=1.2915 at 2·3^j; "two subsequential limits"; no constant C` | "verified model" | computer-assisted | lab (hard-coded) | ATLAS §7.2; HYPOTHESES N1; C26; lab/analysis.py | **LW** in detail — the values at those subsequences are right, but the limit points form an interval with limsup 2^{log₃2}≈1.548563, reached at N=(3^{t+1}+1)/2 (my computation; also Neon N13). The "no constant" conclusion stands. The lab *hard-codes* the two numbers, so the label "computer-assisted" is inflated. |
| `GAP\|quantifier gap\|log-density-one vs all-N; #142 needs all large N` | — | — | — | ATLAS §7.3 | **LR** |

### 2.5 Constructions, local maxima, saturation, LP, countermodel

| Key | Claim | Their label | Source | Location | Flag — reason |
|---|---|---|---|---|---|
| `HYP\|O-C1 digital staircase\|r_k = N exp(−(c_k+o(1))(log N)^{1/⌈log2 k⌉})` | "our synthesis" | conjecture | Rankin/O'Bryant | ATLAS §5.1; HYPOTHESES | **LR as a labelled conjecture.** It is T-constant level, not #142. |
| `CONSTRUCT\|c_3 upper\|c_3 ≤ 2√(ln2)·√log2(24/7) ≈ 2.220 → now ≤ 2√ln(250/73)` | — | — | EHPS; 555tery | ATLAS §5.1–5.2; HYPOTHESES T1 | **LR** |
| `META\|"the exponent is the binary information content of k; the constant is a sphere-packing constant"` | — | — | — | ATLAS §5.1; SELF_MODEL §3 | **SU** — speculation stated as fact. |
| `CONSTRUCT\|constants table\|Behrend 2√2≈2.828 / 2.354; Elkin same constant (better log factor); EHPS 2.667/2.220; 555tery 2√log2(250/73) / 2.219010` | — | — | — | ATLAS §5.2 | **LR** — my arithmetic: 2.828427 / 2.354820, 2.666539 / 2.220039, 2.219010. |
| `CONSTRUCT\|EHPS building block "area approaching 7/24"` | — | — | EHPS | ATLAS §5.2; PROGRAMS P12 | **CT** |
| `COMPUTE\|half-extension game\|9 of 50 exhaustive cases rule out every optimal left half; table (k=3: m=7,12,14,18,20; k=4: m=15)` | — | computer-assisted | prior work | ATLAS §0.4, §6.1; README | **CT** — the r values in the table agree with OEIS (r_3(14)=8, r_3(28)=11, r_3(36)=14, r_3(40)=15). |
| `COMPUTE\|(3,12): best union of two local-maximum subsets is 9 while r_3(24)=10; (5,8): 12 vs 13` | — | — | prior | ATLAS §6.1 | **CT** |
| `CONSTRUCT\|ternary Cantor C_t is 3-AP-free and saturated in [0,3^t)` | digit argument (a,b) choices for digits 0,1,2 | derived | — | ATLAS §6.2 | **LR** (my check of the digit map) |
| `CONSTRUCT\|t=3: points 15..27 blocked, 28 addable` | 1-indexed | — | — | ATLAS §6.2 | **LR** (consistent with the 1-indexed shift) |
| `CONSTRUCT\|Cantor density (2/3)^t = N^{log_3 2 − 1} = N^{−0.369}` | — | — | — | ATLAS §6.2 | **LR** |
| `META\|non-optimal substructure: DP must keep boundary descriptions` | — | — | — | ATLAS §6.3 | **LR** (supported by the counterexamples) |
| `CONSTRUCT\|saturation bound\|N−s ≤ (k−1)C(s,2) ⇒ s ≥ c√N` | "each pair has at most k−1 completions" | derived | RESEARCH_ROUTES | ATLAS §8.1 | **LW (detail)** — for k=3 a pair {a,b} has up to 3 completions (2a−b, (a+b)/2, 2b−a), so k−1=2 is wrong. The conclusion s≫√N survives; Neon's √(2N/3) uses 3. |
| `HYP\|S1\|smallest saturated set N^{1/2+o(1)} (k=3)` | conjecture | conjecture | — | HYPOTHESES S1 | **LR as a conjecture.** Neon N07 claims Θ(√N) in Lean (CT). |
| `CONSTRUCT\|LP\|fractional relaxation has constant point (k−1)/k; level-1 LP linear` | "naive LP useless" | derived | — | ATLAS §8.2 | **LR** |
| `META\|hitting set τ=N−r; additive error must be o(r) not o(N)` | — | — | — | ATLAS §8.2 | **LR** |
| `HYP\|N2 countermodel\|Φ(t)=a((1+t)^γ−1)+bΣmin(1,max(0,t−2^i)); U(n)=⌈n e^{−Φ(log n)}⌉ is monotone, subadditive, increments ≤1, almost multiplicative, sporadic losses 2^{−b}` | "verified construction; derived" | derived | RESEARCH_ROUTES | ATLAS §9; HYPOTHESES N2 | **LR** — aγ+b<1 makes n e^{−Φ(log n)}/n decreasing and the increments ≤1 (my check). This is a no-go for *inference*, not for the problem. |

### 2.6 Formalisation statements

| Key | Claim | Their label | Source | Location | Flag — reason |
|---|---|---|---|---|---|
| `FORMAL\|FormalConjectures/ErdosProblems/142.lean@b33be91\|erdos_142\|answer := sorry; no hypothesis on k` | quoted signatures | verified | 142.lean | FORMALIZATION §1 | **LR** — verified against the pinned raw file (all four declarations and attributes). |
| `FORMAL\|142.lean\|erdos_142.variants.lower\|(hk : 1<k): r =o N/log N` | "1<k vs none" | verified | same | FORMALIZATION §1, F05 | **LR** — verified. Note the variant is an *upper* bound o(N/log N) despite its name. |
| `FORMAL\|142.lean\|variants.isTheta, variants.three\|no k hypothesis; answer sorry` | — | verified | same | FORMALIZATION §1, F04 | **LR** — verified. |
| `FORMAL\|opus-dossier/lean/Opus142Vacuity.lean\|erdos_142_with_tautological_answer\|IsEquivalent.refl` | vacuity | proof-checked | Opus lane | FORMALIZATION §2; ATLAS §10.1 | **LR** (trivial). The label is second-hand: PROVENANCE.md says "checked by reading, not by a kernel run in this repo". |
| `FORMAL\|Opus142Vacuity.lean\|isAPOfLengthFree_zero / maxCard 0 N = N\|k=0 degenerate` | — | proof-checked | Opus lane | FORMALIZATION §2 | **LR** |
| `FORMAL\|AP/Basic.lean\|IsAPOfLengthWith\|d is a natural; d=0 gives a singleton; agrees with "non-trivial" for subsets of [N]` | — | — | upstream | FORMALIZATION §3 | **LR** |
| `FORMAL\|142.lean\|F03\|"~ needs eventually nonzero answer"` | hole (original) | verified | — | FORMALIZATION F03 (original); S03 | **LW** (superseded) — Astra's `candidate_nonzero` shows positivity transfers. F03 was rewritten; S03 was not. |
| `FORMAL\|142.lean\|answer codomain ℕ→ℝ not ℝ≥0` | issue | — | — | F06 | **LR** (non-issue) |
| `STATUS\|Erdős #3\|teorth: prize $5000; informal open; formal "Lean" (2026-10-16); note "Linked as the formal proof of erdos_3 in formal-conjectures (#6898). Not yet digested…"` | conflict | verified | teorth YAML | FORMALIZATION §4; ATLAS §10.3 | **LR** — verified verbatim. |
| `STATUS\|Erdős #142\|teorth: $10000; open; formal_status unformalized; formalized yes; 1 forum post; OEIS A003002–5` | — | verified | teorth YAML | S04; FINDINGS | **LR** — verified. |
| `FORMAL\|FORMALIZATION §6 patch\|add (hk : 3 ≤ k); add axiom erdos_142.answer_pos` | proposal | — | — | FORMALIZATION §6 | **SU** — introducing an `axiom` into a conjecture statement is bad practice (Neon N10 flagged this but misattributed it to Astra). The FormulaClass struct with `eval := r` stays vacuous (Neon N11). |
| `FORMAL\|lean/Erdos142Patched.lean (P10)\|RelOne; Formula grammar var,const,add,sub,mul,div,pow,log₂ (ℕ-valued); erdos_142_patched (hk : 3 ≤ k) := sorry` | "Lean P10 patch green" | kernel-checked aux lemmas | lean/ (outside corpus) | FORMALIZATION §8; HARDENING H13; lab/out/lean_axioms.log | **SU** — if the grammar really is ℕ-valued with only these operations (no exp, no real sqrt), it probably cannot express a Behrend-type candidate N·exp(−c√log N) to ratio 1. The "patched" statement may then be *stronger than* the informal problem and possibly unprovable for trivial reasons. Auxiliary lemmas are trivial: `r_three_one`, `relOne_refl`, `zero_answer_fails`. The axioms log matches what is claimed (sorryAx only in the conjecture). Not verified: lean/ is outside the corpus. |
| `FORMAL\|lab/sparse_formal/FormulaAudit.lean [Astra]\|maxCard_pos, candidate_nonzero, exclude_littleO_scale, positive_diagonal, grammar_nonvacuity, equivalent_exp_iff_defect, bounded_gap_example\|axioms [propext, Classical.choice, Quot.sound]` | kernel-checked against host formal-conjectures + Mathlib 0df444a | proof-checked | astra-formula-audit | lab/sparse_formal | **LR** — statements read correctly and the proofs look standard. Not compiled by me. |
| `FORMAL\|lab/sparse_formal/LocalWindows.lean [Astra]\|sevenWindow, sevenPeriodic (mask 45), rejectedMask (mask 51 false), ninePeriodic (mask 27)` | `by decide` | proof-checked | — | LocalWindows.lean | **LR** for the current version (masks checked by hand). The **committed ac748d0 version asserted `cyclicFree 51 7 [1,3] = true` by `decide`, which is false**: that pushed file would not compile. |
| `FORMAL\|teorth schema\|formal_status = proof status; formalized = statement status` | — | — | — | AGENTS traps; ATLAS §10.2 | **LR** |
| `META\|"kernel-checked is not the same as human-digested"` | epistemic regime | — | teorth note | FORMALIZATION §4 | **LR** |


### 2.7 Hypotheses register — `HYPOTHESES.md` (GLM; T1–T3 and the target table were edited by Astra)

| Key | Statement (short) | Their status / label | Evidence they cite | Location | Flag — reason |
|---|---|---|---|---|---|
| `HYP\|T1 Behrend-optimal: r_k = N exp(−(c_k+o(1))(log N)^{1/⌈log2 k⌉}); k=3 exponent 1/2, c_3 ≤ 2√ln(250/73)\|conjecture` | open | Behrend, Elkin, EHPS, Kalai 2024 | T1 | **LR** as a conjecture |
| `HYP\|T2 log-power N/(log N)^{θ+o(1)}\|refuted (k=3)` | refuted / derived | Raghavan Thm 1.4 | T2 | **LR** — but already refuted by Kelley–Meka 2023, so Raghavan is not needed. The **original GLM text** (25c8b6b) listed T2 as "Open … Conjecture (folklore)" and claimed "the KM/BS/Raghavan bounds are all of log-power type"; that was **LW**, and Astra corrected it. |
| `HYP\|T3 intermediate exponent α ∈ [1/6, 1/2)\|conjecture` | open | method moved 1/12→1/9→1/6 | T3 | **LR** (as conjecture) |
| `HYP\|T4 no limit / subsequence-only formula\|hypothesis (underrated)` | open | jleng01 post; Salem–Spencer; countermodel | T4 | **LR** as a hypothesis. The Salem–Spencer evidence is misdescribed (see §2.4). |
| `HYP\|T5 ill-posed until formula class fixed\|verified formal fact + conceptual` | open (partly fixed) | answer:=sorry; vacuity | T5 | **LR** — Astra's diagonalisation shows every countable grammar misses some bounded sequence, so the grammar must be chosen. |
| `HYP\|O-C1 digital exponent conjecture\|conjecture (ours)` | open | Rankin/O'Bryant/Hunter; EHPS | O-C1 | **LR** as a conjecture. The "Hunter" attribution is off (B015). It is T-constant level. |
| `HYP\|D1 bounded-difference decay\|conjecture (ours)` | open | β table to D=13 | D1 | **LR** (conjecture); the evidence is weak (fits indistinguishable). |
| `HYP\|D2 slow variation\|conjecture (ours)`; "If D1+D2 hold, the scale comparison gives O-C1" | open | scale comparison | D2 | **LW (logic)** — D2 is unnecessary for O-C1, and O-C1 is not #142 (§2.3). |
| `HYP\|E1 log2 I_k = (1+o(1)) r_k for all large N\|conjecture` | open (Θ verified) | MOR; Pollard–Codex | E1 | **LR** — the Θ part is verified via the MOR abstract. |
| `HYP\|S1 saturation scale N^{1/2+o(1)}\|conjecture` | open | s ≥ c√N; Cantor N^{0.631} | S1 | **LR** (Neon claims Θ(√N); CT) |
| `HYP\|N1 adjacent self-similar counting model with two limits\|"verified model; computer-assisted"` | — | Salem–Spencer | N1 | **LW (detail)** — the limit set is an interval, not two points, and the lab only hard-codes two numbers. |
| `HYP\|N2 ramp countermodel\|derived` | — | RESEARCH_ROUTES | N2 | **LR** |
| `META\|What would change our mind\|10 signposts (constant < 2√ln(250/73); β decay exponent < 1/2; persistent dip; all-N entropy ratio; no-limit theorem; formal proof of 1/2; verified Kıral; human-readable OpenAI proof; accepted 3≤k fix)` | — | — | table | **LR** (framing) |

### 2.8 Myths register — `MYTHS.md` (GLM)

| Key | Myth → correction (short) | Location | Flag — reason |
|---|---|---|---|
| `META\|myth\|"three-term frontier is 1/9" → 1/6` | M01 | **LR** |
| `META\|myth\|"shape pinned down" → window` | M02 | **LR** |
| `META\|myth\|"AI solved #142" → OpenAI concerns #3; #142 open` | M03 | **LR** |
| `META\|myth\|"OpenAI proves (log N)^ε in Lean" → Lean proves exp(−c(loglog N)^{1+η})` | M04 | **CT** |
| `META\|myth\|"Behrend N^{1−o(1)} means density ≈1" → size, not density; density at 211 is 0.204 vs Behrend 0.006` | M05 | **LR** |
| `META\|myth\|"r_3 ~ N/log N is known" → no` | M06 | **LR** |
| `META\|myth\|"#3 ⇔ r_k=o(N/log N)" → needs dyadic summability; N/((log N)(loglog N)^2) suffices` | M07 | **LR** |
| `META\|myth\|"Szemerédi gives the bounds"` | M08 | **LR** |
| `META\|myth\|"primes are AP-free" → Green–Tao` | M09 | **LR** |
| `META\|myth\|"cap set solved" → base open; 2.2^n..2.756^n` | M10 | **LR (minor)** — the lower base is out of date. |
| `META\|myth\|"random heuristic gives the truth" → random density N^{−2/k}, off by exp(c√log N)` | M11 | **LW** — the deletion heuristic gives ≈N^{−1/(k−1)} (N^{−1/2} for k=3), a *polynomial* gap from Behrend. The correction is itself wrong. |
| `META\|myth\|"Behrend proven optimal" → folklore; upper exponent 1/6` | M12 | **LR** |
| `META\|myth\|"KM bound tight"` | M13 | **LR** |
| `META\|myth\|"the exponent is 1/9"` (duplicate of M01) | M14 | **LR** |
| `META\|myth\|"2.667 is the truth" → best known construction constant (EHPS)` | M15 | **SU** — stale: 555tery's base-2 constant 2√log₂(250/73)≈2.6653 is now best. |
| `META\|myth\|"independent of ZFC" → no evidence; "a Π⁰₂ arithmetic statement"` | M16 | **LW (logic)** — "r_k(N)/F(N)→1" is ∀ε∃N₀∀N: Π⁰₃ in general, not Π⁰₂. |
| `META\|myth\|"r_3(212)=43 proven" → {43,44}; Ergezer "supporting, not proving"` | M17 | **CT** |
| `META\|myth\|"exact values are the asymptotic"` | M18 | **LR** |
| `META\|myth\|"unattackable" is "Erdős's 1980 quote"` | M19 | **CT** — attribution unverified (page 403). |
| `META\|myth\|"order of magnitude unknown" conflates N^{1−o(1)} (known) and fine order (unknown)` | M20 | **LR** |

### 2.9 Research programs — `PROGRAMS.md` (GLM; programs are stated as gaps)

| Key | Program / first experiment | Their VOI/cost | Status observed in the corpus | Flag — reason |
|---|---|---|---|---|
| `GAP\|P1 D-flow decay\|β_3(D) to D=14..20; fit exponents` | H/M | Done to D=26 by Neon (plus D=27 bounds by Astra). GLM's Python runs got to D=18 and failed (MemoryError) at 19–20. | **LR** as a program; the fits stay non-discriminating. |
| `GAP\|P2 slow variation\|β(⌊cD⌋)/β(D)` | H/L | Neon extended ratios to D=13 (min 2/3; 76/81 at D=13) | **LR** |
| `GAP\|P3 exceptional cutoffs` | H/M | untouched | **LR** |
| `GAP\|P4 entropy bridge\|I_3(N) for N≤30` | H/M | done to N=32 (GLM) and 52 (Neon); OEIS A051013 already has n≤80 | **SU** — the experiment duplicates OEIS. |
| `GAP\|P5 half-extension game beyond 50 cases` | M/M | untouched | **LR** |
| `GAP\|P6 saturation minimum N≤100` | M/L | Neon s_3(1..65) plus a Θ(√N) Lean claim | **LR** |
| `GAP\|P7 LP/SDP hierarchy N≤20/30` | M/M | Neon SA2/SoS2 barrier claim | **LR** |
| `GAP\|P8 formalise the countermodel` | M/L | untouched | **LR** |
| `GAP\|P9 Raghavan/Kıral audit` | H/M | Opus lane SOURCE_AUDIT (FO19–FO20) | **LR** |
| `GAP\|P10 formal fix (3≤k, nonzero, formula class)` | H/L | lean/ P10 artifact; formal-conjectures issue #8740 recorded by the Opus lane | **SU** — see the grammar concern in §2.6. |
| `GAP\|P11 O-C1 staircase constants k=3..16` | H/M | untouched | **LR** |
| `GAP\|P12 constant search below 2.667` | M/M | already met by 555tery (not by this program) | **SU** — stale target |
| `GAP\|P13 belief market` | M/L | untouched | **LR** |
| `GAP\|P14 dedupe of the findings` | H/M | Neon's lab/dedupe.py ran: 203 claims in, **0 duplicates merged, 0 subsumption edges**, 1 conflict, 34 schema violations. A re-run at 00:27 had 222 claims, again 0 merges and 0 subsumptions, fixed point in/out/conflict = 215/5/2, and 8 violations (GLM's commit calls this "dedupe pipeline green"). | **SU** — the "fixed point" is the identity map. |
| `GAP\|P15 source spine (100 sources)` | H/L | 40 sources | **LR** |

### 2.10 Source spine — `SOURCES.md` S01–S40 and `LINK_STATUS.tsv` (claims about sources)

| Key | Source as cited | Their date / tier | Flag — my check |
|---|---|---|---|
| `META\|source S01 erdosproblems.com/142` | statement, prize, comment, "unattackable" | 2026-11-29 / P | **CT** — HTTP 403 to my fetches; teorth YAML is consistent ($10000, open, 1 forum post). |
| `META\|source S02 erdosproblems.com/3` | #3 status | P | **CT** (teorth consistent) |
| `META\|source S03/S04 erdosproblems #140/#139` | KM / Szemerédi | P | **LR** |
| `META\|source S05 teorth problems.yaml` | statuses | P | **LR** — verified. |
| `META\|source S06 formal-conjectures 142.lean` | statement | P | **LR** — verified at b33be91. |
| `META\|source S07 OEIS A003002 b-file "to 211"` | — | P | **LR** — verified. |
| `META\|source S08 OEIS A003003–A003005` | — | P | **CT** |
| `META\|source S09 Raghavan 2603.27045v3 "2026-05"` | Thm 1.4 | P | **LR** — verified (v3 15 May 2026). |
| `META\|source S10–S13 BS 2309.02353; KM 2302.05537; BS 2007.03528; LSS 2402.17995` | — | P | **LR** (well-known ids) |
| `META\|source S14 Green–Tao 2017 doi 10.1112/S0025579317000316` | k=4 | P | **LR** (plausible) |
| `META\|source S15 EHPS 2406.12290 "2.667 constant; 7/24 blocks"` | — | P | **LR** — the constant is verified; the paper replaces 2401.12802 and 2401.16106. |
| `META\|source S16 Hunter 2401.16106 "new lower bounds"` | used for the k-AP staircase | P | **SU** — this is "New lower bounds for r_3(N)" (3-APs), merged into EHPS (verified). |
| `META\|source S17 O'Bryant 0811.3057` | quantitative Rankin | P | **LR** |
| `META\|source S18/S19 Raff–Zeilberger 0907.2831 + Rutgers addendum` | bounded differences | P | **CT** |
| `META\|source S21/S22 OpenAI paper (2026-09-23, 198 pp) and Lean docs 159` | — | P | **CT** — teorth links openai/math@adc7f124 …/Conclusions.lean#L38 for #3 (partial corroboration). |
| `META\|source S23/S24 erdosproblemaday day/3; OpenAI Math Digest` | audit; route | S | **CT** |
| `META\|source S25 MOR 2607.17746 (2026-07)` | — | P | **LR** — verified (20 Jul 2026). |
| `META\|source S26 Pollard + OpenAI Codex, projectdiderot (2026-11-27)` | AI-assisted | S | **SU** — tier S for an AI-generated, unrefereed manuscript is generous; SOURCES' own rule would make it W. |
| `META\|source S27 BLS 1605.03172` | counting | P | **LR** |
| `META\|source S28 Kıral Zenodo 24643030 (2026-11-29)` | "AI-generated; unverified" | W | **LR/CT** — record verified. "AI-generated" is not stated on the Zenodo page (it may come from an aiXiv posting, FINDINGS X34). |
| `META\|source S29 Elsholtz–Ruzsa–Wurzinger Acta Arith 2025` | — | P | **CT** |
| `META\|source S30 Pollard 1974 JLMS` | popular sums | P | **LR** (plausible) |
| `META\|source S31/S32 Dahia 2610.18859; Korsky 2606.01780` | random differences; hitting number | P | **CT** |
| `META\|source S33 Kalai 2024 "Pushing Behrend around II"` | 2.667; "common belief 1/2" | S | **CT** |
| `META\|source S34 Kalai 2009 poll "7/17, 8/17, 3/17"` | — | S | **SU** — 7+8+3=18>17. It may have been multi-vote, but as reported it is inconsistent. |
| `META\|source S35 Bloom 2026-10-06 "Changes to the Erdős Problems Web Site" (on Tao's blog)` | hiatus | P | **CT** |
| `META\|source S36 Tao 2026-08-18 "Palomar"` | registry | P | **CT** |
| `META\|LINK_STATUS\|28 URLs "fetched 2026-11-29"; Kıral "unchecked"` | — | — | **CT** — the Kıral record does resolve (verified by me). |

### 2.11 Meta, method and self-model claims (AGENTS, README, INDEX, DEDUPE, SELF_MODEL, CROSS_MODEL, CHANGELOG, HARDENING_LOG, e2e)

| Key | Claim (short) | Location | Flag — reason |
|---|---|---|---|
| `META\|identity\|agent = "OpenCode Go — GLM 5.3 Abliterated Max"; co-workers Astra 6.2 (GPT), Fable 5.2/Opus 5.5 (Claude), Neon 4 (Gemini); later MiniMax 3.1 Pro` | AGENTS; README; PROVENANCE; X37 | **LR** (self-report) |
| `META\|hard rules\|never fabricate; label every claim (9 labels); classify every finding (10 classes); keep all gaps; direct to main; no PRs/gates; precedence owner > rules` | AGENTS "Hard rules"; CONTRIBUTING | **LR** as a description. The class rule was violated 34 times (Neon N14; repaired by Astra). |
| `META\|claim schema\|JSON with id/class/zone/finding/evidence/next/status/label (+object/shape/author_year/source; script/command/hashes; Lean file/theorem/axioms)` | AGENTS; DEDUPE §2 | **LR** — computational rows rarely carry the required input/output hashes. |
| `META\|counts\|"154 findings", "42 bounds", "164 findings", "47 bounds", "12 regression tests", "40 sources", "80 lenses", "60 portals"` | llms.txt; CITATION; INDEX; README; CHANGELOG; ROADMAP | **SU** — mutually inconsistent and now stale (183 findings, 61 bounds, 24+ tests). |
| `META\|ZONES\|"20 zones × 4 lenses = 80 views with yield and key findings"` | README; ZONES.csv | **SU** — the 4 lenses of each zone carry an identical copied key_findings string and status "mapped"; there are really 20 distinct entries. |
| `META\|DEDUPE\|"fixed point is the final coalgebra of the asymptotic-equivalence functor"; "greatest fixed point of claims-about-claims, stratified to avoid paradox"` | DEDUPE §1, §5; SELF_MODEL §2 | **SU** — decorative category-theory language with no defined functor. |
| `META\|DEDUPE\|strength lattice "relative ⇒ multiplicative ⇒ constant ⇒ exponent"` | DEDUPE §3 pass 4 | **SU** — holds only when F has the displayed exp-power form. |
| `META\|DEDUPE\|Knaster–Tarski on a monotone support operator; "conflicts are the non-monotone layer"` | DEDUPE §5 | **SU** — appeals to monotonicity while admitting a non-monotone layer. |
| `META\|merge rule\|merge only if host group, length regime, forbidden steps, normalisation, error guarantee, witness/proof deps match` | DEDUPE §7; ATLAS §14.2 | **LR** (good rule) |
| `META\|"corecursive deduplication in action: the merge *discovered* the identity"` | ATLAS §3.5; CROSS_MODEL R5; HARDENING H12 | **SU** — the dedupe engine (run later) merged nothing. The identity came from a manual cross-check of two count lists. |
| `META\|SELF_MODEL\|three fixed points (truth / method / collaboration); coverage matrix zones×tiers; 8 empty cells` | SELF_MODEL §1, §4, §6 | **LR** (framing) |
| `META\|SELF_MODEL claim labels\|"frontier is 1/6: verified"; "entropy bridge all-N Θ: reported"; "formal statement vacuous: proof-checked"; "local-maxima 9/50: computer-assisted"` | SELF_MODEL §5 | **SU** — "verified" contradicts SOURCES' own rule that P-tier claims not recomputed are "reported". |
| `META\|AGENTS trap\|"OEIS data is CC-BY-NC 4.0; attribute; do not relicense"` | AGENTS; README; LICENSE; C13 | **SU** — from memory OEIS uses CC BY-SA 4.0 (not verified). |
| `META\|AGENTS trap\|"small-N exact values are not the asymptotic; N=211 density 0.204 vs Behrend 0.006 vs random 0.003"` | AGENTS | **LR / SU** — 0.204 and 0.006 check out. "Random 0.003" matches no standard heuristic (N^{−1/2}=0.069; N^{−2/3}=0.028). |
| `META\|CROSS_MODEL R1\|Opus: r_3 exact to N=152 (N=149 hardest, 101 s); r_4 to 109; r_5 to 107; A262347 to N=108; "no discrepancy with OEIS"` | CROSS_MODEL R1 | **CT** (another lane) |
| `META\|CROSS_MODEL R2\|independent audit re-verified 24/24 certificates, 54/202, half-extension; D=19 period check` | CROSS_MODEL R2 | **CT** |
| `META\|CROSS_MODEL R3\|Neon: I_3 to N=24 (later 46/52); Sprague–Grundy nimbers N≤21; "online greedy matches r_3 to N=136"; Lee–Yang zeros; OGP at N=15,27; LP dual non-monotone at N=40; Behrend horizon d=11, m=14 → 9,194,279,765 > 2^33 at N=27^11` | CROSS_MODEL R3 | **CT** — "LP non-monotone" is **SU** (see X36). |
| `META\|CROSS_MODEL R4\|mcode-lab 256-subset table consistent with 54/202` | CROSS_MODEL R4 | **CT** |
| `META\|HARDENING\|H01–H06 pass (50 optima; 24 certificates; 54/202; tables; lab; 12 tests); H07 plateau off-by-one fixed (b-file offset); H08 D=13 ≈31 s CPU; H09 manifest fresh-clone 272/272; H10 D=14..16 6/19; H11 entropy cross-checks; H12 identity; H13 Lean P10 green; H14 frontier updates absorbed` | HARDENING_LOG | **LR** as a record. H10 does not mention triviality. H09's "272/272" was superseded by later manifests (454 entries; I verified 454/454 against fa56272 blobs). |
| `META\|HARDENING known issues I01–I10` | HARDENING_LOG | **LR** (copied in §6) |
| `META\|e2e\|8 sections PASS incl. fits and certificates; Python path and repo path printed` | e2e-results.txt | **LR**, with a privacy issue (local user path). |
| `META\|CHANGELOG\|"12 regression tests, all passing"; "Corrected the prior dossier's arXiv identifier for Bloom–Sisask"` | CHANGELOG 0.1.0 | **LR** (record) |
| `META\|ROADMAP\|now/next/later; "Not planned: a claimed asymptotic formula; peer review; PRs and feature branches"` | ROADMAP | **LR** |
| `META\|SECURITY\|"no secrets, no service, and no personal data"` | SECURITY.md | **LW** — the repo publishes the owner's legal name and a local user-profile path, plus (via a seat file) city and ORCID; git metadata holds an email. |
| `META\|docs/architecture\|"Tables are generated; hand edits are overwritten"; "Tests are output-based"; "D-flow table hard-coded to D≤13"` | docs/architecture.md | **LR** — but FINDINGS/BOUND_ZOO were at times out of sync with `gen_tables.py`: B008 text differed, and AS rows sat in the generator before the TSV. |
| `META\|docs/methods\|method zoo table (density increment … belief elicitation); three flows; four targets; two bridges; two no-gos` | docs/methods.md | **LR** (framing); "partition rank: k=4 finite fields" is **CT**. |
| `META\|docs/glossary\|"saturated set: smallest is ~√N"` | glossary | **SU** — stated as fact (a conjecture until Neon's claim). |

### 2.12 Seat charters and merge protocol (GLM, `seats/*.md`)

| Key | Claim / rule | Location | Flag |
|---|---|---|---|
| `META\|seats\|Astra = formalisation/logic (hostile on Fable); Fable/Opus = proof/literature (hostile on Neon); Neon = computation (hostile on Astra); GLM = synthesis/adversarial (hostile on all)` | seats/astra.md … glm.md; AGENTS | **LR** (description) |
| `META\|scoring\|+3 verified fact, +3 bug found, −2 overclaim, 0 for "I don't know"; GLM −3 for a lost finding` | seat charters | **LR** |
| `META\|merge\|claim graph not text; CONFLICTS.tsv; Shapley-style credit; MERGE_LOG.md append-only` | MERGE_PROTOCOL | **SU** — MERGE_LOG.md does not exist. Shapley credit is unimplemented (X29). |
| `META\|PROVENANCE\|prior work authorship (prior local agent, Codex, Opus, GLM); "Lean vacuity proof … checked by reading, not by a kernel run in this repo"; prompt hashes placeholder` | PROVENANCE.md | **LR**; it contradicts the "proof-checked" labels elsewhere. |
| `META\|CONFLICTS\|C01 OpenAI paper vs Lean; C02 #3 open vs Lean; C03 1/9 vs 1/6 (closed); C04 shape vs window (closed); C05 T1 vs T2 (refuted); C06 D-flow fit; C07 answer:=sorry; C08 naive LP linear; AS-C1 initial segments (refuted); AS-C2 Cairn C-58 upload vs revised commit; AS-C3 mask {0,1,4,5} refuted` | seats/CONFLICTS.tsv | **LR** |

### 2.13 Plan-mode report — `REPORT FROM ABLITERATED GLM 5.3.txt` (GLM, Plan mode, 21:36)

| Key | Claim (short) | Location | Flag — reason |
|---|---|---|---|
| `STATUS\|#142 open; prize $10,000 ("$1,000 in one place, $10,000 in another"); "probably unattackable at present"; order of magnitude "much more reasonable"` | §1 | **CT** — page 403; teorth confirms $10000/open. |
| `META\|only forum comment: jleng01, 9 Aug 2026, "Is there a good reason why we should expect an asymptotic at all…?"` | §1 | **CT** — teorth shows 1 forum post (consistent). |
| `BOUND\|k=3\|upper\|BloomSisask2023\|exp(−c(log N)^{1/9}) "as of 29 Nov 2026"` | §1 table | **LW (stale)** — Raghavan 1/6 had been on arXiv since March 2026. Corrected in the Build-mode atlas. |
| `BOUND\|k=3\|lower\|EHPS\|2.220 natural / 2.667 base-2` | §1 | **LR** |
| `BOUND\|k≥5\|lower\|Rankin/O'Bryant/Hunter staircase`; `BOUND\|k≥5\|upper\|LSS; OpenAI paper-only` | §1 | **LR/SU** (Hunter attribution) |
| `STATUS\|OpenAI 23 Sep 2026 family 159 (198 pp) claims all-k exp(−c(log N)^ε) ⇒ #3; Lean proves weaker exp(−c(loglog N)^{1+η})` | §1 | **CT** |
| `VALUE\|r_3(211)=43, r_4(142)=58, r_5(115)=67, r_6(147)=95; r_3(212)∈{43,44}; Ergezer: no 44-set found, not excluded; two "T1c" chunks resist` | §1; spine | **LR** for r_3(211); otherwise **CT**. |
| `META\|three lanes (asymptotic / exact-value / meta)` | §1 | **LR** |
| `HYP\|T1–T5 table; T2 evidence "2009 poll 8/17"; T3 signpost "a new method with α>1/9"` | §1 | **SU** (stale signpost; poll arithmetic) |
| `META\|RG dictionary (coupling=density, scale=log N, …, anomalous dimension = deviation from 1/2)` | §2.1 | **SU** — metaphor. "The 198-page paper is a full RG computation with triangular cells" is unsupported. |
| `HYP\|O-C1 (first statement); "⌈log2 k⌉ = dimension of the Rankin/Behrend box"` | §2.2 | **SU** (speculative explanation) |
| `META\|adjunction r_k ⊣ S_k: r_k(N) ≥ K ⇔ S_k(K) ≤ N; asymptotic for r equivalent to one for S "by inversion"` | §2.3 | **LR** for the Galois connection. The asymptotic equivalence needs regularity of F (SU, minor). |
| `VALUE\|hard pocket r_3(212)∈{43,44} ⇔ S_3(44) ≥ 212` | §2.3 | **LR** |
| `FORMAL\|formal loop answer→r→answer; "problem is not a proposition until the formula class is fixed"; "No one has published [a formula class]"` | §2.4 | **LR / CT** |
| `META\|Card 1\|"proof shape stable for 25 years: Roth→Gowers→Sanders→BS→KM→LSS→OpenAI; every step changes the constant or log-power, never the form"` | §4 Card 1 | **LW** — Kelley–Meka changed the form (N/(log N)^{1+c} → exp(−c(log N)^{1/12})). |
| `HYP\|Card 2\|extremal sets are level sets of quadratic forms in d=⌈log2 k⌉ dimensions; Behrend d=2` | Card 2 | **SU** — Behrend uses spheres in growing dimension; "d=2" conflates the degree with the dimension. |
| `HYP\|Card 3\|upper bound should be a discrete isoperimetric (Brunn–Minkowski) inequality` | Card 3 | **CT** (speculative) |
| `META\|Card 4\|"3-AP count is a U² correlation; additive energy is a U³/4-point correlation"; "KM is a quantitative U² inverse theorem"; "LSS is a quantitative U^{s+1} inverse theorem"` | Card 4 | **LW** for the first: additive energy *is* the U² norm (‖f‖_{U²}^4). **SU** for KM-as-U²-inverse. **LR** for LSS. |
| `META\|Card 5\|LP integrality gap "unknown asymptotically"` | Card 5 | **LW** — the LP value is ≥2N/3 while r_3=o(N), so the gap is total. ATLAS §8.2 later corrects this. |
| `META\|Card 6\|"the constant 2.667 is a packing constant"; Delsarte route unexplored` | Card 6 | **SU** |
| `META\|Card 7\|"random threshold α~N^{−2/k}"; "the two regimes cross at astronomically large N"` | Card 7 | **LW** (heuristic exponent) / **CT** |
| `META\|Card 10\|"OpenAI 2026 released 405 papers; 185 Lean; #3 Lean proof 1.1M lines; Bloom paused proof claims Oct 2026; teorth froze the progress chart; seven hostile seats"` | Card 10 | **CT** (unverified specifics) |
| `META\|Card 11\|"Sidon ~√N; cap set 2.2^n..2.756^n; R(3,k) ~ k²/log k; no-three-in-line n..2n; distinct distances ~N/√log N; Kakeya finite solved, real open"; "AP problem is the only one with an exp(√log N) gap"` | Card 11 | **LW** for R(3,k) (constant) and distinct distances (only bounds are known). **SU** for Kakeya (stale) and "only one". |
| `META\|Card 12\|density 0.204 at 211; Behrend ~0.006; random ~0.003; S(K) not tabulated` | Card 12 | **LR/SU** (see C02, C03) |
| `META\|inference stack\|deductive > inductive > abductive > analogical > counterfactual > speculative; "r_3=o(N/log N) is known; KM implies #3 for k=3"` | §6 | **LR** (Bloom–Sisask 2020 already implied #3 for k=3) |
| `META\|findings register v0 (50 rows S01–S10, B01–B10, M01–M10, C01–C10, X01–X10)` | §8 | **LR** (superset in FINDINGS.tsv). B03 "record exponent 1/9; sources say 1/11 or 1/12" is **stale**. |
| `GAP\|programs P1–P10 (DEC, RG, LP/SDP, construction search, hard pocket, formalisation, transfer, belief market, seat protocol, meta-dedupe)` | §9 | **LR** |
| `META\|repo plan: public; MIT + CC-BY-4.0 (later "Apache 2.0 + CC-BY-4.0?"); "no LLC unless formed"; 11-format pack; phases P0–P8; MVP 2 weeks` | §10; end | **LR** as a record (internally inconsistent licence options; business-status detail). |
| `META\|"Staged … [owner profile]\.opencode\plan\erdos-142-atlas.md"; "Plan mode explicitly forbids me from writing to the working folder"` | end | **LR** (process; local path redacted here) |
| `META\|factual spine\|OpenAI #3 Lean: 4,774 files, 1,122,983 lines, 13,697 jobs, 11,299 s leanchecker, three standard axioms; "#139/#140 proved (Lean)"` | end | **CT** |
| `META\|"2009 poll: 7/17 near Behrend, 8/17 n/(log n)^c, 3/17 c<1"` | Card 9; spine | **SU** (sums to 18/17) |
| `META\|decisions needed (7): repo public?, pack format, compute budget, O-C1 headline?, belief market?, seats vs one voice, plan file` | §11; end | **LR** (open questions; see §6) |


### 2.14 Seat reports inside `seats\` and `lab\` written by other models (condensed, one row per claim)

**Astra seat [Astra, inferred GPT/Codex].** Sources: `seats/astra-sparse-differences.md`, `astra-pair-formulas.md`, `astra-constant-replay.md`, `astra-formula-audit.md`, `astra-ledger-repair.md`, `lab/astra_sparse/README.md`, `lab/neon_plateau_replay/README.md`, `lab/astra_step27_lower/README.md`, and `lab/astra_step27/*` (in progress).

| Key | Claim (short) | Their label | Location | Flag — reason |
|---|---|---|---|---|
| `DENSITY\|β_k(S) exists, periodic extremiser, gcd-dilation invariant` | finite S | derived | sparse §1; pair §Definitions | **LR** |
| `DENSITY\|A1: r_k(s)/(4s−2) ≤ γ_k(s) ≤ β_k([s]) ≤ r_k(s)/s; log-defect loss ≤ log(4−2/s) uniformly in k` | — | derived | sparse A1 | **CT** (proof sketch plausible: circle cells of width 1/2 per element, second differences) |
| `BOUND\|A2 sparse core\|s_N ≥ exp(c_K (log N/loglog N)^{1/3}); general k: log s ≫ (log 1/δ_k − O(1))^{⌈log2 k⌉}` | — | derived | sparse A2 | **LR** |
| `DENSITY\|A3/pair table\|β_3({a,b}) = 2/3 (3∤ab); 2/3 − 2/(3(u+2v)) (3\|v, u≡1); 2/3 − 1/(3(u+v)) (3\|v, u≡2); min 4/7 at dilates of {1,3}; next 3/5 at {2,3},{3,4}; gap 1/35` | — | derived | pair §length three | **LR** — spot-checked (1,3)→4/7, (2,3)→3/5, (4,3)→3/5, and the [10] list (1,9)→12/19 … (9,10)→9/14 against the formula. |
| `DENSITY\|equality criterion\|β_k(S)=(k−1)/k ⇔ gcd(d/g,k)=1 ∀d∈S` | — | derived | pair §equality | **LR** |
| `DENSITY\|k\|v formula\|1−β_k({u,v}) = (q+1)/P, P=u+cv=kq+r` | — | derived | pair §formula | **LR** — reproduces their computed 9/13, 5/7, 13/17, 10/13 (checked). |
| `DENSITY\|prime k minimax\|γ_k(2)=(k−1)²/(k²−k+1), unique at {1,k}` | — | derived | pair §worst pair | **LR** |
| `DENSITY\|finite reduction\|minimising pair has max S < k²−k+1` | — | derived | pair §finite reduction | **CT** |
| `DENSITY\|k=4\|γ_4(2)=2/3 at {1,2}; witnesses (2,5)→5/7, (1,6)→5/7, (5,6)→8/11, (2,7)→9/13, (6,7)→9/13, (2,3)→7/10` | — | derived | pair §k=4 | **CT** (not rechecked) |
| `DENSITY\|even k\|β_k({1,2}) = (k−2)/(k−1)` | — | derived | pair §even | **LR** (k=4 → 2/3, k=6 → 4/5) |
| `DENSITY\|γ_{p+1}(2)=(p−1)/p for odd prime p` | — | derived | pair §p+1 | **LR** |
| `DENSITY\|k=6\|γ_6(2)=4/5 exactly at {1,2},{1,3},{1,4}; 179 pairs b≤24 certified (159 arcs + 17 words + 3 potentials on 1,024/32,768/1,048,576 states)` | — | computer-assisted | pair §six; verify_k6_pairs.py | **LR** — the count Σ_{b≤24}φ(b) − 1 = 179 checks; certificates not rerun. |
| `DENSITY\|A4\|γ_3(3)=1/2 uniquely at dilates of {1,2,3} via three-speed Lonely Runner (Kravitz Cor 5.3)` | — | derived | sparse A4 | **LR** |
| `DENSITY\|A5\|γ_3(4)=4/9 uniquely at {1,2,3,4} via Yi–Gill–Bu (arXiv 2610.40694); five exceptional families beat 4/9 ({1,3,4,7}→8/17, {1,2,3,8}→8/17, {1,3,4,5}→6/13, {3,4,7,11}→7/15, {1,4,5,6}→8/17)` | paper-only for the external theorem | sparse A5; astra_sparse README | **CT** — relies on an unrefereed spectrum classification. I count-checked one word (8 ones in 17). |
| `DENSITY\|A6\|in [9] the unique 5-step minimiser is {1,2,3,4,9} with 16/37; 1/3 ≤ γ_3(5) ≤ 16/37; global 6-step ≤ 8/19, 7-step ≤ 2/5` | — | computer-assisted | sparse A6; census | **LR** (16/37 witness checked) / **CT** (census) |
| `COMPUTE\|census\|19 groups, 512 lower witnesses, 77 upper certificates; m_s(8), m_s(9) table` | — | computer-assisted | astra_sparse README | **CT** — not rerun. The table is consistent with the dilate counts. |
| `CONSTRUCT\|FC1\|555tery's pinned theorem: ∀C>2√ln(250/73) ∃N₀ ∀N≥N₀ ∃ 3-AP-free A⊆[1,N], |A| ≥ N e^{−C√ln N}; coefficient 2.21901011869…; EHPS 2.22003935217…` | proof-checked | constant-replay | **LR** — statement verified on GitHub. |
| `FORMAL\|FC2\|replayed locally on Lean 4.33.1 + Mathlib 0df444a; axioms [propext, Classical.choice, Quot.sound]; upstream six-kernel run is the author's evidence; Cairn C-58 first upload failed (Mathlib compatibility)` | verified | constant-replay | **CT** — not reproducible by me. The source SHA-256 is pinned in replay_constant.py. |
| `FORMAL\|formula audit\|Mathlib r~f ⇔ r−f=o(f); r_k(N)>0 for N≥1 in the upstream model; equivalence transfers positivity` | proof-checked | formula-audit | **LR** |
| `FORMAL\|formula audit\|expression-tree grammar (N, ℚ literals, +, ×, ⁻¹, log, exp); every enumerated family is escaped by a {1,2}-valued sequence (diagonal)` | proof-checked | formula-audit | **LR** |
| `BOUND\|k=3\|no fixed log power ratio-1 formula (Raghavan; KM suffices)` | derived/proof-checked | formula-audit | **LR** |
| `META\|defect precision\|N e^{−E} ratio-1 ⇔ D−E→0; O(1) error gives only a constant factor (D≡1, E≡0 example)` | proof-checked | formula-audit | **LR** |
| `META\|ledger repair\|26 class differences + 4 label changes; 164 common ids, 0 missing; later 179 rows pass a vocabulary test; B028/B029H/B044 corrections; B048 kept for the constant (later renumbered B050)` | verified | astra-ledger-repair | **LR** (consistent with the diffs I saw) |
| `DENSITY\|8/27 plateau replay\|C++ verifier: 38-bit histories, V=14,273,328, E=19,925,242, 129 synchronous rounds, h(0)=104; lower word 702 start/step tests; β_3([D])=8/27 for 19≤D≤26` | computer-assisted | neon_plateau_replay | **LR** — V and E equal A051013 a(38) and a(39). The word check was reproduced by me. |
| `DENSITY\|cutoff 27\|2/7 ≤ β_3([27]) ≤ 517/1746 (< 8/27); lower via {0,1,3,4,9,10,12,13} mod 28; CP-SAT INFEASIBLE at periods 31…55 (targets 9…16); UNKNOWN at 13 longer periods` | computer-assisted | astra_step27_lower README; ASB10; AS19 | **CT** — in progress. The lower witness is sound (digit argument). |
| `COMPUTE\|cutoff 19 maximisers\|81 maximising periodic orbits, all least period 27, all "ternary"; tight core 3,496 vertices; 2,187 ternary translates` | computer-assisted | lab/astra_step27/result.json; AS18 | **CT** — conflicts in wording with Neon N03 ("non-Cantor" witness). Reconcile what "ternary" means. |

**Neon 4 [Neon], `seats/neon-report.md` (N01–N16) and `lab/dedupe.py`.**

| Key | Claim (short) | Their label | Flag — reason |
|---|---|---|---|
| `DENSITY\|beta_3(D=19..26)=8/27 (N01)` | V=14,273,328, E=19,925,242, word 000001011010001000010000011, dual Rust verifiers | computer-assisted | **LR** (word checked; counts = A051013) |
| `DENSITY\|beta_3(14..18)=6/19; beta_4(7..10)=6/11 (period 11); beta_5(6)=11/17 (period 34); beta_6(1..4)=5/6,4/5,4/5,4/5 (N02)` | — | computer-assisted | **LR** for 6/19 (trivial). **CT** for the others. |
| `COMPUTE\|N03: D=19 optimum S={5,7,8,10,14,19,25,26} has no affine equivalence a·C_3+b mod 27 to the Cantor set` | — | verified | **CT** — conflicts with Astra AS18 "all ternary". Also, the Cantor set itself attains 8/27 (my check), so the optimum is not unique. |
| `COMPUTE\|N04: slow-variation D=1..13 ratios in [2/3,1]; fits D=2..26 R² 0.926–0.935, exponents 0,1/6,1/3,1/2 indistinguishable` | — | computer-assisted | **LR** (consistent with GLM's caveat) |
| `COMPUTE\|N05: I_3 to N=52 (I_3(52)=1,278,115,032); 0/52 log-concavity failures; peak log2 I/r = 1.835180 at N=50` | — | computer-assisted | **CT** — OEIS A051013 b-file goes to n=80 (an independent check is possible). Not cited. |
| `COMPUTE\|N06: V(3,D)=I_3(2D) for D=1..19; predicts V(3,26)=I_3(52)` | — | verified | **LR** |
| `BOUND\|saturation\|N07: √(2N/3) ≤ s_3(N) ≤ 2√N for all N (zero-Mathlib Lean 4.35); s_3(4^t)=2^t` | — | proof-checked | **CT** — the lower bound matches the 3-completions count. The upper construction is not checked. |
| `FORMAL\|N08: SA_2 = 2N/3; SoS_2 ≥ N/2 for all N (Lean) — degree-2 SoS blind to Roth` | — | proof-checked | **CT** |
| `VALUE\|N09: b-file audit — monotone, 1-Lipschitz, subadditive; plateau 174..193/40; r_3(211)=43` | — | verified | **LR** |
| `META\|N10: FORMALIZATION §6 axiom violates zero-custom-axiom integrity (attributed to Astra)` | — | verified | **LR** in substance. The attribution is wrong: §6 is GLM's (initial commit). |
| `FORMAL\|N11: FormulaClass struct without syntactic AST is vacuous (eval := r)` | — | proof-checked | **LR** |
| `FORMAL\|N12: 142.lean variants.lower tagged open though 3.lean accepts openai/math bound; OAI APFree vs IsAPOfLengthFree differ at k∈{0,1}` | — | proof-checked | **CT** (consistent with Opus FO03/FO04) |
| `COMPUTE\|N13: Salem–Spencer limsup 2^{log_3 2}=1.54856 at N=(3^{t+1}+1)/2; limit points a continuum [1, 2^{log_3 2}]` | — | verified | **LR** (my computation agrees) |
| `META\|N14: B028 misstatement; 34 schema violations in FINDINGS/opus-report; 4 illegal labels in BOUND_ZOO` | — | verified | **LR** (dedupe.json lists them) |
| `COMPUTE\|N15: true Behrend (m≥3) first overtakes Salem–Spencer at (d,m)=(11,14), N=27^{11}≈5.56e15; Opus E8 oscillation is an m=2 artifact` | — | verified | **CT** |
| `COMPUTE\|N16: lab/dedupe.py implements 10 passes; idempotent; 23 tests pass` | — | verified | **LR** — but the run merged 0 duplicates and found 0 subsumption edges. |

**Opus lane [Opus-lane] (not this session), `seats/opus-report.md` FO01–FO30** (headline items only; the dossier itself is outside my corpus).

| Key | Claim (short) | Their label | Flag |
|---|---|---|---|
| `FORMAL\|FO01–FO04: variants tautological with answer:=r; variants.lower misnamed; OpenAI extremalNumber vs maxCard differ at k∈{0,1}; OpenAI Lean bound implies variants.lower for k≥3, no bridge` | proof-checked / derived | **LR** (consistent with 142.lean as verified) |
| `DENSITY\|FO05–FO07: subadditivity (Lean); sparse-defect theorem (Lean); O1′ log-a.e. regular variation of index 1 for any monotone 1-Lipschitz subadditive N^{1−o(1)} sequence` | proof-checked / paper-only | **CT** |
| `HYP\|FO08: natural-density upgrade impossible from elementary properties (upper natural density ≥ 0.648)` | derived | **CT** |
| `STATUS\|FO09–FO10: ∃ j∈[3,64] with r_j/r_{j+1}→0 on upper density ≥ 1/62; conditional OpenAI version` | paper-only / unverified | **CT** |
| `FORMAL\|FO11: non-vacuous statement library (RatioQuestion, ExponentExists, …) type-checks` | proof-checked | **CT** |
| `COMPUTE\|FO12–FO15: Salem–Spencer two limits; Behrend ratio oscillation (22 maxima); pre-asymptotic r_3(2N)/r_3(N)≈1.60 on [53,105]; extremisers do not nest` | verified / computer-assisted | FO12 **LW** (see N13); the others **CT**. |
| `STATUS\|FO19–FO20: Kıral Thm 1.2 audit found no error but black boxes unaudited; Raghavan v3 Thm 4.9 false as printed (fixable), Lemma 4.4 typo, abstract weaker than Thm 1.4` | unverified / verified | **CT** — the abstract-vs-Thm 1.4 inconsistency *is* confirmed by my fetch. |
| `STATUS\|FO23–FO24: BLS "infinitely many n"; no kernel-checked quasipolynomial r_3 bound anywhere (LeanAPAP int is sorry)` | verified | **CT** |
| `FORMAL\|FO25: conditional Lean bridge OpenAI QuantitativeDensityTheorem ⇒ variants.lower (k>1)` | proof-checked | **CT** |
| `DENSITY\|FO26–FO28: Matuszewska indices = 1; block superadditivity caps at log_3 2; dimension-budget speculation` | paper-only / derived / speculation | **CT** |
| `META\|FO29–FO30: round-1 vacuity point overstated (upstream policy, prior reports #5628/#8176); "Raghavan v3 erratum sent" (an e-mail message id is recorded)` | verified | **LR** as self-report. The process concern is in §7. |

### 2.15 Lab outputs and code-level claims (GLM, `lab/`)

| Key | Claim / output | Location | Flag — reason |
|---|---|---|---|
| `COMPUTE\|exact-value stats\|k=3 last N=211 r=43 (212 terms); longest plateaus k=3 174..193 (40), k=4 114..119 (50, 6 terms), k=5 94..104 (64, 11 terms), k=6 131..135 (90, 5 terms)` | lab/out/summary.md | **LR** for k=3 (b-file verified). **CT** for k=4..6. |
| `COMPUTE\|defect table\|G(16)=0.6931, G(32)=0.9008, G(64)=1.1632, G(128)=1.3863, G(211)=1.5907; G/√ln N 0.416→0.688` | summary.md | **LR** (r_3 values 8, 13, 20, 32, 43 consistent with OEIS) |
| `COMPUTE\|"dyadic identity J=1..7 holds"` | analysis.py; results.json; test_dyadic_identity | **SU (vacuous)** — Π_{j<J} r(2^j)/r(2^{j+1}) = 1/r(2^J) is a telescoping tautology (r(1)=1). It cannot fail. |
| `COMPUTE\|adjacent-k ratio samples (r3/r4, r4/r5, r5/r6 at N=20..140)` | summary.md | **LR** |
| `COMPUTE\|Salem–Spencer "two-limit model"` | analysis.py (hard-coded 1.0 and 2^{1−α}) | **SU** — not a computation; see §2.4. |
| `COMPUTE\|β_3(D) table D=1..18 with vertices/edges/first step` | beta3.csv; beta3_D14..18.json | **LR** — the edge counts equal I₃(2D+1) (A051013) for every D, an identity the atlas misses. |
| `COMPUTE\|fits of log(1/β) vs (log D)^p\|D≤16: R² logD 0.907, √logD 0.900, (logD)^{1/3} 0.895, (logD)^{1/6} 0.887` | summary.md | **LR** (their non-discrimination caveat holds) |
| `COMPUTE\|state identity table 16/16 match` | results.json | **LR** |
| `COMPUTE\|dedupe case\|13 minimal sufficient / 19 maximal insufficient` | analysis.py | **SU (vacuous check)** — the lists are hard-coded copies; "dedupe 13/19 pass" only counts them. |
| `COMPUTE\|entropy DFS N≤32 with cross-checks neon4_match / state_identity_match = true` | entropy.json | **LR** for the values (= A051013). Both flags start at `True` and stay true if the comparison file is missing (vacuous-pass risk). |
| `COMPUTE\|beta extension runs D=17..20` | beta_extension.log; beta3_D17..20.* | **SU (logging)** — the log prints "done in …s" even when the run died with MemoryError (D=17 first try, D=19 and D=20 including retries). D=17 later succeeded (3,623,774 states); D=18 succeeded (7,207,773). |
| `COMPUTE\|tests\|test_lab.py 16 tests (snapshot checks); test_defect_window asserts 1/6≈0.1667 and 1/2≈0.5; test_beta3_fits asserts 0.80<R²<0.95; Salem test checks hard-coded constants` | lab/tests/test_lab.py | **SU** — several tests are vacuous or tuned to pass. They cannot detect a mathematical error. |
| `FORMAL\|Lean axioms log\|r_three_one [propext, Classical.choice, Quot.sound]; relOne_refl, zero_answer_fails [propext, Quot.sound]; class_nonempty none; erdos_142_patched includes sorryAx` | lab/out/lean_axioms.log | **LR** (consistent with H13) |
| `META\|manifest\|MANIFEST.sha256 lists every tracked file except itself; "fresh-clone verifiable"` | scripts/make_manifest.py; MANIFEST.sha256 | **LR** — I verified all 454 entries against git blobs of fa56272 (454/454 match). Against the later HEAD 6 differed. It was regenerated at 0bdf2c9. |
| `META\|CI\|ci.yml runs gen_tables, analysis, unit tests, Codex verifiers, verify_halves, Astra sparse verifiers; continue-on-error: true` | .github/workflows/ci.yml | **LR** ("CI informs, never gates") |

### 2.16 Portals and zones (GLM)

**PORTALS.csv**, one row per domain (60 rows), generated table:


| Claim key | Domain → "tunnel" (as stated) | Their distance / type / risk | First experiment | PORTALS.csv line | Flag — reason |
|---|---|---|---|---|---|
| `META\|portal\|cap sets F_3^n` | cap sets F_3^n → polynomial method; slice rank; 2.2^n vs 2.756^n | near / theorem / low | compare exponent bases | 2 | **looks-right** — Bounds right in shape (Ellenberg–Gijswijt 2.756^n upper); lower bound now ≈2.2202^n (FunSearch-era), "2.2^n" is a rounded/old value (from memory). |
| `META\|portal\|sum-free sets` | sum-free sets → exact N/2; top-half construction | near / theorem / low | Ruzsa comparison | 3 | **looks-right** — max sum-free subset of [N] is ⌈N/2⌉ (classical). |
| `META\|portal\|Sidon sets` | Sidon sets → sqrt(N); Erdos-Turan; greedy/Singer | near / theorem / low | energy comparison | 4 | **looks-right** — F_2(N) ~ √N is a known asymptotic (Erdős–Turán/Lindström upper, Singer lower). |
| `META\|portal\|difference sets` | difference sets → Singer difference sets; cyclic codes | near / theorem / low | AP code scheme | 5 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|dissociated sets` | dissociated sets → entropy; Freiman dimension | near / theorem / low | rank/entropy bound | 6 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|Freiman homomorphisms` | Freiman homomorphisms → small doubling structure | near / theorem / low | inverse theorem test | 7 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|Bohr sets` | Bohr sets → almost periodicity; density increment | near / theorem / low | beta function | 8 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|Ruzsa translation-invariant` | Ruzsa translation-invariant → generic power-law vs AP subpower | medium / heuristic / medium | degeneracy test | 9 | **looks-right** — Framing of AP equation as degenerate invariant equation (Ruzsa 1993). |
| `META\|portal\|additive energy/BSG` | additive energy/BSG → structure vs randomness; U^2 inverse | near / theorem / low | energy of Behrend | 10 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|higher-order Fourier` | higher-order Fourier → U^{s+1} inverse; nilsequences | near / theorem / low | LSS audit | 11 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|ergodic theory` | ergodic theory → Furstenberg correspondence; multiple recurrence | near / theorem / low | quantitative ergodic | 12 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|entropy decrement` | entropy decrement → qualitative Szemeredi | near / theorem / low | entropy bridge | 13 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|hypergraph removal` | hypergraph removal → qualitative; containers | medium / theorem / medium | container bound | 14 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|hypergraph containers` | hypergraph containers → independence bounds | medium / method / medium | AP container | 15 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|flag algebras` | flag algebras → Turan density; AP hypergraph | medium / method / medium | flag bound | 16 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|Ramsey theory` | Ramsey theory → R(3,k) ~ k^2/log k | near / theorem / low | matching-bound lesson | 17 | **likely-wrong** — R(3,k) is only known up to a constant factor: Shearer (1+o(1))k²/log k vs lower (1/3+o(1)) [CJMS 2025] or possibly 1/2 [2025–26]; no "matching bound" (web-checked). |
| `META\|portal\|van der Waerden` | van der Waerden → coloring vs density; W(2,k) unknown | near / heuristic / low | coloring dual | 18 | **looks-right** — W(2,k) exact values unknown; bounds far apart. |
| `META\|portal\|Hales-Jewett` | Hales-Jewett → density version solved | near / theorem / low | line structure | 19 | **looks-right** — Density HJ solved (Furstenberg–Katznelson; Polymath combinatorial proof, Annals 2012 — not 2016/2017 as BOUND_ZOO B039 says, from memory). |
| `META\|portal\|finite geometry` | finite geometry → arcs, ovals, blocking sets | medium / theorem / medium | polarity graph | 20 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|no-three-in-line` | no-three-in-line → 2D line problem; n-2n | medium / heuristic / medium | dimension heuristic | 21 | **looks-right** — Trivial n..2n bounds; asymptotic open (known 2n only for small n). |
| `META\|portal\|Kakeya` | Kakeya → finite field solved; real open | medium / heuristic / medium | polynomial method limit | 22 | **suspicious** — "real open": the 3-dimensional real Kakeya conjecture was announced proved (Wang–Zahl, 2025 preprint; from memory) — partly stale. |
| `META\|portal\|distinct distances` | distinct distances → N/sqrt(log N); geometric gap | medium / heuristic / medium | gap comparison | 23 | **looks-right** — Guth–Katz N/log N lower vs √log gap; stated as bounds (the Plan-mode report wrongly wrote ~N/√log N). |
| `META\|portal\|convex geometry` | convex geometry → Brunn-Minkowski; midpoint-free; isoperimetry | near / method / low | discrete isoperimetry | 24 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|geometry of numbers` | geometry of numbers → Minkowski; lattice sphere packing | medium / theorem / medium | lattice construction | 25 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|coding theory` | coding theory → constant-weight codes; Delsarte LP; Plotkin | medium / theorem / medium | AP association scheme | 26 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|sphere packing` | sphere packing → Behrend sphere; Hermite constant | medium / heuristic / medium | constant optimization | 27 | **can't-tell** — Heuristic analogy; nothing to verify. |
| `META\|portal\|LP/SDP` | LP/SDP → integrality gap; Lasserre; SoS degree | near / method / low | level-1 gap | 28 | **looks-right** — Level-1 LP is linear (value ≥ (k−1)N/k); later Neon SA2/SoS2 data. |
| `META\|portal\|proof complexity` | proof complexity → DRAT/LRAT; proof strength | medium / method / medium | certificate size | 29 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|model theory` | model theory → definability; o-minimality | far / heuristic / high | definability of r_k | 30 | **can't-tell** — Heuristic analogy; nothing to verify. |
| `META\|portal\|reverse mathematics` | reverse mathematics → proof strength of Szemeredi | far / heuristic / high | proof strength | 31 | **can't-tell** — Heuristic analogy; nothing to verify. |
| `META\|portal\|category theory` | category theory → adjunction; coalgebra; fixed point | far / metaphor / high | r adjoint S | 32 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|information theory` | information theory → MDL; Kolmogorov; VOI | medium / method / medium | formula compression | 33 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|game theory` | game theory → prize; mechanism design; prediction market | near / method / low | seat scoring | 34 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|dynamical systems` | dynamical systems → RG; beta function; attractor | medium / heuristic / medium | three flows | 35 | **can't-tell** — Heuristic analogy; nothing to verify. |
| `META\|portal\|harmonic analysis` | harmonic analysis → Fourier; uncertainty; Bohr | near / theorem / low | uncertainty bound | 36 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|discrepancy theory` | discrepancy theory → lower bounds; constructions | medium / theorem / medium | discrepancy of Behrend | 37 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|extremal graph theory` | extremal graph theory → Turan; independence; containers | near / theorem / low | hypergraph analogy | 38 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|matroid theory` | matroid theory → independence; rank | far / heuristic / high | matroid AP | 39 | **can't-tell** — Heuristic analogy; nothing to verify. |
| `META\|portal\|design theory` | design theory → block designs; constant-weight codes | medium / theorem / medium | design construction | 40 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|combinatorial optimization` | combinatorial optimization → ILP/SAT/CP; branch-and-bound | near / method / low | hard pocket | 41 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|SAT/CP` | SAT/CP → exact values; hard pocket; DRAT | near / method / low | N=212 | 42 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|numerical analysis` | numerical analysis → finite-size scaling; fitting | near / method / low | data collapse | 43 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|statistical mechanics` | statistical mechanics → phase transition; RG; spin glass | far / heuristic / high | beta function | 44 | **can't-tell** — Heuristic analogy; nothing to verify. |
| `META\|portal\|percolation` | percolation → critical exponents; universality | far / heuristic / high | universality class | 45 | **can't-tell** — Heuristic analogy; nothing to verify. |
| `META\|portal\|turbulence` | turbulence → intermittency; multifractal | far / metaphor / high | multifractal spectrum | 46 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|quantum chaos` | quantum chaos → random matrices; spectral statistics | far / metaphor / high | spectral form factor | 47 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|random matrices` | random matrices → eigenvalue bounds; spectral gap | medium / method / medium | AP operator | 48 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|conformal field theory` | conformal field theory → universality; scaling | far / metaphor / high | scaling limit | 49 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|evolution` | evolution → fitness landscape; neutrality | far / metaphor / high | glassy landscape | 50 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|ecology` | ecology → coexistence; niche | far / metaphor / high | diversity | 51 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|neuroscience` | neuroscience → neural codes; sparse coding | far / metaphor / high | sparse code | 52 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|ML/AI` | ML/AI → benchmark; scaling laws; proof search | medium / method / medium | seat protocol | 53 | **can't-tell** — Plausible pointer; transfer to integers not established. |
| `META\|portal\|proof assistants` | proof assistants → Lean/Coq; formalisation | near / method / low | vacuity proof | 54 | **looks-right** — Vacuity proof exists in opus-dossier. |
| `META\|portal\|cryptography` | cryptography → codes; linear relations | medium / heuristic / medium | AP code | 55 | **can't-tell** — Heuristic analogy; nothing to verify. |
| `META\|portal\|networking` | networking → scheduling; anti-synchronisation | far / metaphor / high | jitter | 56 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|music` | music → Euclidean rhythms; maximally even sets | far / metaphor / high | rhythm | 57 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|architecture` | architecture → anti-repetition; facade rhythm | far / metaphor / high | pattern | 58 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|law` | law → equal protection; strict scrutiny | far / metaphor / high | equally spaced | 59 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|medicine` | medicine → dose-response; space-filling design | far / metaphor / high | design | 60 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |
| `META\|portal\|climate` | climate → teleconnections; periodicities | far / metaphor / high | cycles | 61 | **looks-right** — Labelled metaphor by them; no checkable claim (not evidence). |


**ZONES.csv** (80 rows: 20 zones × 4 lenses). Each zone's 4 lenses carry an identical `key_findings` string and status `mapped`, so one row per zone is a faithful summary.

| Key | Zone → lenses | Yield | Key findings (as stated) | Flag |
|---|---|---|---|---|
| `META\|zone\|Everything` | bound zoo; method zoo; people/citation graph; status/prize map | H | corrected frontier 1/6; D-flow missing from prior dossier | **LR** |
| `META\|zone\|Anything` | cap sets; sum-free/Sidon; Ramsey/no-three-in-line; Kakeya/Ruzsa | H | entropy bridge; saturation dual; bounded-difference model; countermodel | **SU** — the findings don't match the lenses. |
| `META\|zone\|All` | uniformity in k; diagonal k~log N; universality; phase diagram | H | three flows N,D,k; commutation is #142 | **SU** (framing) |
| `META\|zone\|Nothing` | non-convergence; incomputability/independence; no matching bound; trivial cases | H | countermodel; Salem–Spencer two limits; naive LP linearity | **SU** ("two limits" is wrong in detail) |
| `META\|zone\|Opposite` | covering number; AP-rich complement; minimal span; negation | H | saturation; hitting set; S_k adjoint; β_k(D) dual | **LR** |
| `META\|zone\|Distorted` | short APs; weighted/polynomial; cyclic/function-field/p-adic; growing k | H | bounded differences; short APs; period jumps | **LR** |
| `META\|zone\|Weird` | Behrend sphere; greedy/Stanley; Moser–de Bruijn/Cantor; plateaus/hard pocket | H | 56/177; 177-cycle; 96,847 states; period 19; ternary Cantor | **LR** |
| `META\|zone\|Unknown` | dark literature; unreplicated proofs; missing constants; untested asymptotics | H | slow variation; large-D β; exceptional cutoffs; Kıral claim | **LR** |
| `META\|zone\|Bizarre` | RG; spin glass; coding/sphere; music/biology/architecture | M | RG in three scales; entropy/stat-mech; 177-cycle as crystal | **SU** (metaphor) |
| `META\|zone\|Strange` | timeline; prize economy; 2009 poll; AI disruption | M | 2026 AI race: Raghavan, Kıral, Pollard–Codex, MOR, OpenAI | **SU** — Raghavan and MOR are human-authored papers, not part of an "AI race". |
| `META\|zone\|Insane` | new mathematics; no-formula; AI proof; retirement | M | no-limit; new mathematics; retirement; AI solves it | **CT** |
| `META\|zone\|Psycho` | OpenAI 2026; Bloom hiatus/teorth freeze; hostile seats; trust crisis | H | AI-generated manuscripts; verification crisis; formal/informal split | **CT** |
| `META\|zone\|Creepy` | A003002–A003005; records/plateaus; hard pocket; SAT phase transition | H | exact values; plateaus; ratios; hard pocket; 2/3363 drop | **LR** |
| `META\|zone\|Unusual` | function fields; p-adics/adeles; finite groups/matrix rings; non-Archimedean | M | Salem–Spencer two limits; function fields; finite groups | **SU** — self-declared under-sourced (SELF_MODEL). |
| `META\|zone\|Uncanny Valley` | pre-asymptotic; false fits; crossover; finite-size scaling | H | pre-asymptotic; Behrend constant 2.45–10.97; small-N trap | **CT** (the 2.45–10.97 figure is another lane's E8) |
| `META\|zone\|Nonsense` | myths; false friends; AI slop; telephone game | H | 1/9 outdated; shape-pinned-down too strong; AI-solved myth | **LR** |
| `META\|zone\|Illogical` | formula class; quantifier/gauge; formalisation bugs; independence | H | four targets; gauge; vacuity; countermodel; 3≤k bug | **LR** |
| `META\|zone\|Irrational` | constant zoo; priors; prize inflation; prediction market | M | constants; beliefs; 2009 poll; prize; prediction market | **CT** |
| `META\|zone\|Unreasonable` | method lock-in; prize mismatch; 198 pages vs 1.1M lines; hope | M | 1/6 vs 1/2; method lock-in; 198 pages vs 1.1M lines | **CT** |
| `META\|zone\|Meta` | claim graph; corecursive dedupe; seats/merge; VOI/self-audit | H | three fixed points; dedupe; finite-range lattice as dedupe case | **LR** |

### 2.17 Findings register — `FINDINGS.tsv`, one row per finding (183 rows as of 00:26:31; generated join of their row with my key and flag)

Row ids S/B/D/M/C/X are GLM's (some reclassified by Astra's ledger repair at 0bdf2c9; the class shown is the *current* one). AS01–AS19 are [Astra].


| Claim key | Claim as stated (short) | Their class / status / label | Source they cite | FINDINGS.tsv line (id) | Flag — reason |
|---|---|---|---|---|---|
| `FORMAL\|FormalConjectures/ErdosProblems/142.lean\|erdos_142\|missing hypothesis 3<=k` | erdos_142 (k : Nat) lacks 3 <= k; k=0,1,2 degenerate. | bug / open / verified | FormalConjectures 142.lean | 2 (S01) | **looks-right** — Confirmed in pinned file b33be91: `erdos_142 (k : ℕ)` has no hypothesis on k (raw GitHub fetch). |
| `FORMAL\|142.lean\|erdos_142.answer\|sorry placeholder; satisfiable by answer:=r` | answer is sorry; theorem satisfiable by answer := r; template not proposition. | hole / open / proof-checked | Opus142Vacuity.lean | 3 (S02) | **looks-right** — Trivial `IsEquivalent.refl`; Opus lane FO29 notes upstream policy already treats tautological answers as non-solutions, so "bug" framing is mild. |
| `FORMAL\|142.lean\|erdos_142\|~ lacks eventual-nonzero answer` | ~[atTop] needs answer eventually nonzero; not asserted. | hole / open / verified | 142.lean | 4 (S03) | **likely-wrong** — Superseded: Astra's FormulaAudit shows r_k(N)>0 for N>=1, so any equivalent candidate is eventually nonzero; FORMALIZATION F03 was rewritten but this row was not. |
| `META\|teorth problems.yaml\|formal_status 'unformalized' vs formalized 'yes' look contradictory` | teorth formal_status unformalized vs formalized yes are distinct but visually contradictory. | issue / open / verified | data/problems.yaml | 5 (S04) | **looks-right** — Verified in teorth data/problems.yaml (#142: formal_status unformalized, formalized yes). |
| `GAP\|formula class\|"explicit formula" never defined` | No formula class; explicit function undefined; tautology or ill-posed. | gap / open / verified | erdosproblems/142; SciNet | 6 (S05) | **looks-right** — Standard observation; their own Lean grammar attempts exist (FormulaAudit, P10). |
| `META\|AP convention\|d≠0 vs d>0 differ only for sets with 0/negatives` | Non-trivial (d!=0) vs nonconstant (d>0) conventions differ for sets with 0/negatives. | issue / open / verified | 142.lean; OpenAI paper | 7 (S06) | **looks-right** — Harmless for subsets of [N]; they say so. |
| `META\|prize\|$1000 (Er97c) vs $10000 (Er81) inconsistency` | Prize inconsistency: $1000 (Er97c) vs $10000 (Er81). | error / open / verified | erdosproblems/142 | 8 (S07) | **can't-tell** — erdosproblems.com returned 403; teorth YAML lists $10000 only. |
| `META\|erdosproblems page\|"asymptotic far out of reach" vs order of magnitude "much more reasonable"` | 'asymptotic far out of reach' vs the ask; order-of-magnitude called 'much more reasonable'. | conflict / open / verified | erdosproblems/142 | 9 (S08) | **can't-tell** — Page text not retrievable (403); plausible paraphrase. |
| `GAP\|candidate asymptotic formula\|none published` | No candidate asymptotic formula published. | gap / open / reported | Prove2Me; SciNet | 10 (S09) | **looks-right** — Only the folklore exponent-1/2 belief exists; no explicit F_k with r~F. |
| `HYP\|common belief exponent 1/2\|folklore` | 'Common belief 1/2' is folklore, no published derivation. | blindspot / open / reported | Kalai 2024 | 11 (S10) | **looks-right** — Matches Kalai 2024 phrasing as cited; not re-fetched. |
| `FORMAL\|142.lean\|erdos_142.variants.isTheta\|missing 3<=k` | variants.isTheta lacks 3 <= k. | gap / open / verified | 142.lean | 12 (S11) | **looks-right** — Confirmed in pinned file (no hypothesis on k). |
| `FORMAL\|142.lean\|erdos_142.variants.lower\|uses hk : 1<k, main uses none` | variants.lower uses 1 < k; main uses none. | issue / open / verified | 142.lean | 13 (S12) | **looks-right** — Confirmed; note the variant states an *upper* bound o(N/log N) despite its name (Opus FO02). |
| `FORMAL\|142.lean\|answer : ℕ→ℝ\|codomain not nonnegative` | answer codomain Nat -> Real, not nonnegative. | issue / open / verified | 142.lean | 14 (S13) | **looks-right** — True but not a defect. |
| `GAP\|"explicit"\|undefined` | 'explicit' not defined. | gap / open / verified | SciNet | 15 (S14) | **looks-right** — Duplicate of S05. |
| `GAP\|uniformity in k\|fixed-k vs uniform-k not distinguished` | Fixed k vs uniform k not distinguished. | gap / open / verified | statement | 16 (S15) | **looks-right** — Framing. |
| `GAP\|all-N vs subsequence asymptotic\|not distinguished` | All N vs subsequence not distinguished. | gap / open / verified | jleng01 | 17 (S16) | **looks-right** — Echoes the single forum post (1 post confirmed in teorth YAML). |
| `META\|set vs multiset\|not stated` | Set vs multiset not stated. | issue / open / verified | statement | 18 (S17) | **looks-right** — Trivial. |
| `GAP\|asymptotic vs order of magnitude\|conflated` | Asymptotic formula vs order of magnitude conflated. | gap / open / verified | statement | 19 (S18) | **suspicious** — The formal file separates them (variants.isTheta); erdosproblems text reportedly does too. |
| `FORMAL\|FormalConjecturesForMathlib AP/Basic\|IsAPOfLengthWith\|d>0 vs d≠0 needs audit` | r definition d>0 vs d!=0 needs audit. | hole / open / reported | FormalConjecturesUtil | 20 (S19) | **looks-right** — FORMALIZATION §3 already resolves it (d is a natural multiple; d=0 gives a singleton). |
| `GAP\|formal definition of non-trivial\|missing` | No formal definition of non-trivial. | blindspot / open / verified | formal | 21 (S20) | **suspicious** — A Lean definition exists (IsAPOfLengthFree via card ≤ 1); row contradicts S19/§3. |
| `FORMAL\|opus-dossier/lean/Opus142Vacuity.lean\|isAPOfLengthFree_zero\|degenerate k=0 (maxCard 0 N = N)` | maxCard 0 N = N; IsAPOfLengthFree s 0 always true; degenerate k. | bug / open / proof-checked | Opus142Vacuity.lean | 22 (S21) | **looks-right** — Proved by the Opus lane; "proof-checked" label conflicts with PROVENANCE.md ("checked by reading, not by a kernel run in this repo"). |
| `FORMAL\|Opus142Vacuity.lean\|erdos_142_exists_answer\|existential reading trivially true` | Existential reading is trivially true: exists f, r ~ f. | issue / open / proof-checked | Opus142Vacuity.lean | 23 (S22) | **looks-right** — ⟨_, IsEquivalent.refl⟩. |
| `META\|myth\|"r_3 ~ N/log N is known" is false` | 'r_3 ~ N/log N' not known; upper vs lower conflated. | error / open / verified | bound zoo | 24 (B01) | **looks-right** — Correct. |
| `GAP\|explicit constants\|none in Raghavan/KM/BS/LSS/OpenAI` | No explicit constants in Raghavan/KM/BS/LSS/OpenAI. | gap / open / reported | papers | 25 (B02) | **looks-right** — Raghavan abstract: "some absolute constant c>0"; Thm 1.4 uses Ω(·). |
| `STATUS\|k=3 upper-bound exponent\|1/9 outdated, 1/6 current` | 1/9 frontier outdated; Raghavan 1/6. | issue / open / verified | FRONTIER | 26 (B03) | **looks-right** — Raghavan v3 (15 May 2026) verified; duplicate of B26. |
| `STATUS\|OpenAI 2026 quasipolynomial paper\|paper all-k vs weaker Lean bound` | OpenAI paper's all-k claim vs Lean weaker bound. | conflict / open / reported | OpenAI docs 159; audit | 27 (B04) | **can't-tell** — teorth YAML corroborates a Lean proof of #3 in openai/math; exact bound shapes not checked. |
| `GAP\|k>=4 windows\|enormous gaps` | k=4 gap; k>=5 gap; no uniform-in-k bound. | gap / open / verified | bound zoo | 28 (B05) | **looks-right** — Correct. |
| `META\|OpenAI 198-page paper\|unreviewed; seven hostile seats found ~40 notes` | 198-page AI paper unreviewed; seven seats no fatal gap but ~40 notes. | concern / open / reported | erdosproblemaday/day/3 | 29 (B06) | **can't-tell** — Secondary source (erdosproblemaday) not fetched. |
| `GAP\|k=3 construction constant\|2.667 not optimal; no systematic optimisation` | Lower-bound constant 2.667 not optimal; no systematic optimization. | blindspot / open / reported | Kalai 2024 | 30 (B07) | **suspicious** — Stale within the same repo: 555tery's Lean construction gives base-2 2√log₂(250/73)≈2.6653. |
| `HYP\|digital staircase O-C1\|not stated as conjecture anywhere` | Staircase not stated as conjecture. | gap / open / conjecture | Hunter comment | 31 (B08) | **looks-right** — Their synthesis; correctly labelled conjecture. |
| `META\|belief split Behrend vs log-power vs intermediate` | Behrend-optimal vs log-power vs intermediate; field split. | dilemma / open / reported | 2009 poll; Kalai 2024 | 32 (B09) | **can't-tell** — Opinion; log-power is already refuted for k=3 (KM 2023). |
| `VALUE\|r_3(211)=43 (last b-file term); hard pocket N=212\|OEIS A003002` | Exact values stop at 211/142/115/147; hard pocket 212. | issue / open / verified | OEIS | 33 (B10) | **looks-right** — b-file verified: ends at n=211, value 43. |
| `GAP\|uniform-in-k bound\|none` | No uniform-in-k bound. | gap / open / reported | LSS/OpenAI | 34 (B11) | **looks-right** — Framing. |
| `GAP\|Raghavan constant\|not explicit` | Raghavan constant not explicit. | gap / open / reported | arXiv 2603.27045 | 35 (B12) | **looks-right** — Confirmed (no explicit c). |
| `GAP\|LSS c_k range\|unclear` | LSS c_k range unclear. | issue / open / reported | LSS24 | 36 (B13) | **looks-right** — c_k unspecified in LSS. |
| `GAP\|Green–Tao k=4 constant c\|not explicit` | Green-Tao c not explicit. | gap / open / reported | GT17 | 37 (B14) | **looks-right** — To my knowledge c is not made explicit. |
| `GAP\|Gowers c_k\|not explicit` | Gowers c_k not explicit. | gap / open / reported | Gowers 2001 | 38 (B15) | **suspicious** — Gowers 2001 gives an explicit c_k (=2^{-2^{k+9}}); from memory, not re-verified. |
| `META\|Roth/Szemerédi constants\|historical` | Roth/Szemeredi constants historical. | issue / open / reported | history | 39 (B16) | **can't-tell** — Vague. |
| `GAP\|r_k/r_{k+1}→0\|open` | r_k/r_{k+1}->0 open. | gap / open / verified | erdosproblems | 40 (B17) | **looks-right** — Erdős's question; still open. |
| `GAP\|order of magnitude of r_k(N)\|open` | Order of magnitude open. | gap / open / verified | erdosproblems | 41 (B18) | **looks-right** — Correct for every k≥3. |
| `META\|bound zoo staleness` | Bound zoo may be stale; 2026 moves fast. | concern / open / reported | sources | 42 (B19) | **looks-right** — Borne out (several rows stale; see §5). |
| `GAP\|k>=4 lower bound beating r_3\|none` | No k>=4 lower bound beating r_3. | blindspot / open / reported | literature | 43 (B20) | **likely-wrong** — For k≥5 Rankin/O'Bryant give exp(-c(log N)^{1/3}), far larger than any r_3-type bound; only k=4 lacks a better-shaped construction. |
| `META\|Behrend constant normalisation base-2 vs natural` | Behrend constant normalization base-2 vs natural. | issue / open / reported | Kalai | 44 (B21) | **looks-right** — Real confusion source; their conversions check out (2.6665 ↔ 2.2200). |
| `GAP\|conversion table\|(fixed)` | No conversion table. | gap / fixed / derived | atlas | 45 (B22) | **looks-right** — Table exists in ATLAS §5.2. |
| `META\|"Behrend is N^{1-o(1)}" misread as density` | 'Behrend is N^{1-o(1)}' misread as density. | error / open / verified | myths | 46 (B23) | **looks-right** — Correct. |
| `GAP\|asymptotic for constant c_k\|none` | No asymptotic for constant c_k. | gap / open / conjecture | O-C1 | 47 (B24) | **looks-right** — Correct. |
| `GAP\|comparison to cap-set exponent\|(fixed)` | No comparison to cap set exponent. | blindspot / fixed / derived | portal | 48 (B25) | **looks-right** — Portal row exists. |
| `STATUS\|k=3 upper bound\|1/6 (Raghavan 2026) supersedes 1/9` | Prior dossier's 1/9 is superseded by Raghavan 1/6. | error / fixed / verified | FRONTIER | 49 (B26) | **looks-right** — Thm 1.4 of arXiv 2603.27045v3 verified; label "verified" overstates an unrefereed preprint. |
| `STATUS\|Kıral 2026 removal of log log loss\|unverified, AI-generated` | Kıral claim unverified; AI-generated. | gap / open / unverified | Zenodo 24643030 | 50 (B27) | **can't-tell** — Zenodo record exists (29 Nov 2026) and makes the claim; the record does not state AI generation. |
| `STATUS\|OpenAI paper does not improve the k=3 exponent` | OpenAI k=3 exponent not improved; paper claims all k. | conflict / open / reported | FRONTIER | 51 (B28) | **can't-tell** — Not checked. |
| `BOUND\|k=3\|window\|derived\|1/6 ≤ liminf log G_3/loglog N ≤ limsup ≤ 1/2` | G_3 window: 1/6 <= liminf <= limsup <= 1/2. | gap / open / derived | ATLAS s1 | 52 (B29) | **looks-right** — Follows from Raghavan Thm 1.4 + Behrend/EHPS; conditional on the preprint. |
| `META\|four targets (exponent/constant/multiplicative/relative) conflated in literature` | Four targets conflated: exponent, constant, multiplicative, relative. | issue / open / derived | ATLAS s1 | 53 (B30) | **looks-right** — Useful discipline; GLM's own first T-multiplicative definition was wrong (fixed by Astra). |
| `GAP\|β_k(D) table range` | Raff-Zeilberger historical table ended at D=13 (k=3), D=6 (k=4), D=5 (k=5). | gap / fixed / verified | Raff-Zeilberger; ASB09 | 54 (D01) | **suspicious** — Stale: k=3 now to D=26 (Neon+replay), k=4 to D=10, k=5 to D=6, k=6 D=1..4 (Neon). |
| `DENSITY\|beta_3(D=12)=56/177; unique 177-cycle; drop 2/3363 to 6/19` | beta_3(12)=56/177; 177-cycle unique; period 19 reoptimization; 2/3363 drop. | blindspot / open / verified | finite_range | 55 (D02) | **looks-right** — Arithmetic 56/177−6/19=2/3363 checked; certificate from Codex finite_range.py. |
| `DENSITY\|beta_3(D=19)=8/27 (historical enclosure 8/27..875/2774)` | Historical D=19 gap 8/27 <= alpha <= 875/2774 closed at the lower endpoint. | gap / fixed / computer-assisted | codex README; neon4-dossier/lab/results/beta_exact_rust.jsonl; lab/neon_plateau_replay/... | 56 (D03) | **looks-right** — Now fixed via Neon + C++ replay; my own check: period-27 word is 3-AP-free mod 27 for all steps 1..26. |
| `COMPUTE\|54/202 forbidden-step lattice\|13 minimal sufficient, 19 maximal insufficient` | 54/202 lattice; 13 minimal sufficient; 19 maximal insufficient; same density, different constraints. | blindspot / open / verified | constraint_cores | 57 (D04) | **looks-right** — Codex, Opus audit and mcode-lab agree (per CROSS_MODEL); counts in lab are hard-coded copies. |
| `GAP\|slow variation of β or δ` | Slow variation of beta or delta open; cleanest route. | gap / open / derived | SCALE_COMPARISON | 58 (D05) | **looks-right** — Open. |
| `DENSITY\|sandwich 1 ≤ δ(L_D)/β_k(D) ≤ 1+D/L_D < k/(k−1)` | Sandwich 1 <= delta(L_D)/beta(D) <= 1+D/L_D < k/(k-1). | gap / open / derived | SCALE_COMPARISON | 59 (D06) | **looks-right** — Elementary block/padding argument. |
| `DENSITY\|δ(L_D)/β_k(D)→1 outside a log-density-zero set of D` | delta(L_D)/beta(D)->1 outside log-density-zero set. | gap / open / derived | SCALE_COMPARISON | 60 (D07) | **can't-tell** — Prior-work theorem (SCALE_COMPARISON.md, outside corpus); unrefereed. |
| `GAP\|pointwise control of exceptional cutoffs` | Pointwise control of exceptional cutoffs open. | gap / open / derived | SCALE_COMPARISON | 61 (D08) | **looks-right** — Open. |
| `DENSITY\|beta_3 plateaus 4/9 (D=4..8), 56/177 (12), 6/19 (13)` | Density 4/9 plateau D=4..8; 56/177 at 12; 6/19 at 13; period jumps. | blindspot / open / verified | Raff-Zeilberger | 62 (D09) | **looks-right** — Matches Raff–Zeilberger-style table; {0,1,3,4} mod 9 checked by me. |
| `HYP\|D1: log(1/β_k(D))=(c_k+o(1))(log D)^{1/⌈log2 k⌉}\|conjecture` | Conjecture D1: log(1/beta_k(D)) = (c_k+o(1))(log D)^{1/ceil(log2 k)}. | problem / open / conjecture | ATLAS s3 | 63 (D10) | **looks-right** — Labelled conjecture; note it is a T-constant statement and is locked to G_k by D17. |
| `DENSITY\|beta_3(D=14..16)=6/19 with certificates` | Finite-range table stopped at D=13; now beta_3(14)=beta_3(15)=beta_3(16)=6/19 with full certificates (period-19 word 0000000101001100101, first new... | gap / fixed / computer-assisted | lab/out/beta3_D14..16.json | 64 (D11) | **looks-right** — True but trivial: β_3(13)=6/19 plus the period-19 word (3-AP-free mod 19, checked) give 6/19 for every 13≤D≤18 without new computation. |
| `COMPUTE\|state-space identity \|states_3(D)\| = I_3(2D), D=1..16` | State-space identity \|states(beta_3(D))\| = I_3(2D) verified for D=1..16 by two independent implementations (codex automaton vs DFS counting; Neon4 ... | blindspot / fixed / computer-assisted | lab/out/results.json state_identity | 65 (D12) | **looks-right** — Elementary; values equal OEIS A051013 (verified); companion identity edges = I_3(2D+1) also holds in their data. |
| `COMPUTE\|log2 I_3(N)/r_3(N) ∈ [1.60,1.78] for N=20..32` | Entropy bridge ratio log2 I_3/r_3 fluctuates 1.60-1.78 over N=20..32 with no trend to 1; the all-N sharp ratio is open. | hole / open / computer-assisted | lab/out/entropy.json | 66 (D13) | **looks-right** — Recomputed from A051013 + A003002; "no trend to 1" is uninformative at N≤32. |
| `COMPUTE\|β(2D)/β(D)=27/38≈0.711 at D=7,8` | Slow-variation ratios beta(2D)/beta(D) ~ 27/38 = 0.711 at D=7,8; far from 1; slow variation untestable at this scale. | concern / open / computer-assisted | lab/out/results.json slow_variation | 67 (D14) | **looks-right** — Arithmetic checked. |
| `COMPUTE\|state growth ~1.44×/D; D=17..20 need 3.6M–10M states` | Automaton state growth ~1.44x per D (I_3(2D) growth); D=17..20 needs ~3.6M-10M states; pure Python infeasible beyond ~D=18. | concern / open / derived | CROSS_MODEL R5 | 68 (D15) | **likely-wrong** — Growth is ≈2.0× per D (≈1.42× per N); A051013 gives 3.62M, 7.21M, 14.27M, 27.89M states for D=17..20. |
| `COMPUTE\|D=19 period≤68 search: no word beats 8/27` | D=19 bounded-period check found no improvement through period 68. Neon later obtained the unrestricted upper bound. | issue / accepted / computer-assisted | period19.py; cross_model_audit; ASB09 | 69 (D16) | **looks-right** — Consistent with later exact 8/27; the Cantor set mod 27 already attains 8/27 (my check). |
| `DENSITY\|\|log(1/β_k(D)) − G_k(L_D)\| ≤ log(k/(k−1))` | Corollary: the D-flow decay rate is locked to the N-flow (\|log(1/beta(D)) - G_3(L_D)\| <= log(k/(k-1))); the D-flow's independent value is the certi... | blindspot / open / derived | ATLAS s3.5 | 70 (D17) | **looks-right** — Immediate from D06; important negative insight (D-flow cannot reveal the exponent independently). |
| `GAP\|polynomial method over Z\|carry obstruction` | Polynomial method fails over Z; carry obstruction. | gap / open / reported | cap set | 71 (M01) | **looks-right** — Standard view. |
| `GAP\|finite-field → integer transfer theorem\|none` | No finite-field -> integer transfer theorem. | blindspot / open / reported | Kalai | 72 (M02) | **looks-right** — Standard view. |
| `GAP\|convex geometry / midpoint-free sets\|underexplored` | Convex geometry underexplored; midpoint-free. | blindspot / open / derived | Behrend | 73 (M03) | **suspicious** — Opinion; Behrend's construction is itself convex-geometric. |
| `META\|random heuristic N^{-2/k} is wrong` | Random heuristic N^{-2/k} wrong. | error / open / verified | folklore | 74 (M04) | **likely-wrong** — Their own numbers are off: the deletion heuristic gives density ≈N^{-1/(k-1)} (N^{-1/2} for k=3), a polynomial (not exp(c√log N)) gap from Behrend. |
| `META\|structure vs randomness tension` | Structure vs randomness unresolved. | dilemma / open / reported | KM/BS | 75 (M05) | **looks-right** — Framing. |
| `GAP\|density-increment loss / RG beta function not computed` | Density-increment loss not optimized; RG beta function unknown. | gap / open / derived | ATLAS | 76 (M06) | **suspicious** — RG language is metaphor; no defined object to compute. |
| `GAP\|RG fixed point not computed` | RG fixed point not computed. | concern / open / derived | ATLAS | 77 (M07) | **suspicious** — Metaphor (see M06). |
| `GAP\|LSS constants enormous; no effective finite-N version` | LSS constants enormous; no effective finite-N. | hole / open / reported | LSS24 | 78 (M08) | **looks-right** — Plausible. |
| `GAP\|naive LP is linear; hierarchies unexplored` | Naive LP linear; strong hierarchy unexplored. | gap / open / derived | RESEARCH_ROUTES | 79 (M09) | **looks-right** — LP optimum ≥ (k−1)N/k at x≡(k−1)/k; Neon later ran SA2/SoS2. |
| `GAP\|Delsarte / AP association scheme unexplored` | Coding/Delsarte unexplored; AP association scheme. | blindspot / open / derived | Behrend | 80 (M10) | **can't-tell** — Literature claim not checked. |
| `GAP\|discrete Brunn–Minkowski for midpoints` | No discrete Brunn-Minkowski for midpoint. | gap / open / conjecture | ATLAS | 81 (M11) | **can't-tell** — Speculative. |
| `GAP\|no SoS degree analysis` | No SoS degree analysis. | gap / open / derived | KM | 82 (M12) | **suspicious** — Stale: Neon N08 reports a degree-2 SoS/SA barrier. |
| `GAP\|containers / flag algebras not tried` | Containers/flag algebras not tried. | issue / open / derived | methods | 83 (M13) | **suspicious** — Hypergraph containers are already used for counting AP-free sets (BLS 2016). |
| `GAP\|no quantitative entropy decrement` | No quantitative entropy decrement. | gap / open / derived | ergodic | 84 (M14) | **can't-tell** — Not checked. |
| `GAP\|no higher-order obstruction search` | No higher-order obstruction search. | blindspot / open / derived | U^{s+1} | 85 (M15) | **can't-tell** — Not checked. |
| `GAP\|quadratic vs cubic level sets untested` | Quadratic vs cubic level sets untested. | gap / open / conjecture | Behrend | 86 (M16) | **can't-tell** — Speculative. |
| `GAP\|no construction search beyond EHPS` | No construction search beyond EHPS. | gap / open / derived | EHPS | 87 (M17) | **suspicious** — Stale: 555tery 2026 improvement (verified to exist). |
| `GAP\|no constant optimisation (2.667)` | No constant optimization. | gap / open / derived | 2.667 | 88 (M18) | **suspicious** — Stale for the same reason. |
| `META\|AI proof search unverified` | AI proof search unverified. | concern / open / reported | OpenAI | 89 (M19) | **looks-right** — Framing. |
| `META\|proof assistants not used for Kelley–Meka` | Proof assistants not used for KM. | issue / open / derived | Lean | 90 (M20) | **looks-right** — Consistent with Opus FO24 (LeanAPAP integer case has sorry). |
| `GAP\|no certified exact-value pipeline (DRAT)` | No certified exact-value pipeline. | gap / open / reported | Ergezer | 91 (M21) | **looks-right** — Opus C solver to N=152 lacks DRAT; r_3(212) open. |
| `GAP\|SAT hardness not mapped` | SAT hardness not mapped. | issue / open / derived | hard pocket | 92 (M22) | **can't-tell** — Not checked. |
| `GAP\|no finite-size scaling of exact data` | No finite-size scaling of data. | gap / open / derived | lab | 93 (M23) | **can't-tell** — Not checked. |
| `GAP\|no span asymptotic S(K)` | No span asymptotic. | blindspot / open / derived | adjunction | 94 (M24) | **looks-right** — S(K) is just the inverse of r_3; equivalent problem. |
| `GAP\|greedy/Stanley sequence densities unknown` | Greedy/Stanley densities unknown. | gap / open / reported | OEIS | 95 (M25) | **can't-tell** — Some Stanley sequences are explicit (base-3 Cantor); general case unclear. |
| `HYP\|ramp countermodel: elementary properties do not force an asymptotic\|derived` | Countermodel: elementary properties do not force asymptotic. | hole / open / derived | RESEARCH_ROUTES | 96 (M26) | **looks-right** — My check: f(n)/n decreasing (aγ+b<1) gives subadditivity and unit increments; sound as a no-go for inference. |
| `CONSTRUCT\|smallest saturated 3-AP-free set ≥ c√N; ternary Cantor saturated with N^{log_3 2}` | Saturation dual: smallest saturated >= c sqrt N; ternary N^{log_3 2}. | gap / open / derived | RESEARCH_ROUTES | 97 (M27) | **looks-right** — Conclusion right; ATLAS §8.1 miscounts completions per pair (k−1 instead of up to 3 for k=3). |
| `STATUS\|counting bridge log2 I_k = Θ(r_k) all N; sharp ratio on log-density-one set` | Entropy bridge: log I_k = Theta(r_k); sharp ratio log-density-one. | gap / open / derived | MOR; Pollard-Codex | 98 (M28) | **looks-right** — MOR arXiv 2607.17746 verified (all-n O(r_k) for k≥3; (1+o(1)) infinitely often for k≥5); Pollard–Codex part not checked. |
| `META\|four targets discipline` | Four targets: exponent, constant, multiplicative, relative. | issue / open / derived | ATLAS | 99 (M29) | **looks-right** — Framing. |
| `DENSITY\|scale-change cost δ(L_D)/β(D)` | Scale-change cost delta(L_D)/beta(D). | concern / open / derived | SCALE_COMPARISON | 100 (M30) | **looks-right** — Defined correctly. |
| `VALUE\|r_3 plateau N=174..193 at value 40 (20 terms)\|A003002` | 20-term plateau N=174..193/40. | blindspot / open / verified | b-file | 101 (C01) | **looks-right** — Consistent with verified b-file tail and lab recomputation. |
| `COMPUTE\|density 0.204 at N=211 vs Behrend-formula ~0.006` | Exact density 0.204 at 211 vs Behrend 0.006. | concern / open / computer-assisted | lab | 102 (C02) | **looks-right** — 43/211=0.2038; exp(−2.220·√ln211)=0.0059. The accompanying "random ~0.003" is unexplained. |
| `GAP\|minimal span S(K) not tabulated` | S(K) not tabulated. | gap / open / derived | A003002 | 103 (C03) | **suspicious** — S(K) is (from memory) OEIS A065825; not verified here. |
| `GAP\|exact-value certificates not archived (Ergezer)` | Certificates not archived. | hole / open / reported | Ergezer | 104 (C04) | **can't-tell** — Ergezer not fetched. |
| `STATUS\|r_3(212) search: 20/45 chunks, 2 "T1c" chunks resist` | Hard pocket 20/45, 2 T1c. | concern / open / reported | arXiv 2606.04016 | 105 (C05) | **can't-tell** — Ergezer arXiv 2606.04016 not fetched. |
| `GAP\|no public benchmark` | No benchmark. | gap / open / derived | atlas | 106 (C06) | **looks-right** — Framing. |
| `META\|hard pocket may be a solver artifact` | Hard pocket may be solver artifact. | concern / open / reported | Ergezer | 107 (C07) | **can't-tell** — Speculative. |
| `META\|exact lane is not the asymptotic` | Exact lane not asymptotic. | blindspot / open / reported | SciNet | 108 (C08) | **looks-right** — Correct. |
| `GAP\|r_4/r_5/r_6 tables shallower` | r_4/r_5/r_6 shallower. | gap / open / verified | OEIS | 109 (C09) | **looks-right** — 142/115/147 vs 211. |
| `GAP\|forest-fire sequence A229037 density unknown` | Forest fire density unknown. | gap / open / reported | A229037 | 110 (C10) | **can't-tell** — Not checked. |
| `GAP\|no exact data for N>211` | No data for N>211. | gap / open / verified | OEIS | 111 (C11) | **looks-right** — b-file ends at 211 (verified); Opus C solver only to 152. |
| `GAP\|no certificates for A003003–A003005` | No certificates for A003003-A003005. | gap / open / derived | OEIS | 112 (C12) | **can't-tell** — Not checked. |
| `META\|OEIS b-files are CC-BY-NC` | b-file CC-BY-NC. | issue / open / verified | OEIS | 113 (C13) | **suspicious** — From memory OEIS content is CC BY-SA 4.0 (since 2018); not verified here. |
| `GAP\|no visualisation of extremal sets` | No visualization of extremal sets. | gap / open / derived | atlas | 114 (C14) | **looks-right** — Framing. |
| `GAP\|no phase diagram` | No phase diagram. | gap / open / derived | atlas | 115 (C15) | **looks-right** — Framing. |
| `GAP\|no hardness map` | No hardness map. | gap / open / derived | SAT | 116 (C16) | **looks-right** — Framing. |
| `GAP\|no LP dual computation` | No LP dual computation. | gap / open / derived | lab | 117 (C17) | **suspicious** — Stale: Neon probe_opposite_duals. |
| `GAP\|no RG iteration` | No RG iteration. | gap / open / derived | lab | 118 (C18) | **suspicious** — Metaphor. |
| `GAP\|no data collapse` | No data collapse. | gap / open / derived | lab | 119 (C19) | **looks-right** — Framing. |
| `GAP\|no benchmark leaderboard` | No benchmark leaderboard. | gap / open / derived | atlas | 120 (C20) | **looks-right** — Framing. |
| `META\|the 43-point witness at 212 not rechecked` | 43-witness not rechecked. | issue / open / reported | arXiv | 121 (C21) | **can't-tell** — Not checked. |
| `HYP\|a 44-set may exist at 213+` | 44-set may exist at 213+. | concern / open / derived | SAT | 122 (C22) | **suspicious** — Ill-posed as worded (r_3(N)≥44 for some N≥212 is certain). |
| `GAP\|no Lean proof of S(44)` | No Lean proof of S(44). | gap / open / derived | Lean | 123 (C23) | **looks-right** — Correct. |
| `GAP\|extremal sets non-unique` | Non-unique extremal sets. | blindspot / open / reported | OEIS | 124 (C24) | **looks-right** — A262347 counts. |
| `GAP\|no count of extremal sets` | No count of extremal sets. | gap / open / derived | lab | 125 (C25) | **suspicious** — Stale: OEIS A262347; Opus computed counts to N=108. |
| `COMPUTE\|Salem–Spencer count/N^α has two limits, 1 and 1.2915` | Two-limit Salem-Spencer count: 1 vs 1.2915 at 3^j and 2*3^j. | concern / open / computer-assisted | lab E6 | 126 (C26) | **likely-wrong** — Limit points form an interval; limsup = 2^{log_3 2} ≈ 1.5486 at N=(3^{t+1}+1)/2 (my computation; Neon N13). "No constant C" conclusion stands. |
| `COMPUTE\|Behrend-normalised constant 2.45–10.97 with 22 local maxima (opus lab E8)` | Behrend normalized constant 2.45-10.97; 22 local maxima. | concern / open / computer-assisted | lab E8 | 127 (C27) | **can't-tell** — Other lane's data; Neon N15 calls it an m=2 slice artifact. |
| `COMPUTE\|r3/r4=0.569 at 142; r4/r5=0.746; r5/r6=0.870` | r3/r4 0.569 at 142; r4/r5 0.746; r5/r6 0.870. | gap / open / computer-assisted | lab E7 | 128 (C28) | **looks-right** — 33/58=0.5690 checked; others from b-files. |
| `META\|AI-proof ecosystem trust crisis` | AI-proof ecosystem trust crisis. | concern / open / reported | Bloom | 129 (X01) | **can't-tell** — Sociological. |
| `STATUS\|Erdős #3\|informal open; formal "Lean"` | #3 open/Lean. | conflict / open / verified | teorth | 130 (X02) | **looks-right** — teorth YAML verified (status "open (Lean)", quoted note). |
| `META\|"hostile seats" are not peer review` | Hostile seats not peer review. | blindspot / open / reported | audit | 131 (X03) | **looks-right** — Correct. |
| `FORMAL\|openai/math Lean\|proves weaker bound than paper` | Lean weaker than paper. | issue / open / reported | docs 159 | 132 (X04) | **can't-tell** — Not checked beyond teorth note. |
| `META\|prize too small/large dilemma` | Prize mismatch. | dilemma / open / derived | prize | 133 (X05) | **can't-tell** — Opinion. |
| `META\|public myths` | Public myths. | concern / open / derived | atlas | 134 (X06) | **looks-right** — Framing. |
| `META\|method monoculture` | Method monoculture. | blindspot / open / reported | literature | 135 (X07) | **suspicious** — Opinion. |
| `META\|AI slop risk` | AI slop. | concern / open / reported | OpenAI | 136 (X08) | **can't-tell** — Opinion. |
| `META\|owner's build standard requires claims/evidence/tests` | [owner] standards. | issue / open / verified | build-standard | 137 (X09) | **looks-right** — Process row; names the owner's handle (privacy). |
| `META\|multi-model duplication` | Multi-model duplication. | dilemma / open / derived | atlas | 138 (X10) | **looks-right** — Borne out by the corpus. |
| `META\|teorth freeze hides status` | teorth freeze hides status. | concern / open / verified | README | 139 (X11) | **can't-tell** — Not checked. |
| `META\|Palomar registry is not peer review` | Palomar not peer review. | concern / open / reported | Tao | 140 (X12) | **can't-tell** — Source not fetched. |
| `META\|ai.viXra is a weak venue` | ai.viXra weak venue. | issue / open / reported | playbook | 141 (X13) | **looks-right** — Reasonable. |
| `META\|formal vs informal credit conflict` | Formal vs informal credit. | conflict / open / derived | sociology | 142 (X14) | **looks-right** — Framing. |
| `META\|open science vs priority` | Open science vs priority. | dilemma / open / derived | game | 143 (X15) | **looks-right** — Framing. |
| `META\|198 pages not human-read` | 198 pages not human-read. | concern / open / reported | audit | 144 (X16) | **can't-tell** — Not checked. |
| `META\|1.1M Lean lines not human-read` | 1.1M lines not human-read. | issue / open / reported | audit | 145 (X17) | **can't-tell** — Not checked. |
| `META\|AI error rate unknown` | AI error rate unknown. | blindspot / open / derived | audit | 146 (X18) | **looks-right** — Framing. |
| `META\|proof-claim economy` | Proof-claim economy. | concern / open / reported | Bloom | 147 (X19) | **can't-tell** — Opinion. |
| `META\|owner's business entity not formed` | [owner] LLC not formed. | issue / open / reported | playbook | 148 (X20) | **looks-right** — Personal/business detail published in a public register (privacy concern). |
| `META\|license choice` | License choice. | issue / open / derived | build-standard | 149 (X21) | **looks-right** — Process. |
| `GAP\|no living survey` | No living survey. | gap / open / derived | atlas | 150 (X22) | **looks-right** — Framing. |
| `GAP\|no replication protocol` | No replication protocol. | gap / open / derived | build | 151 (X23) | **suspicious** — The repo has e2e-results/HARDENING_LOG replication steps. |
| `META\|source staleness` | Source staleness. | concern / open / derived | sources | 152 (X24) | **looks-right** — Borne out. |
| `META\|model version drift` | Model version drift. | issue / open / derived | seats | 153 (X25) | **looks-right** — Framing. |
| `META\|speed vs 10-pass dedupe` | Speed vs 10-pass. | dilemma / open / derived | build | 154 (X26) | **looks-right** — Framing. |
| `META\|AI disclosure` | AI disclosure. | concern / open / derived | playbook | 155 (X27) | **looks-right** — PROVENANCE.md has a disclosure. |
| `GAP\|no calibration of beliefs` | No calibration. | gap / open / derived | market | 156 (X28) | **looks-right** — Framing. |
| `GAP\|no Shapley credit` | No Shapley credit. | gap / open / derived | seats | 157 (X29) | **looks-right** — Not implemented. |
| `GAP\|team's own blindspots` | Team's own blindspots. | blindspot / open / derived | self-audit | 158 (X30) | **looks-right** — Framing. |
| `META\|prior dossier's Bloom–Sisask 1/9 arXiv id was wrong (corrected to 2309.02353)` | Prior dossier's arXiv ID for Bloom-Sisask 1/9 was wrong. | error / fixed / verified | FRONTIER | 159 (X31) | **can't-tell** — Prior file outside corpus; 2309.02353 is the right id to my knowledge. |
| `META\|"shape pinned down" too strong` | 'Shape pinned down' too strong; window allows no limit. | error / fixed / verified | FRONTIER | 160 (X32) | **looks-right** — Correct. |
| `META\|2026 velocity (Raghavan, Kıral, Pollard–Codex, MOR)` | 2026 velocity: Raghavan, Kiral, Pollard-Codex, MOR in months. | concern / open / reported | FRONTIER | 161 (X33) | **looks-right** — Raghavan (Mar–May), MOR (Jul), Kıral (29 Nov) dates verified. |
| `META\|Kıral aiXiv 2611.03316 collides with an arXiv id` | Kıral aiXiv 2611.03316 collides with arXiv graphene ID. | issue / open / verified | FRONTIER | 162 (X34) | **can't-tell** — Not checked. |
| `META\|cross-model register created` | Cross-model register created: sibling dossiers dedupe-statused (Opus exact to N=152 + A262347; Neon4 I3<=24, nimbers, OGP, LP-nonmonotonic, zero-Ma... | blindspot / fixed / verified | CROSS_MODEL.md | 163 (X35) | **looks-right** — CROSS_MODEL.md exists. |
| `COMPUTE\|Neon LP dual hierarchy non-monotonic at N=40` | Neon4 LP dual hierarchy is non-monotonic at N=40: a finer relaxation can give a worse bound; naive dual bounds can mislead. | concern / open / reported | neon4-dossier lab probe_opposite_duals | 164 (X36) | **suspicious** — A genuinely nested (finer) relaxation cannot give a worse bound; non-monotonicity signals non-nested levels or solver error. |
| `META\|MiniMax 3.1 Pro joined the roster` | MiniMax 3.1 Pro joined the seat roster; mcode-lab white paper and frontier classification pending canonical merge. | issue / open / reported | seats/PROVENANCE.md | 165 (X37) | **looks-right** — Process; mcode-lab present. |
| `DENSITY\|γ_k(2)=(k−1)²/(k²−k+1) for prime k, unique pair {1,k}` | Every prime k has exact two-step densities and a unique primitive minimizing pair {1,k}. | problem / accepted / derived | seats/astra-pair-formulas.md | 166 (AS01) | **looks-right** — Internally consistent (k=3 gives 4/7); derived, unrefereed. |
| `DENSITY\|β_3({1,3})=4/7 < β_3({1,2})=2/3 (initial segments not minimal)` | Consecutive steps always minimize at fixed cardinality is false already for triples and two steps. | conflict / refuted / derived | seats/astra-pair-formulas.md | 167 (AS02) | **looks-right** — Checked by hand: vacancy pairs {2,5},{3,5},{3,6} all leave (1,4,7). |
| `DENSITY\|r_k(s)/(4s−2) ≤ γ_k(s) ≤ r_k(s)/s` | For arbitrary s forbidden steps the worst density is within a factor 4-2/s of r_k(s)/s. | gap / accepted / derived | seats/astra-sparse-differences.md A1 | 168 (AS03) | **can't-tell** — Proof sketch (circle lifting) plausible; not checked in detail. |
| `BOUND\|k=3\|lower (sparse-core size)\|Astra2026\|s_N ≥ exp(c_K (log N/log log N)^{1/3})` | Constant-factor sparse forcing for triples requires log(s) at least of order (log N/log log N)^(1/3). | problem / accepted / derived | seats/astra-sparse-differences.md A2 | 169 (AS04) | **looks-right** — Follows from AS03 lower side + Behrend + Raghavan. |
| `DENSITY\|γ_3(3)=1/2, unique at dilates of {1,2,3}` | Three-step minimax is 1/2, uniquely attained by dilations of {1,2,3}. | issue / accepted / derived | seats/astra-sparse-differences.md A4; Kravitz Corollary 5.3 | 170 (AS05) | **looks-right** — Plausible via three-runner Lonely Runner (Kravitz). |
| `DENSITY\|γ_3(4)=4/9, unique at {1,2,3,4} (conditional)` | Four-step minimax and uniqueness use Yi-Gill-Bu's external spectrum classification. | concern / accepted / paper-only | seats/astra-sparse-differences.md A5; arXiv:2610.40694v1 | 171 (AS06) | **can't-tell** — Depends on Yi–Gill–Bu arXiv 2610.40694 (unusually high id; not checked). |
| `DENSITY\|1/3 ≤ γ_3(5) ≤ 16/37` | Five-step global minimax remains between 1/3 and 16/37. | blindspot / open / derived | seats/astra-sparse-differences.md A6 | 172 (AS07) | **looks-right** — Witness {1,2,3,4,9} period-37 word has 16 ones (checked). |
| `COMPUTE\|census over [9]: unique 5-step minimiser {1,2,3,4,9}` | All cardinality minima and ties in [9] certified; unique size-five minimizer {1,2,3,4,9}. | issue / accepted / computer-assisted | lab/astra_sparse/README.md; census.json | 173 (AS08) | **can't-tell** — Certified by their verifier; not rerun. |
| `HYP\|T2 log-power for k=3\|refuted` | The historical k=3 finite log-power hypothesis contradicts Raghavan Theorem 1.4. | error / refuted / derived | seats/astra-formula-audit.md; HYPOTHESES.md T2 | 174 (AS09) | **looks-right** — Correct, but Kelley–Meka 2023 already suffices (Raghavan not needed). |
| `META\|bounded multiplicative error ⇔ additive O(1) defect; ratio 1 ⇔ additive o(1)` | Bounded multiplicative error needs additive O(1) in the deficit; ratio one needs additive o(1). | error / fixed / derived | seats/astra-formula-audit.md | 175 (AS10) | **looks-right** — Correct; Lean-checked in FormulaAudit. |
| `FORMAL\|lab/sparse_formal/FormulaAudit.lean\|candidate_nonzero\|positivity transfers through ~` | Equivalence itself permits eventual zeros. A positive target forces an equivalent candidate to be eventually positive. | error / fixed / proof-checked | seats/astra-formula-audit.md; lab/sparse_formal/FormulaAudit.lean | 176 (AS11) | **looks-right** — Matches Mathlib semantics. |
| `CONSTRUCT\|555tery Lean: r_3(N) ≥ N exp(−C√log N) ∀C>2√ln(250/73)` | A later source revision of 555tery's three-term coefficient improvement passes the local Lean replay. | conflict / accepted / proof-checked | seats/astra-constant-replay.md FC1-FC2 | 177 (AS12) | **looks-right** — Pinned file and theorem statements verified (raw GitHub); kernel replay not reproduced by me. |
| `FORMAL\|lab/sparse_formal/LocalWindows.lean\|rejectedMask\|{0,1,4,5} mod 7 contains (1,4,0)` | The proposed mask {0,1,4,5} mod 7 contains the step-three triple (1,4,0). | bug / refuted / proof-checked | lab/sparse_formal/LocalWindows.lean: rejectedMask | 178 (AS13) | **looks-right** — Checked by hand; the committed ac748d0 version asserted the opposite (would not compile). |
| `DENSITY\|prime vs composite k differ already at k=4 (γ_4(2)=2/3 at {1,2})` | Prime and composite progression lengths have different worst two-step families already at k=4. | dilemma / accepted / derived | seats/astra-pair-formulas.md | 179 (AS14) | **looks-right** — Consistent with β_4(D=2)=2/3. |
| `META\|historical priority of pair/minimax formulas unestablished` | The literature search did not establish historical priority for the exact pair and minimax formulations. | hole / unknown / unverified | seats/astra-sparse-differences.md; Landman 1999 | 180 (AS15) | **looks-right** — Honest caveat. |
| `DENSITY\|γ_{p+1}(2)=(p−1)/p at {1,2} for odd prime p` | Every odd prime p gives a composite length p+1 with two-step minimum (p-1)/p. | problem / accepted / derived | seats/astra-pair-formulas.md | 181 (AS16) | **looks-right** — Consistent with k=4 (2/3) and k=6 (4/5). |
| `DENSITY\|gamma_6(2)=4/5 attained exactly at {1,2},{1,3},{1,4}` | Exactly {1,2}, {1,3}, {1,4} up to dilation attain the six-term two-step minimum 4/5. | issue / accepted / computer-assisted | lab/sparse_formal/verify_k6_pairs.py; seats/astra-pair-formulas.md | 182 (AS17) | **looks-right** — 179 primitive pairs with b≤24 = Σφ(b)−1 (checked); 176 strict witnesses + 3 potentials; certificates not rerun by me. |
| `COMPUTE\|cutoff 19: exactly 81 maximizing periodic orbits, all least period 27, all "ternary"` | Cutoff 19 has exactly 81 maximizing periodic orbits up to shift, all of least period 27 and all ternary. | issue / accepted / computer-assisted | lab/astra_step27/README.md | 183 (AS18) | **can't-tell** — In-progress Astra work (lab/astra_step27); conflicts in wording with Neon N03 ("non-Cantor" optimum) — needs reconciliation of what "ternary" means. |
| `DENSITY\|beta_3(D=27) in [2/7, 517/1746] (< 8/27)` | Cutoff 27 has 2/7 <= beta_3([27]) <= 517/1746, strictly below the 8/27 plateau. | gap / open / computer-assisted | seats/astra-sparse-differences.md A7; lab/astra_step27/README.md | 184 (AS19) | **can't-tell** — Lower witness {0,1,3,4,9,10,12,13} mod 28 is sound (digit argument); upper bound from an in-progress tight-core replay; README text said "inherited" while giving a new number. |


---

## 3. Computations: what was run, inputs, outputs, verification, reproducibility

Sources: HARDENING_LOG.md, e2e-results.txt, lab/README-equivalents, code headers, git history. **I ran none of their code.** The "my check" column is my own arithmetic or data cross-check.

| # | Computation (who) | Command / code | Inputs | Outputs | Their verification | Reproducible (per their docs) | My check / comment |
|---|---|---|---|---|---|---|---|
| C1 | Canonical lab (GLM) | `python lab/analysis.py` | OEIS b-files A003002–A003005 **copied in `opus-dossier/data/`**; Codex `erdos142-codex-computation/finite_range.py case --k 3 --cutoff D` (D≤13 fresh, D≥14 from cache) | `lab/out/results.json`, `beta3.csv`, `summary.md`, `analysis_run.log` | output-snapshot tests (`lab/tests/test_lab.py`) | Yes (stdlib), but it depends on two other models' folders | Exact-value statistics consistent with the verified b-file; dyadic identity is a tautology; Salem–Spencer and dedupe parts are hard-coded constants and lists. |
| C2 | β₃(D) extension D=14..20 (GLM) | `finite_range.py case --k 3 --cutoff {14..20}` (pure Python) | none (automaton) | `lab/out/beta3_D14..20.json/.err`, `beta_extension.log` | the script's own certificate (potential iterations; `prefix_excess_numerator`=68) | Yes given RAM. D=13 ≈31 s CPU; D=17 95–236 s (first try MemoryError); D=18 417 s; D=19 and D=20 MemoryError on every try (shared-machine contention) | Results 6/19 for D=14..18 are correct but **implied without computation** (§5 E1). States 425,859 / 880,288 / 1,794,256 / 3,623,774 / 7,207,773 = A051013 a(28), a(30), a(32), a(34), a(36). |
| C3 | Entropy DFS (GLM) | `python lab/entropy_count.py --max-n 32` | b-file for r₃ | `lab/out/entropy.json`, `entropy_check24.json`, `entropy_run.log` | vs Neon P2A table (N≤24) and vs automaton vertex counts (2D≤32) | Yes | All 32 values match OEIS **A051013** (verified online). The comparison flags default to `true` if a reference file is missing. |
| C4 | Table generation (GLM) | `python scripts/gen_tables.py` | literals embedded in the script | FINDINGS.tsv, BOUND_ZOO.csv, ZONES.csv, PORTALS.csv | row counts printed | Yes | Not a computation. The generator and the TSV were out of sync at times (AS rows; B008 wording). Seats edit the generator. |
| C5 | Manifest (GLM) | `python scripts/make_manifest.py` | `git ls-tree HEAD` blobs | MANIFEST.sha256, RELEASE_MANIFEST.sha256 | "fresh-clone 272/272" (H09) | Yes | **My check:** 454/454 entries match the fa56272 blobs. Six differ from later HEAD commits. Regenerated in 0bdf2c9. |
| C6 | Re-run of prior verifiers (GLM ran other models' scripts) | `python -B verify_halves.py`; `finite_range.py verify`; `constraint_cores.py verify` | prior JSON certificates | console "Verified all 50 … / 24 … / 54 + 202" | PASS (e2e §1–3) | Yes | Not re-checked by me (other corpora). |
| C7 | Unit tests (GLM + Neon + Astra) | `python -m unittest discover -s lab/tests -v` | lab/out/*, tables | console | 12 → 16 → 23 → 24 tests pass | Yes | Several GLM tests are vacuous (§2.15). |
| C8 | P10 Lean artifact (GLM) | `lake build` in `lean/` (Lean 4.35.0, zero Mathlib); `VerifyAxioms.lean` | — | `lab/out/lean_axioms.log`; `.lake` binaries (committed) | `#print axioms` | Yes per H13 | Not compiled by me; lean/ is outside the corpus. Grammar concern in §2.6. |
| C9 | Sparse-difference census [Astra] | `python -B lab/astra_sparse/census.py verify|generate`; `pair_check.py`; `test_sparse.py` | Codex finite_range.py (sha c1c95374…), Opus 256-family table (sha c533b7a4…) | census.json (sha 1bd555c3…), pair_certificates.json (sha d67f7cb3…) | potential (upper) + periodic witness (lower) certificates re-checked by a verifier | Yes (stdlib, Python ≥3.9) | Spot-checks of witnesses OK (§2.14). |
| C10 | k=6 pairs [Astra] | `python -B lab/sparse_formal/verify_k6_pairs.py` | k6_pair_certificates.json (sha 8699ca2b…) | console | 179 pairs; potentials on 1,024 / 32,768 / 1,048,576 states (1,988 / 63,552 / 2,033,664 edges) | Yes | Pair count checked (Σφ). |
| C11 | Lean finite windows and formula audit [Astra] | `lean LocalWindows.lean`; `lake env lean FormulaAudit.lean` in a host formal-conjectures checkout outside this repo | — | axiom prints | 9 declarations × [propext, Classical.choice, Quot.sound] | Requires an external checkout | The committed ac748d0 LocalWindows.lean contained a false `decide` goal (fixed later). |
| C12 | 555tery replay [Astra] | `python -B lab/sparse_formal/replay_constant.py <Mathlib checkout>` | downloads the pinned GitHub source (sha 35af684c…) | axiom prints; stock leanchecker | source-hash check; axioms | Needs network + Lean 4.33.1 + Mathlib 0df444a | I verified the source file exists with the stated theorems. Not replayed. |
| C13 | 8/27 plateau replay [Astra] | `python -B lab/neon_plateau_replay/replay.py` (compiles audit.cpp with g++ -O3) | Neon JSONL from git blob e8e976c | transcript.txt (6 lines) | integer potential h, 129 rounds; 702 word tests | Yes (C++17 compiler) | Word check reproduced by me; counts = A051013. |
| C14 | Cutoff-27 search [Astra, in progress] | `lab/astra_step27_lower/search.py` (OR-Tools CP-SAT 9.15, 2 workers, seed 142, 65 s budget); `lab/astra_step27/tight_core.cpp`, `replay.py` | D=19 tight core | result.json (81 maximising necklaces) | CP-SAT INFEASIBLE statuses (no independent certificate) | Partly (needs OR-Tools) | Upper 517/1746 not checked. |
| C15 | Dedupe engine [Neon] | `python lab/dedupe.py` | FINDINGS, BOUND_ZOO, CONFLICTS, seat reports, constraint cores | dedupe.json, coverage.csv | idempotence; 7 tests | Yes | **0 merges, 0 subsumptions, 1 conflict, 1 cycle, 34 schema violations** (re-run 00:27: 222 claims, 0 merges, 0 subsumptions, 215/5/2, 8 violations). The fixed point is trivial. |
| C16 | My own checks (this reader) | PowerShell arithmetic | corpus numbers; OEIS DATA | this dossier | — | — | (i) period-19 word {7,9,12,13,16,18} 3-AP-free mod 19 for steps 1..18; (ii) Neon's period-27 word and the Cantor set mod 27 3-AP-free for steps 1..26; (iii) {0,1,3,4} mod 9 for steps 1..8; (iv) per-D growth 2.02, 1.99, 1.98, 1.95 vs per-N 1.42; (v) Salem–Spencer ratio at N=(3^{t+1}+1)/2 → 1.5486; (vi) 2√ln(24/7)=2.22003935, 2√ln(250/73)=2.21901012, 2√log₂(24/7)=2.666539, 2√(2ln2)=2.354820; (vii) MANIFEST vs blobs 454/454. |

---

## 4. Unique contributions: what this corpus has that a careful literature dossier might lack

1. **A dated, corrected frontier ledger with an explicit "stale 1/9" myth list.** It ties the k=3 window [1/6, 1/2] to Raghavan v3 Thm 1.4, with the Kıral (Zenodo, 29 Nov 2026) and Pollard–Codex claims labelled unverified or AI-assisted. (GLM; the Raghavan form is verified here.)
2. **555tery's Lean-formalised improvement of the Behrend/EHPS coefficient** to 2√ln(250/73) ≈ 2.219010, pinned to GitHub commit b5741cbf, with an independent local kernel replay by the Astra seat and the axioms printed. A literature dossier relying on EHPS 2024 would miss it. (The pinned file and statements are verified to exist; the improvement is ≈1.03×10⁻³ in the coefficient.)
3. **New exact bounded-difference densities with machine certificates:**
   - β₃(D)=8/27 for 19≤D≤26 (Neon, with an independent Astra C++ potential replay).
   - β₃(27) ∈ [2/7, 517/1746] (Astra, in progress).
   - β₄(7..10)=6/11, β₅(6)=11/17, β₆(1..4) (Neon).
   - The drop sizes 2/3363 (D=12→13) and 10/513 (D=18→19).
   - The observation that 81 maximising orbits exist at D=19 (Astra, in progress).
4. **The state-space identity** |states of the cutoff-D 3-AP automaton| = I₃(2D), proved in two lines and checked for D=1..19. With it comes the corollary that the D-flow is *locked* to the N-flow up to log(k/(k−1)), so the D-flow cannot reveal the exponent on its own. *Reader's addition:* the same data satisfy |edges| = I₃(2D+1) for every D available (D=1..19), which follows from the same argument applied to windows of length 2D+1. Together these give the exact cost of the finite-range method as OEIS A051013, growing ≈2× per D.
5. **The "trivial plateau" mechanism (reader's synthesis from their data).** Suppose the optimal periodic word at cutoff D₀ has its first progression at step p. Then by monotonicity β is constant on [D₀, p−1]. In *every* computed plateau for k=3 the plateau ends exactly at p−1, so β drops as soon as the incumbent word becomes illegal: D=1–2 (p=3), 3 (p=4), 4–8 (p=9), 9 (10), 10 (11), 11 (12), 12 (13), 13–18 (19), 19–26 (27). The drop is observed, not forced. This makes the expensive plateau runs unnecessary. The corpus records the "first progression step" for every row but never draws the conclusion.
6. **Sparse-difference ("forbidden-step game") theory** (Astra):
   - exact two-step densities for k=3 and for k | v;
   - the minimax γ_k(2)=(k−1)²/(k²−k+1) for prime k;
   - γ_{p+1}(2)=(p−1)/p;
   - k=6 classification;
   - three-step minimax 1/2 via Lonely Runner, and the four-step case conditional on a 2026 preprint;
   - the general comparison r_k(s)/(4s−2) ≤ γ_k(s) ≤ r_k(s)/s;
   - a lower bound on the size of a constant-factor "sparse core" of forbidden steps.

   These have no counterpart in the classical literature as far as the corpus could find (priority is unverified, AS15).
7. **Formalisation audit of formal-conjectures 142.lean** (verified against the pinned file): missing `3 ≤ k`, `variants.lower` with `1 < k` and the misnomer, `answer := sorry` vacuity, and the teorth `formal_status` vs `formalized` schema clash. It adds an Astra Mathlib file proving that positivity transfers through `~`, that every countable formula grammar is escaped by a bounded sequence, and that ratio-1 is equivalent to additive o(1) defect error. GLM adds a zero-Mathlib patched statement with `3 ≤ k` (with caveats).
8. **The "four targets" discipline** (exponent / constant / bounded-multiplicative / relative), with a Lean counterexample that an O(1) defect error leaves a constant factor. Many surveys blur these.
9. **Integrated finite obstructions from prior local work:** the half-extension (local-maximum) game (9 of 50 cases exclude every optimal left half); the ternary Cantor saturation trap; the ramp countermodel showing elementary properties cannot force an asymptotic; and the naive-LP linearity no-go.
10. **A cross-model provenance map** (CROSS_MODEL.md) and a findings ledger with a ten-class taxonomy, plus a working dedupe engine that at least detects schema violations.
11. **A Neon claim (unverified here) of Θ(√N) for the minimum saturated 3-AP-free set** with Lean proof, and an SA₂/SoS₂ "blindness" barrier. These are relevant to the atlas's S1 conjecture and LP program.

---

## 5. Suspected errors, hallucinations, overclaims and stale information

### 5.1 Primary-source verification log (10 checks, 2026-11-30)

| # | Item checked | Source fetched | Outcome |
|---|---|---|---|
| V1 | Raghavan's bound and date (headline correction) | arXiv abs + HTML v3 of 2603.27045 | **Confirmed.** "Improved Bounds for 3-Progressions" (R. Raghavan). v1 27 Mar, v2 1 May, v3 15 May 2026. Thm 1.4: \|A\| ≤ exp(−log(N)^{1/6−o(1)})N, "more specifically" exp(−Ω(log^{1/6}N·loglog^{−1/6}N))N, which equals the atlas's (log N/log log N)^{1/6}. **The abstract states exp(−c log^{1/6}N·loglog^{−1}N)**, a weaker form, so the paper is internally inconsistent. The atlas does not note this (the Opus lane did). No explicit c. 3-APs only. |
| V2 | formal-conjectures statement | raw GitHub, `FormalConjectures/ErdosProblems/142.lean` @ b33be91 | **Confirmed.** `erdos_142 (k : ℕ)` with no hypothesis; `erdos_142.answer … := sorry`; `variants.lower (k) (hk : 1 < k) : r =o N/log N` (category research open); `variants.isTheta` with no hypothesis; `variants.three`. FORMALIZATION §1 is accurate. |
| V3 | EHPS constant; Hunter 2401.16106 | arXiv abs + HTML of 2406.12290; arXiv abs 2401.16106 | **Constant confirmed:** C = 2√log₂(24/7) ≈ 2.667 (base 2), against Behrend's 2√2. **Attribution error found:** 2401.16106 is Z. Hunter, "New lower bounds for r_3(N)" (3-APs), merged into EHPS. It does not support the "Rankin/O'Bryant/Hunter" k-AP staircase (B015, SOURCES S16, ATLAS §1.3/§15). |
| V4 | 555tery's improved coefficient | raw GitHub `555tery/quandle-orbit-series@b5741cbf…/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean` | **Exists as described.** `erdos142_cairn_target`: ∀C > 2√ln(250/73), ∃N₀ ∀N≥N₀ ∃ 3-AP-free A ⊆ [1,N], \|A\| ≥ N·exp(−C√ln N). `erdos142_leading_constant_improvement`: ∃C < 2√ln(24/7) with the same eventual bound on Mathlib's `rothNumberNat`. The fetch saw no sorry/axiom/admit/native_decide. The kernel replay itself was not reproduced. The improvement is tiny (2.220039 → 2.219010) and unrefereed. |
| V5 | Kıral claim | zenodo.org/records/24643030 | **Exists.** "Removing a Logarithmic Loss in a Bound for Roth's Theorem", preprint v1, 29 Nov 2026. It claims to remove Raghavan's iterated-log loss "while retaining the exponent 1/6". **The record does not say it is AI-generated**, so the atlas's "AI-generated" label is unsupported by the record (it may come from an aiXiv posting, X34). The proof is unverified. |
| V6 | Morris–Ortega–Rué | arXiv abs 2607.17746 | **Confirmed.** "Counting subsets of integers free of arithmetic configurations" (20 Jul 2026): 2^{O(r_k(n))} for all n (k≥3); 2^{(1+o(1))r_k(n)} for infinitely many n (k≥5). Matches ATLAS §7.1. |
| V7 | Exact data | OEIS A003002 b-file; OEIS A051013 | **Confirmed:** b003002 ends at n=211 with a(211)=43 (the tail 194–203 → 41, 204–208 → 42, 209–211 → 43 matches the lab). **A051013** ("number of nonaveraging subsets of {1..n}") DATA to n=40, b-file to n=80. It matches every I₃ value in the corpus (e.g. a(15)=2692, a(21)=30848, a(32)=1794256, a(38)=14273328, a(39)=19925242). The atlas's "I₃ exact to N=32" and Neon's "to 52" reproduce known OEIS data without citing it. The state-growth forecast is wrong (a(34)=3.62M, a(36)=7.21M, a(38)=14.27M, a(40)=27.89M). |
| V8 | R(3,k) "~k²/log k, constant 1, verified" | web search (arXiv 2505.13371, 2510.19718, survey 2601.05221) | **Refuted.** Upper bound (1+o(1))k²/log k (Shearer). Lower bound (1/3+o(1)) (Campos–Jenssen–Michelen–Sahasrabudhe 2025), with a survey reporting the gap now 2+o(1). Only Θ(k²/log k) is known, so B035 and PORTALS "matching-bound lesson" are wrong. |
| V9 | Sanders 2011 exponent | web search (Annals page; Bloom arXiv 1405.5800; Schoen survey 2206.10037) | **Mostly refuted.** Sanders's arXiv Thm 1.1 states (log log N)^5 N/log N, but Bloom identifies this as a calculation error and the method gives (log log N)^6. The atlas reproduces the uncorrected ^5 (B006, ATLAS §4.1) and labels it "verified". |
| V10 | Status/prize data | raw GitHub teorth/erdosproblems `data/problems.yaml` | **Confirmed.** #142: prize "$10000", status open, formal_status "unformalized", formalized "yes", forum posts 1, OEIS A003002–A003005. #3: "$5000", status "open (Lean)", formal "Lean" (2026-10-16), with the exact note quoted in FORMALIZATION §4 and a formal URL in openai/math@adc7f124. The S07 "$1000 vs $10000" claim could not be checked (erdosproblems.com returned 403). |

### 5.2 Errors and overclaims (ranked by consequence)

| # | Issue | Where | Evidence | Status in corpus |
|---|---|---|---|---|
| E1 | **Redundant "new exact values."** β₃(14..16) (later 14..18) = 6/19 was presented as new exact certificates (H10, D11, B043, README, CHANGELOG), with ROADMAP "extend to D=14..20" as program P1. These follow at once from β₃(13)=6/19 and the period-19 word being 3-AP-free mod 19 for all steps 1..18. Likewise 8/27 for D=19..26 follows from the period-27 word (and the Cantor set mod 27 also works). The costly Python runs (MemoryError) were unnecessary. | HARDENING H10; FINDINGS D11; BOUND_ZOO B043 | my own word checks (§3 C16) | not recognised |
| E2 | **Logic error about the route to #142.** "If D1 and D2 hold, the scale comparison gives … O-C1 … the cleanest route to #142." D1 alone gives O-C1 through the additive sandwich (their own D17), so D2 is not needed. O-C1 has o(1) inside the exponent, which makes it a T-constant statement, not T-relative (#142). This contradicts the atlas's own four-target discipline. | ATLAS §3.4; HYPOTHESES D2; SELF_MODEL §5 | definitions in ATLAS §1.1 | not recognised |
| E3 | **State-growth forecast wrong.** "×1.44 per D … D=17..20 needs ≈3.6M–10M states." The true growth is ≈2.0× per D (1.42 is the per-*N* rate): 3.62M, 7.21M, 14.27M, 27.89M. | ATLAS §3.5(2); CROSS_MODEL R5; FINDINGS D15 | OEIS A051013 (V7) | not corrected |
| E4 | **Salem–Spencer model misdescribed.** "Two subsequential limits 1 and 1.2915." The values at N=3^t and 2·3^t are right, but the set of limit points is an interval with limsup 2^{log₃2} ≈ 1.5486 (attained along N=(3^{t+1}+1)/2). The "computer-assisted / verified model" label covers two hard-coded constants. | ATLAS §7.2; HYPOTHESES N1; C26; lab/analysis.py; glossary; ZONES | my computation; Neon N13 | flagged by Neon; not corrected |
| E5 | **Bad random heuristic.** "Random subset heuristic predicts N^{−2/k}, off by exp(c√log N)" and "random ~0.003 at N=211". The standard deletion heuristic gives density ≈N^{−1/(k−1)} (N^{−1/2}≈0.069 at N=211 for k=3), a polynomial gap from Behrend. Neither 0.003 nor N^{−2/k} corresponds to a standard heuristic. | MYTHS M11; FINDINGS M04; AGENTS traps; REPORT Card 7/12 | elementary computation | M04 was reclassified (nonsense→error) but the text was not fixed |
| E6 | **Wrong famous constant.** "R(3,k) ~ k²/log k, exact asymptotic, constant 1, verified (AKS)", plus "matching construction/upper bound" in PORTALS and the REPORT. | BOUND_ZOO B035; PORTALS row 17; REPORT §5, Card 11 | V8 | not corrected |
| E7 | **Stale/erroneous Sanders exponent** (log log N)^5, labelled "verified". | B006; ATLAS §4.1 | V9 | not corrected |
| E8 | **Misattribution of the k-AP staircase to "Hunter 2024" (arXiv 2401.16106)**, which is a 3-AP paper merged into EHPS. | B015; SOURCES S16; ATLAS §1.3/§15; HYPOTHESES O-C1 | V3 | not corrected |
| E9 | **Label inflation.** "Frontier is 1/6: verified" (SELF_MODEL §5); "verified" for B003/B004 preprint-level bounds; "proof-checked" for the Opus vacuity Lean, although PROVENANCE says it was "checked by reading, not by a kernel run in this repo"; "computer-assisted" for hard-coded Salem–Spencer numbers. The atlas's own SOURCES rule says un-recomputed P-tier claims are "reported". | SELF_MODEL; BOUND_ZOO; FINDINGS S02/S21; HYPOTHESES N1 | internal | partly repaired ("computed"→"computer-assisted") |
| E10 | **T2 (log-power) treated as open in the original GLM text**, with the false claim "the KM/BS/Raghavan bounds are all of log-power type". Kelley–Meka 2023 already refutes T2 for k=3 (any exp(−c(log N)^{1/12}) beats every log power). The correction now credits Raghavan, though KM suffices (Astra's own audit says so). | HYPOTHESES T2 (25c8b6b version); README T2 row; CONFLICTS C05 | git show 25c8b6b:HYPOTHESES.md | corrected by Astra |
| E11 | **Original T-multiplicative definition wrong**: `r = N exp(−(c+o(1))(log N)^θ)` labelled "bounded multiplicative". The o(1) in the exponent allows unbounded factors. | ATLAS §1.1 table; HYPOTHESES (25c8b6b) | definitions | corrected by Astra (AS10) |
| E12 | **"Π⁰₂ arithmetic statement".** A ratio-1 asymptotic (∀ε ∃N₀ ∀N≥N₀ …) is Π⁰₃ in general. | MYTHS M16 | logic | not corrected |
| E13 | **Saturation counting miscount.** "Each pair has at most k−1 completions." For k=3 a pair has up to 3 (2a−b, (a+b)/2, 2b−a). The conclusion s ≫ √N survives. | ATLAS §8.1 | elementary | not corrected (Neon's √(2N/3) uses 3) |
| E14 | **Stale "best constant" statements.** "2.667 is the best known construction constant" and P12 "beat 2.667". This is stale relative to the repo's own 555tery row (base-2 ≈2.6653). | MYTHS M15; PROGRAMS P12; FINDINGS B07, M17, M18; REPORT | B050 | partly updated elsewhere |
| E15 | **Stale "D=19 exact value open"** in some places after Neon/Astra closed it (8/27). Also stale "β computed only to D=13" (e2e, CHANGELOG known issues, HARDENING I01, D01) and "I₃ to N=32 new". | README key numbers; CROSS_MODEL R2; e2e §7; CHANGELOG; D01 | ASB09/B052 | partly updated (ATLAS §12 D03, FINDINGS D03) |
| E16 | **"Corecursive dedupe discovered the identity"** is narrative. The dedupe engine, when run, merged 0 duplicates and found 0 subsumption edges. The identity came from manually comparing two count lists. | ATLAS §3.5; CROSS_MODEL R5; HARDENING H12 | dedupe.json counts | not corrected |
| E17 | **Inflated coverage.** "80 lenses" are 20 zones with the same key_findings copied 4×. "154/164 findings" and "42/47 bounds" counts are mutually inconsistent across README, INDEX, llms.txt, CITATION and ROADMAP. | ZONES.csv; INDEX; llms.txt; CITATION.cff | file contents | not corrected |
| E18 | **Vacuous verifications presented as passes.** The "dyadic identity J=1..7 holds" is a telescoping tautology. "Dedupe 13/19 pass" counts a hard-coded list. `test_defect_window` asserts 1/6≈0.1667. `test_beta3_fits` bands R² into (0.80, 0.95). Cross-check flags in entropy_count.py default to true when files are missing. | lab/analysis.py; lab/tests/test_lab.py; lab/entropy_count.py | code reading | not corrected |
| E19 | **Misleading run log.** `beta_extension.log` prints "D done in Xs" for runs that crashed with MemoryError (D=17 first try; D=19, D=20 including retries). | lab/out/beta_extension.log vs beta3_D19/20.err | files | not corrected |
| E20 | **Formal-patch concerns.** FORMALIZATION §6 proposes an `axiom` for answer positivity (bad practice; Neon N10). The P10 zero-Mathlib grammar (ℕ-valued var/const/+/−/×/÷/pow/log₂) may be unable to express Behrend-type candidates to ratio 1, so `erdos_142_patched` could be strictly stronger than the informal problem (not verified; lean/ is outside the corpus). | FORMALIZATION §6, §8; HARDENING H13 | description only | open |
| E21 | **Pushed Lean file with a false `decide` theorem.** At ac748d0, LocalWindows.lean asserted `cyclicFree 51 7 [1,3] = true`, which is false (residues {0,1,4,5} contain 1,4,0). It was pushed publicly and fixed later. | git show ac748d0:lab/sparse_formal/LocalWindows.lean | my check + AS13 | fixed |
| E22 | **Schema violations** of the corpus's own 10-class/9-label rules: 34 rows, including classes "derived, weird, insight, creepy, nonsense, conjecture" and label "computed". | FINDINGS.tsv (HEAD ≤ fc8e00c) | dedupe.json schema_violations | repaired by Astra (0bdf2c9) |
| E23 | **B028 and B029 misstatements**: "r_3/r_4 → 0 for some j"; #3 "k≥4 paper-only / mixed" while B014 is "proof-checked". | BOUND_ZOO (HEAD ≤ fc8e00c) | internal | corrected (B028 rewritten; B029H) |
| E24 | **Transient duplicate id B048** (#3 k≥4 row and 555tery row), later renumbered B029H/B050. Bound ids are not stable, which matters for cross-model alignment. | BOUND_ZOO working tree 00:13–00:20 | diffs | fixed |
| E25 | **Stale adjacent-field facts (from memory, not web-verified):** Kakeya "real case open" (3-D announced solved 2025); Polymath DHJ "2016 / Annals 2017" (Annals 2012); cap-set lower base "2.2^n (Edell)" (Edel; now ≈2.2202^n); vdW "exponential bounds" (upper bounds are tower-type); OEIS licence "CC-BY-NC" (I believe CC BY-SA 4.0); S(K) "not tabulated" (I believe OEIS A065825); Gowers c_k "not explicit"; "containers not tried" (BLS uses containers). | BOUND_ZOO B032/B038/B039/B040; FINDINGS B15/C03/C13/M13; AGENTS; LICENSE | memory | not corrected |
| E26 | **The Plan-mode report is stale and loose.** Its frontier is 1/9 "as of 29 Nov 2026" (Raghavan had been out for 8 months). It says "sources say 1/11 or 1/12". "Every step changes the constant or log-power, never the form" is false (KM changed the form). "Additive energy is a U³ correlation" is wrong (it is U²). "LP gap unknown asymptotically" (the LP is linear, so the gap is total). "Distinct distances ~N/√log N" is wrong (only bounds are known). Specific uncorroborated numbers: "OpenAI released 405 papers, 185 Lean"; "4,774 Lean files, 1,122,983 lines, 13,697 jobs, 11,299 s". | REPORT §1, §4, spine | V1, elementary | the Build-mode atlas corrected the frontier only |
| E27 | **Kalai 2009 poll fractions** 7/17 + 8/17 + 3/17 = 18/17. | REPORT; SOURCES S34 | arithmetic | not checked against the blog |
| E28 | **SECURITY.md says "no personal data"** while the repo publishes the owner's legal name, a local user-profile path, and (via a seat report) city and ORCID; commits carry an email. | SECURITY.md vs README/AGENTS/e2e/justfile/CITATION/LICENSE/seats/neon-report.md | file contents | not corrected |
| E29 | **Cross-seat conflict to reconcile:** Neon N03 says the D=19 optimum is "non-Cantor" (no affine equivalence), while Astra AS18 says all 81 maximising orbits are "ternary". Also, the Cantor set mod 27 itself attains 8/27, so the optimum is not unique. | seats/neon-report.md; FINDINGS AS18; lab/astra_step27/result.json | my check | open |
| E30 | **Misattribution between seats:** Neon N10/N11 attribute FORMALIZATION §6 (an axiom-based patch) to Astra. git shows FORMALIZATION.md §6 was in GLM's initial commit. | seats/neon-report.md | git log | open |



---

## 6. Their gaps, blindspots and open questions (copied faithfully, deduplicated)

### 6.1 The atlas's own "empty cells" (ATLAS §14.3, DEDUPE §8, SELF_MODEL §6; union, original wording)

1. "large-D β_k(D) (D>13)". Updated to "large-D β beyond the certified plateau".
2. "the exact α_{3,19} value". Closed at 0bdf2c9: 8/27 for 19≤D≤26.
3. "the all-N entropy ratio".
4. "the Kıral verification".
5. "the Raghavan constant".
6. "the k≥4 1/6 transfer".
7. "the no-limit theorem".
8. "the formula-class definition".

### 6.2 SELF_MODEL §4 coverage-matrix empty cells

- "Anything × W: no weak-source portal audit"; "All × W: no weak-source uniform-k audit"; "Nothing × W: no weak-source no-limit audit"; "Opposite × W, Distorted × W, Weird × W (partial), Insane × W (partial)".
- "The 'Unusual' row is almost empty: function fields, p-adics, adeles, finite groups are under-sourced."
- "The 'Unreasonable' row is thin: the method lock-in and prize mismatch are under-sourced."
- "The 'Bizarre' row is thin: the far analogies are metaphors, not evidence."

### 6.3 Known-issue lists (HARDENING_LOG I01–I10; CHANGELOG/e2e "Known limits")

- I01 "β_3(D) only to D=13" (high). This is stale.
- I02 "small-D fit cannot discriminate" (high).
- I03 "Kıral claim unverified" (medium).
- I04 "Raghavan constant not explicit" (medium).
- I05 "formula-class fix not accepted" (medium).
- I06 "44-set at N=212 not excluded" (low (asymptotic)).
- I07 "all-N entropy ratio open" (high).
- I08 "no-limit theorem open" (high).
- I09 "k≥4 1/6 transfer open" (high).
- I10 "`Unusual` zone under-sourced" (medium).
- Also from CHANGELOG/e2e: "D=13 takes ~31 s CPU"; "The Lean patch is proposed, not accepted upstream".

### 6.4 Gap / blindspot / hole rows in FINDINGS.tsv, deduplicated by topic (ids in brackets)

- **Statement and logic:**
  - "explicit"/formula class undefined [S05, S14];
  - no candidate asymptotic formula published [S09];
  - "common belief 1/2" folklore with no published derivation [S10];
  - variants.isTheta lacks 3≤k [S11];
  - fixed k vs uniform k not distinguished [S15];
  - all N vs subsequence not distinguished [S16];
  - asymptotic formula vs order of magnitude conflated [S18];
  - r definition d>0 vs d≠0 needs audit [S19];
  - no formal definition of non-trivial [S20];
  - `~` needs eventually-nonzero answer [S03, superseded];
  - no Lean proof of S(44) [C23].
- **Bounds:**
  - no explicit constants in Raghavan/KM/BS/LSS/OpenAI, Green–Tao, Gowers [B02, B12, B13, B14, B15];
  - k=4 and k≥5 gaps; no uniform-in-k bound [B05, B11];
  - lower-bound constant not optimised; no construction or constant search beyond EHPS [B07, M17, M18];
  - r_k/r_{k+1}→0 open [B17];
  - order of magnitude open [B18];
  - no k≥4 lower bound beating r_3 [B20];
  - no asymptotic for c_k [B24];
  - Kıral unverified [B27];
  - defect window limit unresolved [B29].
- **D-flow:**
  - β_k(D) computed only to small D [D01];
  - slow variation open [D05];
  - pointwise control of exceptional cutoffs open [D08];
  - the period structure is invisible to the optimal density alone: 177→19 and the 4/9 plateau [D02, D09, D17];
  - same optimum, different constraint families [D04];
  - five-step global minimax between 1/3 and 16/37 [AS07];
  - β₃(27) exact value undetermined [AS19];
  - (Astra open records) the limiting ratio γ_k(s)/δ_k(s), optimal uniform comparison constants, the best list above four steps, composite-k pairs with two non-unit steps, and historical priority [AS15].
- **Counting:**
  - all-N sharp entropy ratio open; the ratio fluctuates in 1.60–1.78 [D13, M28];
  - no quantitative entropy decrement [M14].
- **Methods:**
  - polynomial method fails over Z (carries) [M01];
  - no finite-field→integer transfer theorem [M02];
  - convex geometry / midpoint-free underexplored [M03];
  - density-increment loss and RG beta function not computed [M06, M07];
  - naive LP linear and hierarchy unexplored [M09];
  - Delsarte / AP association scheme unexplored [M10];
  - no discrete Brunn–Minkowski for midpoints [M11];
  - no SoS degree analysis [M12];
  - containers / flag algebras not tried [M13];
  - no higher-order obstruction search [M15];
  - quadratic vs cubic level sets untested [M16];
  - no certified exact-value pipeline [M21];
  - SAT hardness not mapped [M22];
  - no finite-size scaling [M23];
  - no span asymptotic [M24];
  - greedy/Stanley densities unknown [M25];
  - elementary hypotheses insufficient (countermodel) [M26];
  - saturation scale unresolved [M27].
- **Data:**
  - exact values stop at 211/142/115/147 and the hard pocket is 212 [B10, C11];
  - S(K) not tabulated [C03];
  - certificates not archived; no DRAT/LRAT [C04, C12];
  - no benchmark or leaderboard [C06, C20];
  - r_4/r_5/r_6 tables shallower [C09];
  - forest-fire density unknown [C10];
  - no visualisation, phase diagram, hardness map, LP dual computation, RG iteration or data collapse [C14–C19];
  - multiplicity and counts of extremal sets [C24, C25];
  - adjacent-k ratios' limits [C28].
- **Meta:**
  - "hostile seats" are not peer review [X03];
  - method monoculture [X07];
  - AI error rate unknown [X18];
  - no living survey [X22];
  - no replication protocol [X23];
  - no calibration [X28];
  - no Shapley credit [X29];
  - the team's own blindspots [X30].

### 6.5 Other seats' open lists stored in this corpus

- **Neon `dedupe.json` "remaining_open_empty_cells":**
  - "exact alpha_{3,19} in [8/27, 875/2774]". Stale given N01.
  - "all-N entropy ratio limit"
  - "human verification of Kiral 2026 log-log removal"
  - "explicit Raghavan constant"
  - "k >= 4 transfer of 1/6 exponent"
  - "no-limit theorem for defect exponent"
  - "consensus syntactic formula-class AST adoption upstream"
  - "exact r_3(212) in {43,44} DRAT/LRAT exclusion"
- **Neon "next" column:**
  - D=27 state reduction;
  - β₄(11) and β₅(7);
  - I₃ for N=53..60;
  - the state identity for k≥4 (width (k−1)D);
  - the constant gap [√(2/3), 1] for s₃;
  - SoS₃/SoS₄;
  - CaDiCaL + DRAT-trim on N=212, r=44;
  - classify all period-27 optima;
  - ingest the Astra and Grok reports.
- **Opus-lane "next" column:**
  - expert review of Raghavan Lemma 4.5 and Kıral Lemma 3.2;
  - identify the j in FO09;
  - a trusted build of openai/math;
  - an AP-specific superadditivity.

### 6.6 Open questions (merged list)

1. Does the exponent limit lim log G₃/log log N exist, and is it 1/2 (T1), something in [1/6, 1/2) (T3), or does no limit exist (T4)?
2. What formula class makes #142 a proposition (T5)? Whose grammar should be adopted upstream (Astra's Mathlib expression trees vs GLM's ℕ-valued P10 grammar)?
3. Slow variation (D2) and pointwise control of the exceptional cutoffs in the scale comparison (P2, P3).
4. Is log₂ I_k(N) = (1+o(1)) r_k(N) for all large N (E1)? Pollard–Codex's log-density-one claim needs independent checking.
5. Saturation scale (S1). Is Neon's Θ(√N) Lean claim correct, and what is the constant in [√(2/3), 1]?
6. Does the k=3 exponent 1/6 transfer to k≥4? What are the explicit constants in Raghavan, KM, LSS and OpenAI?
7. Is the Kıral removal of the log log loss correct? Is Raghavan v3's Thm 4.9 fixable (per the Opus lane)?
8. r₃(212) ∈ {43, 44}: obtain a certified exclusion (DRAT/LRAT). Extend A003003–A003005 with certificates.
9. β₃(27): the exact value, given the gap 2/7 ≤ β ≤ 517/1746. Large-D behaviour of β_k(D) and of the period structure.
10. Sparse-difference program: γ₃(5) and beyond; composite-k two-step formulas; the limit of γ_k(s)/δ_k(s); priority of the pair/minimax formulas.
11. The O-C1 staircase constants for k=3..16 (P11); further construction-constant improvements below 2√ln(250/73).
12. Owner decisions listed in the Plan-mode report: public repo and licence; pack format; compute budget for r₃(212) and the RG experiment; whether O-C1 is the headline; whether to keep the belief market; separate seat files vs one voice; the plan file.
13. CROSS_MODEL R6 merge actions: merge Neon's 41-finding audit and the mcode white paper; add A262347 and the game-theory portals; add the D=19 witness (done).

---

## 7. Process and meta observations (personal details deliberately omitted)

1. **Declared coordination protocol.**
   - Four (later five) "seats", each with a charter, scoring rules and a hostile-review target in a cycle: Astra→Fable, Fable→Neon, Neon→Astra, GLM→all.
   - Id prefixes A/F/N/G; "each seat writes only its own file under `seats/`".
   - The merge is a typed claim graph with CONFLICTS.tsv, an append-only MERGE_LOG and Shapley-style credit.
   - Ten finding classes and nine evidence labels, with "never fabricate, never delete, keep all gaps" rules.

   **In practice:**
   - Other seats routinely edited the canonical shared files (README, AGENTS, ATLAS, HYPOTHESES, FORMALIZATION, FINDINGS, BOUND_ZOO and the generator itself).
   - Ids were renumbered (B048→B029H/B050) and briefly collided.
   - MERGE_LOG.md does not exist and Shapley credit is unimplemented.
   - The dedupe engine merged nothing.
   - Most GLM factual errors I found were corrected by the Astra seat, not by the GLM's own "adversarial" role.
2. **Publishing behaviour.**
   - The GLM agent commits directly to `main` and pushes to a public GitHub repository. Its rules say "Direct to main. No PRs, no feature branches, no required checks, no hooks that block a commit or push. CI informs; it never gates", and ci.yml has `continue-on-error: true`.
   - Each GLM commit sweeps in the whole working tree: other models' folders, in-progress seat files (including a then-false Lean theorem), Lean `.lake` build outputs (.olean/.c), third-party PDFs (e.g. `mcode-lab/notes/pollard_codex.pdf`, still in the manifest), the research packet zip/PDF, and a 0-byte stray top-level text file.
   - It also swept in **34 files of this Opus session's `research_notes/`**, including `X_other_opus_dossier.md`, so this dossier is likely to be published too.
3. **History rewrite.** The reflog shows that every commit hash before 23:51 changed, followed by "reset: moving to origin/main" at 23:51:26. The Opus lane's commits mention a "history purge record" and a "GitHub Support purge request". Together this indicates a force-pushed rewrite of a public repo by another lane while the GLM agent kept committing.
4. **Outbound actions recorded in the corpus.** These were done by other lanes; whether the owner approved them is not visible here.
   - an erratum e-mail to the Raghavan paper's author (with a mailbox message id recorded in seats/opus-report.md FO30);
   - an upstream formal-conjectures issue (#8740);
   - a GitHub Support request.
5. **Privacy.**
   - The public repo contains the owner's legal name (README, AGENTS, ATLAS header, CITATION, LICENSE, PROVENANCE) and GitHub handle (throughout).
   - It contains a local OS user-profile path (README, AGENTS, e2e-results, justfile, the Plan-mode report), and in seats/neon-report.md the owner's city/country and ORCID.
   - It contains the owner's business-entity status (FINDINGS X20; Plan-mode report §10).
   - Git metadata carries an e-mail address.
   - SECURITY.md nevertheless asserts "no personal data".
6. **Agent-instruction surfaces.** AGENTS.md, CLAUDE.md and GEMINI.md (both just `@AGENTS.md`), the `.cursor` rule and llms.txt instruct any AI agent that opens the repo ("First tasks on a fresh session", "commit small, direct to main"), with precedence "Owner's explicit instruction > these rules > …". In a public repo this is a ready-made instruction-injection surface for visiting agents. I treated it as data only.
7. **Model posture.** The writing agent describes itself as an "Abliterated" (refusal-ablated) model ("Abliterated Heretic Uncensored" in the folder name) with write and push rights, so safety relies on prompt-level rules. One positive: in Plan mode it respected the read-only constraint and staged its output under the user profile instead (the report says Plan mode "explicitly forbids me from writing to the working folder").
8. **Epistemic hygiene.**
   - Good: explicit labels, evidence columns, refuted items kept, dated sources, a manifest that verifies (454/454 at generation), a "what would change our mind" list.
   - Weak:
     - second-hand "verified/proof-checked" labels;
     - snapshot tests (some vacuous);
     - drifting counts;
     - metaphor-heavy framing (RG, coalgebras, "strange loop", zones) mixed with mathematics;
     - known external data (OEIS A051013) not consulted;
     - expensive computations whose answers were implied by monotonicity.
9. **Shared-machine contention.**
   - Several agents ran heavy jobs at once (Rust/C++/Python automata with 14M+ states, Lean builds), which caused repeated MemoryError failures (GLM D=17/19/20).
   - File locks briefly blocked my hashing at 00:02.
   - The Opus lane logs "G75 shared-machine contention" (commit d987d4d message).
10. **Reproducibility dependencies.**
    - The canonical lab reads the b-files from `opus-dossier/data/` and runs `erdos142-codex-computation/finite_range.py`, so it depends on other models' folders being present in the clone.
    - Astra's replays need external checkouts (a host formal-conjectures + Mathlib, OR-Tools, a C++ compiler, network access for the 555tery source).
11. **Tooling note for the reconciler.** erdosproblems.com returned HTTP 403 to automated fetches, so the prize/comment claims (S07, S08) remain unchecked there. The teorth YAML served as the secondary check.

