# Round 7 progress (Grok seat)

Times US Pacific (PST, UTC−8). Updated after each unit. Started 1:09 PM PST, 1 December 2026.

Alex resent the full t21u prompt as t23u and asked that it be treated as round 7, skipping nothing. This file maps every clause of that prompt (the structured A–E brief and the named-lane list) to a concrete action and a status. Statuses are honest: not started, in progress, blocked, done, carry-forward (done in a previous round; re-verified or still holds), or won't do (with a reason).

Round 6 closed the live Pages dossier, cake_lpr receipts for periods 23–48, `GrokCor54` as an implication, a 41-row coverage table, and tag [v0.6.0](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.6.0) on `9e89175` (1 December 2026, US Pacific), with the other lane's snapshot check documented as known-red (GR211). This round continues the unfinished Lean, SAT, audit, site re-sync and paper work, and will cut v0.6.1 or v0.7.0 only if the new work is substantial and Grok checks are green (Alex approved that policy at t22s8).

## Baseline at the start of round 7 (`9e89175`)

Lean coverage of P1 (`coverage.tsv`, 41 rows including C5.4S): proved 10, decide 7, partial 14, statement 2, open 1, not formalizable now 5, not formalizable 2. L5.12 is **proved**: `U(1)≤1`, `U(3)≤2`, `U(a+b)≤U(a)+U(b)`, and `r₃(N)≤U(N)` are kernel-checked theorems (standard axioms only; no sorry). Other-lane coverage moves on this main (kept, not claimed as this seat): E07 proved, P5.15 partial, T5.11 open. C5.4S / `GrokCor54` is **partial**: the implication is kernel-checked; the line certificates, `r₃(211)≤43` and the 45–210 window remain hypotheses. SAT: cake_lpr 312/312; cyclic k=4 D=22 periods 23–48 receipts (26/26 `s VERIFIED UNSAT`); `r₃(212)` unchecked.

## t21u checklist (round 7)

### A. GitHub Pages (top priority)

| # | Clause | Action | Status |
|---|---|---|---|
| A1 | Publish a GitHub Pages site at 0thernes.github.io/erdos-142-atlas | Keep the live `site/` builder and `pages.yml`; do not add a second deploy | carry-forward — live at https://0thernes.github.io/erdos-142-atlas/. Re-verify this round (A12). |
| A2 | Centrepiece is the existing HTML "Erdős 142 Research Dossier"; find it | The live centrepiece is the HTML rendering of `reports/Erdős 142 Opus research dossier.md` | carry-forward |
| A3 | Check bot attachments folder | Re-list the attachments path if the store is mounted | carry-forward — was empty in round 6; re-check if needed |
| A4 | Check the MSI if needed (read-only) | Only if the HTML cannot be found elsewhere | won't do — MSI tools are not available; the live dossier is already in-repo. Not required. |
| A5 | Do not credit the dossier as Opus-authored; credit a multi-AI collaboration directed by Alex Donahue (0thernes) | Keep the director credit on every live page | carry-forward — “Directed by Alexander S. Donahue (0thernes). A multi-AI collaboration, not the work of any single model.” Re-check after any site rebuild. |
| A6 | Derive the contributor list from provenance; list only lanes that really contributed; note named lanes with no evidence | Re-read recent commits from all lanes and refresh `grok-dossier/pages/contributors.json` if the evidence changed | in progress — table exists; must be re-checked against post-v0.6.0 commits |
| A7 | Update dossier content to current truth from every lane | Re-sync the generated preamble and dated inline updates from live registers and recent other-lane work | in progress — preamble exists; must pick up work landed after the v0.6.0 cut (dispositions, diagrams, principles, MC30, etc.) |
| A8 | Real site: landing, dossier, papers, Lean coverage, SAT certificates, claims atlas with diagrams, changelog | Companions already include diagrams and principles; keep the v0.6.0 release link | carry-forward — re-verify after the re-sync |
| A9 | Accessible, fast, static HTML with MathJax or KaTeX and correct glyphs | No regression; measure if the builder or CSS changes | carry-forward |
| A10 | Deploy via GitHub Actions (`actions/deploy-pages`), generated from repo data | Keep `pages.yml`; do not add a second workflow | carry-forward |
| A11 | Enable Pages via `gh api` if needed | Already enabled | carry-forward — already live |
| A12 | Verify the live URL returns 200; set the repo homepage/About URL to it | curl the live site this round after the re-sync | not started |

### B. Lean everywhere

| # | Clause | Action | Status |
|---|---|---|---|
| B0 | Baseline coverage (before this round) | Recorded above: 41 rows, proved 8, decide 7, partial 14, statement 2, open 0 | done |
| B1 | Every theorem, lemma, erratum, challenge and finite claim in the papers and register | Re-walk `missing_inventory.tsv` (43 rows) and the disposition ledger; add Lean wills for every erratum/lemma/table claim not yet covered | not started |
| B2 | Add Lean statements for every formalizable item still missing | Same walk; do not invent proofs | not started |
| B3 | Proofs where feasible | Priority: L5.12 subadditivity of `U` and `r₃≤U`; discharge `GrokCor54` hypotheses (line certificates via kernel-checkable checkers; `r₃(211)≤43` and the 45–210 window where feasible) | in progress — L5.12 is closed. GrokCor54 now has a kernel checker: `lineCert_of_card_bound`, envelope values `E(44)=16`, `E(45)=17`, `E(211)=59` (decide), and the claimed A003002 table is checked against every line on 0..211 and the strict window 45..210 (decide, standard axioms only; reduced to table=maxCard hypotheses). `r₃(211)≤43` and the infinite tails remain hypotheses. |
| B4 | Kernel `decide` for finite checks | Use `decide +kernel` for feasible finite facts; no `native_decide` | not started |
| B5 | Lean-checkable certificate checkers (witness sets, AP-free checks, line certificates) | Needed to discharge `GrokCor54` hyps | not started |
| B6 | L5.12 via an LP definition of `U(N)` | Close the two remaining Props, or record honestly why not | done — all four conjuncts are theorems; L5.12 marked **proved** |
| B7 | Lean "challenges" file of open statements (sorry-free, defs/Props, not theorems) | Keep `GrokChallenges.lean` current | carry-forward — file exists; update as statements are proved |
| B8 | Report before/after coverage | This file and the final report | in progress — v0.6.0 / early-round-7 baseline: 41 rows, proved 8 / partial 14. After L5.12 and concurrent other-lane coverage upgrades: proved 10, decide 7, partial 14, statement 2, open 1, not formalizable now 5, not formalizable 2. |

### C. SAT everywhere

| # | Clause | Action | Status |
|---|---|---|---|
| C1 | Inventory every computational claim (r_k(N), β bounds, cutoffs, log-concavity) | Re-walk `grok-dossier/certs/inventory.tsv` | not started |
| C2 | Each claim gets a checkable certificate or an explicit "unchecked" label | Witness, cake_lpr-checked UNSAT, or explicit unchecked | not started |
| C3 | Fill gaps that are feasible on the box | e.g. small `r_k(N)` table entries, log-concavity failures at N=58,59,63,64,65,74, β₃ plateau certificates; add them to CI | not started |
| C4 | Rerun r₃(212) with proof output if feasible within ~4 h, or record why not | Do not claim anything without a checkable proof | not started |
| C5 | Certificates index page | Live `/certificates.html`; refresh if the inventory changes | carry-forward |
| C6 | CI job that re-verifies the cheap certificates | `grok-certs.yml` exists; extend it for any new cheap certificates | carry-forward — extend if C3 lands new certs |

### D. Full audit

| # | Clause | Action | Status |
|---|---|---|---|
| D1 | Audit/review/test every folder, file, line, data structure, token, syntax, LaTeX, glyph, character, math, language | Line-by-line of other seats as findings/handoffs only; Grok trees in place | not started |
| D2 | Bugs, errors, issues, problems, concerns, conflicts, dilemmas | Record in FINDINGS (Grok rows) or hand off; do not overwrite other seats | not started |
| D3 | Gaps, holes, blindspots | Same | not started |
| D4 | Improve, upgrade, update, advance the repo, papers and files | After the audit, in Grok-owned trees and the authorized dossier site | not started |
| D5 | Consolidate, minimize, optimize, with no dropped checks | Measure first | not started |
| D6 | Speed and power: no regression in either, increase both, and measure it | Time build/CI (Grok workflows and local paper/site/Lean checks) before and after any speed change | not started |
| D7 | Excellent GitHub repo and build; world-class standards; scaffolding, diagrams, modeling, architecture, systems design, ergonomics, principles, engineering | Site already has diagrams and principles pages; improve only with evidence | not started |
| D8 | Better white papers: journal quality, solid math, English, grammar, syntax, terminology, symbology, LaTeX, glyphs | Grok `papers/suite/` only; do not edit `white-paper/` | not started |
| D9 | Solid Erdős #142 linguistics (terminology and claim language) | Honest labels: computer-assisted, unchecked, refereed, preprint | not started |
| D10 | Dead files, broken links, duplication | Grok trees; hand off others | not started |

Neon stale pages (GR217): **handoff only**. Do not edit `neon4-dossier/paper/`, the Tsotchke bridge note, or `seats/neon-report.md`.

### E. Release and reporting

| # | Clause | Action | Status |
|---|---|---|---|
| E1 | Cut a release when the work is in, on a commit where all Grok checks pass | v0.6.0 already shipped. This round: v0.6.1 or v0.7.0 only if the new Lean/SAT/audit/site/papers work is substantial. Same method as v0.6.0 (annotated unsigned tag, five PDFs, SHA256SUMS, `gh release create`, attestation). Notes must include the known-red-check section (other lane's `ci` edition/snapshot job, GR211, Grok left their files alone, run URL). DOI/Zenodo/SWHID/ORCID/signing remain Alex-only. | not started — waiting for substantial new work and green Grok checks |
| E2 | Report: checklist statuses, SHAs, Lean/SAT before/after, the site check, the release URL, and what's still open | Final report to the parent | not started |

### Attribution list Alex named (t21u)

Re-verify this round against post-v0.6.0 commits. Do not invent DeepSeek work.

| Named by Alex | Evidence plan | Status |
|---|---|---|
| MiniMax | lane folders, commits, register | carry-forward — re-check |
| Grok Bot / Grok | this seat | carry-forward |
| Codex | lane folders, commits, register | carry-forward — re-check |
| Antigravity | platform for the Opus seat, not a separate results lane | carry-forward — re-check |
| OpenCode Go | one seat with GLM / abliterated models unless new evidence appears | carry-forward — re-check |
| GLM | research_notes reconciled XM_glm-*; atlas landing? | carry-forward — re-check |
| Abliterated models / Abliterate | same seat unless new evidence | carry-forward — re-check |
| DeepSeek | no in-repo research artefacts in round 6 | carry-forward — re-check; do not invent work |
| GPT / Astra | `white-paper/` academic edition | carry-forward — re-check |
| Fable | contributions line; verify | carry-forward — re-check |
| Opus | `opus-dossier/`, the 30 November dossier narrative (not sole author) | carry-forward |
| Neon / Gemini | `neon4-dossier/`, cutoff checkers; GR217 remains a handoff | carry-forward — re-check; do not edit their stale paper |
| (etc.) | MCode, Tsotchke, and any other evidenced lane | carry-forward — re-check |

### Rules in force (not optional)

- Commit on main by pathspec and push; no force, no PRs, no branches pushed.
- Never overwrite other seats' files; hand off instead. The dossier site (`site/`, the source dossier markdown, `site/build_site.py`, `pages.yml`) remains authorized by t22s3.
- Nothing on Z: or I:; no email; no account creation; no fabricated claims.
- "Certified" means machine-checked. Claim nothing from r₃(212) without a checkable proof.
- Honest status labels. Times in US Pacific.
- authorized_by for this round includes pt23u.

## Units done

1. Checklist opened in this file at the start of round 7 (`04f1394`).
2. Proved `GrokU.U_subadditive` (`U(a+b)≤U(a)+U(b)`), kernel-checked, no sorry (`c124b52` on origin/main).
3. Landed sorry-free helpers toward `r₃(N)≤U(N)`: `atomVal_indicator`, `is3AP_isAP`, `exists_maxCard_witness`, `apFree_shift`, `obj_indicator_subset` (`c87785d`).
4. Proved `GrokU.r3_le_U` and `GrokU.lemma5_12`. L5.12 is now **proved** (all four conjuncts; no sorry; axioms propext, Classical.choice, Quot.sound).
5. Kernel checker for GrokCor54 line-certificate arithmetic (`lineCert_of_card_bound`, `E_211`, claimed-table checks, `finiteStrict_of_claim`).

## Open (carried in)

- L5.12: **proved**. All four conjuncts are kernel-checked theorems (`U_one`, `U_three`, `U_subadditive`, `r3_le_U` / `lemma5_12`).
- `GrokCor54`: kernel arithmetic checker landed; `maxCard` agreement, `r₃(211)≤43`, and infinite line tails remain hypotheses.
- r₃(212) unchecked.
- GR217 Neon paper stale (handoff only).
- Other lane's `ci` “Verify the committed white-paper edition” is red (GR211).
- DOI, Zenodo, SWHID, ORCID, tag signing are Alex-only.

## Log

- 1 December 2026, 1:09 PM PST: opened the checklist and recorded the v0.6.0 baseline.
- 1 December 2026, 1:30 PM PST: `U_subadditive` compiled and was pushed at `c124b52`. r₃ helpers compiled locally; coverage note for L5.12 updated.
- 1 December 2026, ~1:30 PM PST: origin advanced with other-lane SAT work (`6def512`, finite 43-site models at lengths 211 and 212; inventory row added) and a white-paper edition publish (`6c2e3a6`). This seat did not edit those trees.
- 1 December 2026, 1:42 PM PST: `r3_le_U` and `lemma5_12` compiled sorry-free (axioms propext, Classical.choice, Quot.sound). L5.12 marked proved in coverage.tsv (proved 9, partial 13).
- 1 December 2026, 1:42 PM PST: Fast-forwarded past 14 other-lane commits to `0a9305a` before landing L5.12. Kept their coverage upgrades (E07, P5.15, T5.11, RKFIN note, lean_coverage.py identifier checks).
- 1 December 2026, 1:49 PM PST: GrokCor54 kernel checker compiled (rc=0). Envelope values and table arithmetic are kernel-checked; remaining hyps honestly recorded. CI: `grok-dossier/certs/check_r3_claim.py` hooked into grok-certs.
- 1 December 2026, 1:50 PM PST: Fast-forwarded to `fd86d2e` before landing the GrokCor54 checker; kept other-lane coverage/inventory edits and patched only the C5.4S rows.
- 1 December 2026, 1:53 PM PST: Replaced `native_decide` in the GrokCor54 checker with `decide`, so grok-papers-check / no_sorry_gate stays green. The table and window facts now depend only on propext, Classical.choice and Quot.sound.
- 1 December 2026, 1:54 PM PST: Fast-forwarded past 3 other-lane publication commits before landing the decide-only GrokCor54 checker.
- 1 December 2026, 1:58 PM PST: Re-walked missing_inventory (now 46 rows): added LC_TOP, BETA3_8_27, BETA3_3_13, and Lean wills in grok-dossier/lean-coverage/WILLS.md for every formalizable incomplete row. Landed GrokLogConcave.lean (six FAIL inequalities, decide, no sorry; fail_58 and fail_74 axiom-free). CI check_lc_certs.py certifies the r₃ values used against OEIS A003002 and the k=3 cake_lpr upper receipts. Inventory rows LC_TOP, BETA3_8_27, BETA3_3_13 added (13 cert rows). Contributors.json Grok lane updated for L5.12, Cor54 and LC. Cheap Grok checks timed (all rc=0): no_sorry_gate 0.061s, lean_coverage 0.047s, inventory --check 0.042s, check_r3_claim 0.026s, check_lc_certs 0.024s. Full grok-lean-mathlib / papers rebuild / v0.7.0 not cut in this slice. P1 already records GrokU.lemma5_12 (other-lane edition rebuild after 3c77d39).
