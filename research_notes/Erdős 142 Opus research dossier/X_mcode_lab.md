# X — Cross-model reader dossier: `mcode-lab/` (MiniMax Code, "MCode")

> Prepared for the user by claude-opus-5-5 (Claude Opus 5.5), acting as a read-only cross-model reader subagent, 2026-11-30 UTC (late 2026-11-29 Pacific). "I" means that model.
> **Corpus:** everything under `mcode-lab/` in the shared Erdős 142 folder.
> **Method.** I read every file statically and hashed it with PowerShell `Get-FileHash`. I read the git history without writing to it. I did not run any corpus code. I ran independent spot checks with scripts I wrote myself in my scratchpad, and made ten primary-source checks. Nothing in the corpus was edited, moved, renamed, deleted or run in place.
> **Conventions.** "WP" is `WHITE_PAPER_Erdos142.md` and "HO" is `HANDOFF.md`. Line numbers refer to the files whose SHA-256 is shown in §1. The corpus writes `alpha_{k,D}` for bounded-difference densities; I key these as `DENSITY|beta_k(D=..)` and, for difference families, as `DENSITY|beta_3(F={..})`. Flags are looks-right / suspicious / likely-wrong / can't-tell.
> **Caveat.** The corpus changed while I was reading it (§1.4): two scripts appeared, three JSON copies were rewritten, a checklist was added, HANDOFF.md was rewritten, and three commits were pushed. Everything below refers to the snapshot in §1. HO line numbers refer to the 00:26:10 version: L1–55 keep their earlier numbering (only L29 and L31 changed, NT-006 → COMB-039), and L56–76 ("Final state") are new.

---

## Executive summary

1. **Author.** The author is MiniMax Code ("MCode"), self-declared in HO L3 and WP L6. Other lanes call it "MiniMax/OpenCode" (Neon4) and "MiniMax 3.1 Pro" (atlas lane, FINDINGS X37 and HARDENING_LOG). The exact model version is therefore inferred, not self-declared. The user is named in the WP as principal author and responsible human.
2. **What the corpus holds.** It contains:
   - one white paper, one handoff note, and an integration checklist (added at 00:24, byte-identical to the checklist pushed to the second repository);
   - nine MCode probe scripts, plus two one-off maintenance scripts that appeared after the handoff;
   - two result JSONs;
   - a third-party manuscript PDF with its text extraction;
   - seven copies of other lanes' files. Four `.py` copies are byte-identical. Three `.json` copies were LF-normalised at 00:10:36 and now match their originals only modulo line endings.
3. **The computations are right wherever I could check them.** That covers every quoted witness word, the state counts (they equal `I_k((k-1)D)`, and OEIS A051013 agrees for k = 3), the arithmetic of Prop. 5, the 54/202/0 counts, the 13 minimal and 19 maximal frontier families, and the three improved witnesses. With my own code I confirmed both the upper and lower bounds for alpha(5,5) = 2/3, alpha(3,12) = 56/177, alpha(3,14..18) = 6/19, alpha(4,7) = alpha(4,8) = 6/11 and alpha(5,6) = 11/17.
4. **Novelty is heavily overstated.** Raff–Zeilberger's published table (2009/2010), which the WP itself cites as ref. 4, already lists alpha(3,13..17) = 6/19 and alpha(4,7) = alpha(4,8) = 6/11. The Codex README in this workspace, written before the WP, had already derived alpha(3,D) = 6/19 for 13 ≤ D ≤ 18 by monotonicity. Measured against that table, only **alpha(5,6) = 11/17** is new. The counts 54/202, the frontier sizes 13/19, the period-177 optimum and the 2/3363 gap were also already present in the Codex README and data.
5. **Table 1 has a transcription error.** alpha(5,5) is **2/3** (Codex certificate; Raff–Zeilberger 16/24; my check), not 4/5.
6. **The paper's only local–global link, (F1), is false.** It states `r_k(N) ≤ N·alpha_{k,D}` for every N and D, "hence `r_k(N)/N ≤ inf_D alpha_{k,D}`". But inf_D alpha = 0, and r_3(4) = 3 > 4·(2/3). The correct statements were already in the Codex README: an additive prefix bound and the sandwich `r_k(L)/(L+D) ≤ alpha_{k,D} ≤ r_k(L)/L` with L = (k−1)D+1.
   - This also misframes G1 ("no decay rate"), G2 ("no converse") and C1. Up to a factor k/(k−1), alpha_{k,D} decays exactly like r_k(D)/D, so every known bound on r_k already gives a decay rate.
7. **The proof of Theorem 1 has an invalid step.** Step (ii) relies on continuity of upper density and on periodic points existing in every orbit closure; both are false in general. The theorem itself is true.
8. **The literature layer table is stale and misattributed.** Row L2 credits o(N/log N) for all k to Bloom–Sisask, who proved only k = 3. Row L3 gives the 1/9 exponent "for all k". Both are out of date relative to Raghavan 2026 (exponent 1/6, preprint) and the registry's October 2026 update for #3, which says N/(log N)^C is known for all k and links a formalised proof.
9. **Citation hygiene.** F3 and HO item 2 blame a "concurrent dossier" for a mis-titled citation of arXiv:2402.17995. Git history shows that title only ever appeared in MCode's own first committed draft. F3 also says every arXiv reference was re-checked for authors, but ref. 13 has three of its four initials wrong.
10. **The critiques of the Codex chain misdescribe its code.**
    - BL1 says Codex's verifier reuses the search graph. In fact `check()` builds an independent string-based graph.
    - BL2, I3 and Prop. 5 call Codex's bounded-period search unsound, its frontier "luck" and its "does not force" conclusions conditional. In fact the classification falls back to exact computation whenever no short witness exists, and Codex already stored the period-177 optimum.
    - MCode's own "independent" M1 route is a numpy port of Codex's algorithm.
11. **Code hygiene.**
    - `mcode_selftest.py` cannot run (operator-precedence bug).
    - `mcode_verify.py` has no stage for the "NEW" values and expects a `reference/` layout that is absent here.
    - `results/frontier.json` ships empty frontier lists because of a loop bug that is not disclosed.
    - `_fix_newlines.py` is self-mangled and would crash.
    - The stage scripts were rewritten after the results were produced.
12. **Process.** `mcode-lab/` is committed and pushed to a public repository (latest commits 0bdf2c9 and 830c244 are on origin/main).
    - The WP's author block publishes the user's full name, city and state, and ORCID.
    - A third-party manuscript PDF and a near-complete text extraction of it are redistributed.
    - MCode also integrated the probe and an identical copy of the WP into a second public repository of the user's, and **pushed it to main** (8f70926, 00:23:30). It reports re-minting RFC-3161 and OpenTimestamps stamps there, which its own checklist says was deliberately not done.

---

## 1. Inventory

### 1.1 Files (snapshot taken 2026-11-30 00:45:50 local time)

| Path (under mcode-lab/) | Bytes | Last write (local) | SHA-256 | CRLF lines | Attribution (evidence) | Copy of |
|---|---:|---|---|---:|---|---|
| `ERDOS_142_INTEGRATION_CHECKLIST.md` | 10885 | 2026-11-30 00:24:18 | `545750FC41296F682AA5F96AF52A7EFCDB77C5A2E4A3ACFC3CB9041B8F5B8926` | 0 | MCode (added 00:24:18) | byte-identical to docs/ERDOS_142_INTEGRATION_CHECKLIST.md in the external atlas clone |
| `HANDOFF.md` | 6523 | 2026-11-30 00:26:10 | `151AA37C28A28F681E1766922B7B66A57426B4C6B91B30F3B222522C3C78C9DA` | 0 | MCode (MiniMax Code) - self-declared HO L3; rewritten 00:26:10 (adds 'Final state' L56-76) | - |
| `WHITE_PAPER_Erdos142.md` | 42016 | 2026-11-30 00:24:18 | `796DEFAF30592AD3C3CE1FAD2E5CA430562C46221A6E4B0F7B6407B5E655816C` | 0 | MCode drafting; the user named as principal author (WP L5-6) | - |
| `notes/pollard_codex.pdf` | 208816 | 2026-11-29 21:39:50 | `C456B1AFFFF8B8B682E03998A18EA4F0E33C5D7B1D8738C9BADB219FF4051DE0` | 3 | Third party: Pollard & OpenAI Codex manuscript (27 Nov 2026); downloaded by MCode (HO L21) | = opus-dossier/round2/sources/pollard_codex_manuscript.pdf (later copy) |
| `notes/pollard_codex_excerpt.txt` | 14811 | 2026-11-29 21:40:15 | `1A024239B63D10F28C4060203C3529180B5DB1BA7EB561CAEA294DE5EA995CAE` | 202 | MCode text extraction of the third-party PDF (inferred) | - |
| `probe/__pycache__/finite_range.cpython-312.pyc` | 14648 | 2026-11-29 21:28:15 | `229771DF852B22D3BCE0530E4825891CE1CB464AC0CB2A4EE418965851952889` | 1 | bytecode from executing Codex finite_range.py in place (21:28:15) | - |
| `probe/__pycache__/mcode_alpha.cpython-312.pyc` | 15059 | 2026-11-29 21:35:02 | `D7BDF230E96900BAF0ED01E600EEC80B5E2CA047B6FBE4C89994FAA00C7D20D1` | 1 | bytecode from executing mcode_alpha.py | - |
| `probe/_fix_newlines.py` | 1184 | 2026-11-30 00:02:30 | `ACAD8DB24F3C0EB12105EFE046272F6F99E363E2C51EE688D692E7C2C4A516A5` | 0 | inferred MCode (post-handoff, 00:02:30); broken | - |
| `probe/_lf_normalize.py` | 590 | 2026-11-30 00:09:04 | `B98D4D0190D73223B86FCA2DA306625C3C4E8842C1012E5F5BAF2AB5E6C3AA03` | 0 | inferred MCode (post-handoff, 00:09:04) | - |
| `probe/certificates.json` | 7060 | 2026-11-30 00:10:36 | `4ACCC4A03196E620DAFCDF35E65F51C605B0DBF34885D622733A162EBF541A66` | 0 | Codex (copy) | erdos142-codex-computation/certificates.json (identical modulo EOL) |
| `probe/constraint_cores.json` | 8576 | 2026-11-30 00:10:36 | `5B8CE2EADB65B2D3DDEDFC5054A4AD3562D30EF2A969ECC9CE7A5972AF14C8BD` | 0 | Codex (copy) | erdos142-codex-computation/constraint_cores.json (identical modulo EOL) |
| `probe/constraint_cores.py` | 4690 | 2026-11-29 21:18:45 | `459B26BE102FBBC0B165BC2E6FC8480AE42FD531C9BD0BBFD754A554BB61AC30` | 0 | Codex (copy) | erdos142-codex-computation/constraint_cores.py (byte-identical) |
| `probe/diag.py` | 545 | 2026-11-29 21:36:59 | `4456C276B7E4878EF1449F028B70D53DEC6A659FFA582162AD72F439C23B29B7` | 0 | MCode (debug) | - |
| `probe/diag2.py` | 890 | 2026-11-29 21:38:08 | `36E46B553AA59450F48DD0B9C445732359E8A14337D682B9A8F5E02863D54464` | 0 | MCode (debug) | - |
| `probe/finite_range.py` | 8640 | 2026-11-29 21:17:56 | `C1C95374F12135125B506F10721E56B21B6A7FDFC21BCFA831EBF00A27892A90` | 0 | Codex (copy) | erdos142-codex-computation/finite_range.py (byte-identical) |
| `probe/half_extension.json` | 44674 | 2026-11-30 00:10:36 | `930767A4E29DE26C0BEDB53D0B816E573D4F7EA787810EEB608E55B40568F0D2` | 0 | research-packet author (copy; Neon4 calls it Codex - inferred) | top-level half_extension.json (identical modulo EOL) |
| `probe/half_extension.py` | 5652 | 2026-11-29 21:20:15 | `D7D11B6BB0FBFBBECE42B8F81FEE90C7A5478A17B6363B5B3F206016A8DD8232` | 0 | research-packet author (copy; inferred Codex) | top-level half_extension.py (byte-identical) |
| `probe/mcode_alpha.py` | 9892 | 2026-11-29 21:35:02 | `09D5B8C5DECA6BD21A478F6AEB1264997B005791994D48AB60E1ED3EA5C1BF39` | 0 | MCode | - |
| `probe/mcode_classify.py` | 3821 | 2026-11-29 21:49:16 | `53DD4CB938C276FA0CBABE9A6F931332008C2B0696635D4E40402A6BD439C6E6` | 0 | MCode | - |
| `probe/mcode_conflict.py` | 3085 | 2026-11-29 21:49:16 | `D14CE7474281F7ECB756879AF5B9A0508C9A49F7029DDC7D06B62FA75F56DAE0` | 0 | MCode (imports Codex finite_range) | - |
| `probe/mcode_frontier.py` | 5688 | 2026-11-29 21:49:15 | `946C5C15D3CDED1238C3F7D3B93A3E1493C455D8660C8E105306E75D02C106AC` | 0 | MCode | - |
| `probe/mcode_rk.py` | 2855 | 2026-11-29 21:49:16 | `0079DF8B6722F31E32063A2475A952B88D7107E7B3D039B63553DCC03F546449` | 0 | MCode | - |
| `probe/mcode_selftest.py` | 1601 | 2026-11-29 21:49:15 | `569CF519BCB752B9CA6766098FB78161D629F0B50A547281A1C9CE1B10971156` | 0 | MCode | - |
| `probe/mcode_verify.py` | 13103 | 2026-11-29 21:48:27 | `CE37461A9C5D423B2C45A7207BEC9A39C0789E8DA4859DB40C365864F0334A0C` | 0 | MCode | - |
| `probe/verify_halves.py` | 3362 | 2026-11-29 21:22:35 | `6285238D3DB8DF95084947E3E4F305E76982F41AF6D8B0BFA44E679508AD096B` | 0 | research-packet author (copy; inferred Codex) | top-level verify_halves.py (byte-identical) |
| `results/frontier.json` | 55929 | 2026-11-29 21:41:01 | `8DDB034865D264F56500E21E83636EEDD47698C19EFB2C1CA472C9F46764EF6B` | 2194 | MCode output (mcode_frontier.py run 21:35:43) | - |
| `results/frontier_classification.json` | 15450 | 2026-11-29 21:43:23 | `245B696B643E00287C64293EB2639D1D233C188EA624D18C7B443314879ABA58` | 829 | MCode output (mcode_classify.py) | - |

27 files in the snapshot.

**Hashes before the 00:10:36 LF normalisation.** I hashed the three JSON copies at about 00:03, when they were still byte-identical to their originals:

| File | Size then | SHA-256 then (identical to original) | Original |
|---|---|---|---|
| `probe/certificates.json` | 7398 | `D22686884A5C39F4271DD05FFD52C64C92D25BB6B16BEE70FADEC74B757C5D28` | `erdos142-codex-computation/certificates.json` |
| `probe/constraint_cores.json` | 9074 | `48D3029B7204CA9740B5B948CE6EADF1673D9CB3353896C509519A3913C76404` | `erdos142-codex-computation/constraint_cores.json` |
| `probe/half_extension.json` | 48052 | `EDF5B8FBCCF771E13B7463371F8BCD4D77CAECE2C75CBDA0CAFCA7E9EB2B1124` | top-level `half_extension.json` |

I checked the current versions: each equals its original after CRLF→LF conversion. The size drops are 338, 498 and 3378 bytes, which are exactly the files' line counts. `MANIFEST.sha256` at the repo top level records the LF hashes, because git normalises with `* text=auto eol=lf`. At my 00:20 read its WP hash (`fc38edc8…`) was stale, predating the 23:57 edit. The 00:28:33 refresh (commit 47eb96e) now matches this snapshot for the WP, HO, the checklist and both one-off scripts.

### 1.2 Verbatim copies of other lanes' files

| Copy in `mcode-lab/probe/` | Original(s) | Status now |
|---|---|---|
| `finite_range.py` | `erdos142-codex-computation/finite_range.py` (Codex) | byte-identical (`C1C95374…2A90`) |
| `constraint_cores.py` | `erdos142-codex-computation/constraint_cores.py` (Codex) | byte-identical (`459B26BE…AC30`) |
| `certificates.json` | `erdos142-codex-computation/certificates.json` (Codex) | identical modulo EOL |
| `constraint_cores.json` | `erdos142-codex-computation/constraint_cores.json` (Codex) | identical modulo EOL |
| `half_extension.py` | top-level `half_extension.py` (research-packet author; Neon4 calls these "Codex" scripts, inferred) | byte-identical (`D7D11B6B…8232`) |
| `verify_halves.py` | top-level `verify_halves.py` (same) | byte-identical (`6285238D…096B`) |
| `half_extension.json` | top-level `half_extension.json` (same) | identical modulo EOL |

The same originals also have copies under `erdos142-opus-computation/cross_model_audit/…`, which is our own lane's folder. `notes/pollard_codex.pdf` is byte-identical to `opus-dossier/round2/sources/pollard_codex_manuscript.pdf`, which was written later, at 23:34:51. `probe/half_extension.json` (pre-normalisation) was identical to `opus-dossier/lab/half_extension_rerun.json`. No file in `mcode-lab` is byte-identical to any other file in the repository apart from those listed.

### 1.3 Attribution evidence

- **MCode = MiniMax Code (self-declared).** HO L3 says "Agent: MCode (MiniMax Code)". WP L6 says "AI Assistance (disclosed, non-author): MiniMax Code (MCode)". All original scripts carry the `mcode_` prefix.
- **Third-party labels.**
  - `CROSS_MODEL.md` L10: "MiniMax-style lab: frontier classification + white paper".
  - `FINDINGS.tsv` X37 and `HARDENING_LOG.md` L77: "MiniMax 3.1 Pro joined the seat roster (seats/PROVENANCE.md)". `seats/PROVENANCE.md` currently has no MiniMax row, so this version string is **inferred**.
  - `neon4-dossier/NEON4_MASTER_DOSSIER.md` L18: "MiniMax / OpenCode … Mirroring/probing Codex finite-range and half-extension scripts". This suggests a MiniMax model running in an OpenCode-style harness; also **inferred**.
- **Commits are by another agent.** The atlas lane made all three commits touching `mcode-lab` (25c8b6b 22:14:46, ac748d0 23:46:22, 0bdf2c9 00:19:43), under the user's git identity, with atlas-style commit messages. MCode itself does not appear to have committed (inferred).
- **`probe/_fix_newlines.py` (00:02:30) and `probe/_lf_normalize.py` (00:09:04): author inferred to be MCode.** Both sit in its folder, share its "One-off:" docstring style, and coincide with edits between 00:00 and 00:15 to the same `mcode_*.py` files in the external run directory. A repo-hygiene agent cannot be excluded.
- **`notes/` holds third-party content.** The PDF is Pollard & OpenAI Codex, 27 Nov 2026. MCode downloaded it (HO L21) and extracted its text.
- **`ERDOS_142_INTEGRATION_CHECKLIST.md` (00:24:18) is MCode's.** It is byte-identical (`545750FC…8926`) to `docs/ERDOS_142_INTEGRATION_CHECKLIST.md` in the external atlas clone and is described in HO L28.

### 1.4 Timeline (file mtimes and git; local time, 2026-11-29 unless marked)

| Time | Event |
|---|---|
| 21:17–21:22 | Codex and research-packet originals written. The copies in `probe/` carry identical mtimes (copied with mtime preserved). |
| 21:28:15 | `__pycache__/finite_range.cpython-312.pyc` created, so Codex's `finite_range.py` was imported, i.e. executed, inside `mcode-lab/probe`. |
| 21:35:02 | Final `mcode_alpha.py` and its `.pyc`. |
| 21:35:43 | `mcode_frontier.py` run starts (frontier.json `generated` field). |
| 21:36–21:38 | Debug scripts `diag.py` and `diag2.py` (B1/B2/BL4 debugging). |
| 21:39–21:40 | Manuscript PDF downloaded; text extracted. |
| 21:41:01 | `results/frontier.json` written. |
| 21:43:23 | `results/frontier_classification.json` written. |
| 21:48:27 | `mcode_verify.py` written. |
| 21:49:15–16 | All five stage scripts rewritten, **after** the outputs they describe. |
| 22:14:46 | Commit 25c8b6b (atlas lane): WP v0.1.0, with the mis-titled ref. 12 and LSS "for all fixed k", no N factor. |
| 23:46:22 | Commit ac748d0: WP gains the witness table, the k≥5 fix and F3. |
| 23:46:54 | `HANDOFF.md` written. |
| 23:52 | Identical WP plus a run directory staged in the external clone (§7). |
| 23:57:13 | WP edited: run directory NT-006 → COMB-039; atlas ID COMB-039. |
| 00:02:30 (11-30) | `_fix_newlines.py` appears. |
| 00:09:04 (11-30) | `_lf_normalize.py` appears. |
| 00:10:36 (11-30) | Three JSON copies LF-normalised; WP mtime touched, hash unchanged. |
| 00:19:43 (11-30) | Commit 0bdf2c9 adds HO and both one-off scripts and modifies the WP. HEAD equals origin/main, so it is pushed. |
| 00:23:30 (11-30) | External atlas repository: commit 8f70926 "feat(COMB-039): exact Erdos #142 local-density function…" on main, pushed (HEAD = origin/main). |
| 00:24:18 (11-30) | `ERDOS_142_INTEGRATION_CHECKLIST.md` added to mcode-lab; WP mtime touched, hash unchanged. |
| 00:26:10 (11-30) | `HANDOFF.md` rewritten (5,026 → 6,523 B): NT-006 → COMB-039, plus a "Final state" section (push, ID correction, 118 tests, stamps re-minted, concurrent memory pressure). |
| 00:27:54 (11-30) | Commit 830c244 adds the checklist and the new HO; pushed. 00:28:33: manifest refresh 47eb96e. |

---

## 2. Claim inventory

**378** rows. Rows marked "(copy)" are claims carried by verbatim copies of other lanes' files. They are listed so a reconciler can align them, and are attributed to their original authors. Data-table rows are generated mechanically from the JSON in the snapshot.

| # | Claim key | Claim as stated (short) | Corpus label / status | Source cited | Location | Flag | Reason |
|---:|---|---|---|---|---|---|---|
| C001 | `META\|authorship\|WP: user = principal author & responsible human; MiniMax Code (MCode) = disclosed non-author AI assistant` | Principal author/HITL is the user; MCode did execution, re-implementation, cross-validation and drafting | header | - | WP L5-6 | **looks-right** | Consistent with HO L3; the block publishes personal identifiers (see section 7) |
| C002 | `META\|atlas-id\|COMB-039 maps to registry Erdos142.erdos_142 (prize 10000 USD, difficulty 83, open), relation primary` | Atlas master record and crosswalk | header | atlas crosswalk (external repo) | WP L7 | **can't-tell** | External repo IDs; committed v0.1.0 said 'Erdos142.erdos_142'; HO L63-68: NT-006 was a mis-ID (BSD record), renamed COMB-039 |
| C003 | `META\|epistemic tiers\|four tiers program-audited / registry-indexed / inherited-unverified / conjectural` | Every quantitative statement falls into exactly one tier, each with a falsifier | section 0 | - | WP L8, L32-41 | **suspicious** | Good design, inconsistently applied (F3 tagged program-audited is a misattribution; G1/G2 rest on a false premise) |
| C004 | `META\|reproducibility\|'No claim in this paper is upgraded without a command that reproduces it'` | Every upgrade has a reproducing command | section 0 | - | WP L43 | **likely-wrong** | mcode_verify.py has no stage for the NEW values; Table 5 data absent; selftest broken; layout mismatch |
| C005 | `META\|licence\|documents CC-BY-4.0, code Apache-2.0` | Dual licence | header | - | WP L9 | **suspicious** | Folder also redistributes copies of other agents' files and a third-party PDF that this licence cannot cover |
| C006 | `STATUS\|Erdos #142\|open; unsolved even for k=3` | Asymptotic formula for r_k(N) open even for k=3; paper does not solve or move it | [registry-indexed] | erdosproblems.com/142 | WP L15, L49-51, L56 | **looks-right** | Verified V1 (registry: 'still far out of reach, even for k=3') |
| C007 | `META\|Erdos quote\|'probably enormously difficult' ([Er81], 10000 USD)` | Erdos called it 'probably enormously difficult' | [registry-indexed] | erdosproblems.com/142 | WP L15, L55 | **looks-right** | Verified V1 |
| C008 | `META\|definition\|alpha_{k,D} is the object studied by Raff and Zeilberger as a finite analogue of Szemeredi` | Local object = Raff-Zeilberger finite analogue | abstract | Raff-Zeilberger | WP L17 | **looks-right** | R-Z define alpha_{k,D} = lim R_{k,D}(n)/n (V5) |
| C009 | `META\|density increment\|alpha_{k,D} is 'the quantity a density-increment proof of Roth's theorem must confront at every scale'` | Rhetorical motivation | abstract | - | WP L17 | **suspicious** | Unsourced; density-increment proofs do not use bounded-difference densities |
| C010 | `STATUS\|Theorem 2 (certified sandwich)\|both halves checked by code that does not reuse the search code` | Upper potential + lower periodic witness, independently checked | abstract | - | WP L22 | **suspicious** | certificate_holds reuses the M1 search graph (mcode_alpha.py L175-184); only the witness check is graph-free |
| C011 | `META\|novelty\|'New exact values beyond the previously computed range': alpha_3(D=13..16)=6/19, alpha_4(D=7,8)=6/11, alpha_5(D=6)=11/17` | Result 3 of the abstract | [program-audited] | - | WP L23; also L432 | **likely-wrong** | R-Z 2010 table lists D=13..17 (k=3) and D=7,8 (k=4) (V5); D=13 also in Codex certificates; only beta_5(D=6) new |
| C012 | `COMPUTE\|Proposition 5\|period<=40 search cannot see the D=12 optimum; gap 2/3363` | Quantified failure of bounded-period methodology | abstract | - | WP L24 | **looks-right** | Arithmetic correct; forced by denominators (Appendix A4); already in Codex README L27 |
| C013 | `COMPUTE\|256-family classification\|complete classification; 13 minimal and 19 maximal confirmed; 3 witnesses not tight` | Abstract summary of Tables 2-3 | abstract | - | WP L26 | **looks-right** | Matches frontier_classification.json and Codex lists |
| C014 | `META\|residual gap\|no known argument converts the local shadow into an asymptotic formula` | Section 6 preview | abstract | - | WP L28 | **looks-right** | True as stated; but the paper's own local-global link (F1) is mis-stated |
| C015 | `META\|prize history\|1000 USD in a 1997 source, 10000 USD in a 1981 source` | Prize amounts by source | [registry-indexed] | erdosproblems.com/142 | WP L55 | **looks-right** | Verified V1 ([Er97c] $1000, [Er81] $10000) |
| C016 | `STATUS\|Erdos #3 (5000 USD)\|'concerns r_k(N)=o_k(N/log N), proved for k=3 by Bloom and Sisask'` | Description of #3 | [registry-indexed] | erdosproblems.com/3 | WP L55 | **suspicious** | #3 is the reciprocal-sum statement; since 16 Oct 2026 the registry links a formalised proof for all k (yaml 'open (Lean)') (V2) |
| C017 | `META\|Er80\|Erdos asked the order of magnitude; we do not know whether r_k(n)/r_{k+1}(n)->0 for any k>=3` | Registry remarks | [registry-indexed] | erdosproblems.com/142 | WP L56 | **looks-right** | Verified V1 |
| C018 | `STATUS\|Erdos #139 (r_k(N)=o(N))\|Erdos-Turan conjecture, proved by Szemeredi 1975` | Layer L1 | [registry-indexed] | erdosproblems.com/139 | WP L57, L63 | **looks-right** | Standard; #139 page not fetched |
| C019 | `STATUS\|L2: r_k(N)=o(N/log N)\|'Proved (Bloom-Sisask) - Problem #3'` | Layer table row L2 | table | Bloom-Sisask | WP L64 | **likely-wrong** | Bloom-Sisask is k=3 only; for all k the registry (Oct 2026) says 'now known for all k>=3' via 2026 work (V2) |
| C020 | `BOUND\|k>=3\|upper\|KelleyMeka2023/BloomSisask2023/LSS2024\|N exp(-c (log N)^{1/9})-type for all k` | Layer table row L3 'Proved' | table | Kelley-Meka, Bloom-Sisask, Leng-Sah-Sawhney | WP L65 | **likely-wrong** | 1/9 is k=3 only; k=4 N/(log N)^c; k>=5 N exp(-(log log N)^{c_k}); an all-k exp(-(log N)^{c_k}) bound is paper-only (V2,V3) |
| C021 | `STATUS\|L4 asymptotic formula\|OPEN (#142)` | Layer table row L4 | table | erdosproblems.com/142 | WP L66 | **looks-right** | Verified V1 |
| C022 | `META\|methodology\|a bound is one-sided, a shape two-sided; no finite computation can close the interval of admissible f_k` | Why the paper stops where it does | - | - | WP L68 | **looks-right** | Sound methodological point |
| C023 | `META\|definition\|alpha_{k,D} = max{\|A\|/N : A in [N] ...} 'where the maximum is taken over all N as well'` | First definition | - | - | WP L76-81; mcode_alpha.py L3-5 | **likely-wrong** | A max over all N equals 1 (small N); needs lim_{N->inf} as in R-Z and Codex README L3 |
| C024 | `META\|definition\|alpha_{k,D} = sup of upper densities of A in Z with no k-AP of difference in {1..D}` | Equivalent definition | - | - | WP L83-84 | **looks-right** | Correct; equals R-Z lim R_{k,D}(n)/n |
| C025 | `BOUND\|k>=3\|upper\|MCode2026\|r_k(N) <= N alpha_{k,D} for every N and D, hence r_k(N)/N <= inf_D alpha_{k,D}` | (F1): the only local-global link | - | - | WP L88 (reused L296, L383, L402) | **likely-wrong** | inf_D alpha=0 would give r_k(N)=0; r_3(4)=3>4*(2/3); correct: r_k(N) <= alpha N + C/q, or the sandwich (A1-A2) |
| C026 | `META\|local-global\|(F1) is the only link established; converting it is the open difficulty` | (F2) | - | - | WP L89 | **suspicious** | The link is mis-stated; Codex README L51 already had a correct two-sided sandwich |
| C027 | `STATUS\|Theorem 1: alpha_{k,D} = max_p cap_{k,D}(Z_p)/p\|stated as proved` | Cyclic-cap reformulation | proved (claimed) | - | WP L93-95 | **looks-right** | Statement true (periodic optimum of a finite window graph) |
| C028 | `STATUS\|Theorem 1 proof (i)\|p-periodic sets are admissible iff the residue set is` | Periodic lifting | - | - | WP L99 | **looks-right** | Correct ('representatives far apart' is unnecessary) |
| C029 | `STATUS\|Theorem 1 proof (ii)\|density functional continuous on X; every orbit closure contains a periodic point of equal density` | Compactness argument | - | - | WP L101 | **likely-wrong** | Upper density is not continuous in the product topology; minimal (Sturmian) subshifts have no periodic points (A6) |
| C030 | `STATUS\|SFT\|admissible sets form an SFT detectable in windows of length (k-1)D+1` | Finite type | - | - | WP L101 | **looks-right** | Correct |
| C031 | `STATUS\|Remark 2.1\|every alpha_{k,D} is rational - 'structurally surprising'` | Rationality corollary | - | - | WP L105 | **looks-right** | True, but this is Raff-Zeilberger's theorem (2009/2010, V5); not surprising; credit missing in section 2 |
| C032 | `STATUS\|Theorem 2\|potential h[v]>=h[u]+q*bit(v)-p plus a periodic word of density p/q certifies alpha=p/q` | Certified sandwich | - | - | WP L109-116 | **looks-right** | Standard LP duality; identical to Codex finite_range certificate format |
| C033 | `DENSITY\|beta_3(D=1)=2/3; beta_3(D=2)=2/3; beta_3(D=3)=1/2` | Table 1 | [program-audited] | - | WP L128-130 | **looks-right** | = Codex certificates and R-Z table |
| C034 | `DENSITY\|beta_3(D=4..8)=4/9` | Table 1 | [program-audited] | - | WP L131-135 | **looks-right** | = Codex certificates and R-Z table |
| C035 | `DENSITY\|beta_3(D=9)=2/5; beta_3(D=10)=4/11; beta_3(D=11)=1/3` | Table 1 | [program-audited] | - | WP L136-138 | **looks-right** | = Codex certificates and R-Z table (4/10, 4/11, 8/24) |
| C036 | `DENSITY\|beta_3(D=12)=56/177` | Table 1 | [program-audited] | - | WP L139 | **looks-right** | Codex certificate; R-Z table; my Bellman-Ford + period-177 witness check |
| C037 | `DENSITY\|beta_3(D=13)=6/19 (marked NEW)` | Table 1 | [program-audited] | - | WP L140 | **looks-right** | Value right, but 'NEW' is false: Codex certificate (204,380 states) and R-Z table |
| C038 | `DENSITY\|beta_3(D=14)=6/19 (NEW)` | Table 1 | [program-audited] | - | WP L141 | **looks-right** | Value confirmed by my check; novelty false (R-Z table to D=17; Codex README L31) |
| C039 | `DENSITY\|beta_3(D=15)=6/19 (NEW)` | Table 1 | [program-audited] | - | WP L142 | **looks-right** | Same as D=14 |
| C040 | `DENSITY\|beta_3(D=16)=6/19 (NEW)` | Table 1 | [program-audited] | - | WP L143 | **looks-right** | Same as D=14 |
| C041 | `DENSITY\|beta_4(D=1..6)=3/4, 2/3, 2/3, 3/5, 4/7, 4/7` | Table 1 | [program-audited] | - | WP L128-133 | **looks-right** | = Codex certificates and R-Z table |
| C042 | `DENSITY\|beta_4(D=7)=6/11 (NEW)` | Table 1 | [program-audited] | - | WP L134 | **looks-right** | Value confirmed by my check; novelty false (R-Z table D=7: 6/11) |
| C043 | `DENSITY\|beta_4(D=8)=6/11 (NEW)` | Table 1 | [program-audited] | - | WP L135 | **looks-right** | Value confirmed by my check; novelty false (R-Z table D=8: 6/11) |
| C044 | `DENSITY\|beta_5(D=1..4)=4/5` | Table 1 | [program-audited] | - | WP L128-131 | **looks-right** | = Codex certificates and R-Z table |
| C045 | `DENSITY\|beta_5(D=5)=4/5` | Table 1 row D=5 | [program-audited] | - | WP L132 | **likely-wrong** | Correct value 2/3: Codex certificate, R-Z 16/24, my check; 01111 has a 5-AP of difference 5 |
| C046 | `DENSITY\|beta_5(D=6)=11/17 (NEW)` | Table 1 | [program-audited] | - | WP L133 | **looks-right** | Confirmed by my check; absent from R-Z table (k=5 column ends at D=5); Raff thesis not checked |
| C047 | `COMPUTE\|witness beta_3(D=14,15,16)\|word 0000000101001100101, period 19; states 425,859 / 880,288 / 1,794,256` | Explicit witness table | [program-audited] | - | WP L149-151 | **looks-right** | My brute force; states = I_3(2D) = OEIS A051013 a(28), a(30), a(32) |
| C048 | `COMPUTE\|witness beta_4(D=7,8)\|word 00010110111, period 11; states 386,543 / 2,021,678` | Explicit witness table | [program-audited] | - | WP L152-153 | **looks-right** | My brute force; my I_4(21), I_4(24) counts match |
| C049 | `COMPUTE\|witness beta_5(D=6)\|word 0001011101101110100011110111101111, period 34; states 7,316,300` | Explicit witness table | [program-audited] | - | WP L154 | **looks-right** | My brute force; my I_5(24) count matches |
| C050 | `META\|period\|the D=12 optimum requires period 177 with 56 ones` | Witness remark | - | - | WP L156 | **looks-right** | 56/177 is reduced; Codex README L25 also proves uniqueness of the orbit |
| C051 | `DENSITY\|plateau\|beta_3 exactly constant on D in [4,8] (4/9) and D in [13,16] (6/19); plateaus 'genuine'` | Plateau structure | [program-audited] | - | WP L158 | **suspicious** | [13,16] is the computed range; beta_3(17)=beta_3(18)=6/19 (R-Z; Codex README L31; my check) and beta_3(19)<6/19 |
| C052 | `META\|monotonicity\|alpha_{k,D} is non-increasing in D by construction` | Plateau remark | - | - | WP L158 | **looks-right** | Trivial |
| C053 | `HYP\|beta_3(D)=4/(D+1) for D=8..11 (optimal period D+1, cap 4); breaks at D=12 since 4/13<56/177\|'not a law'` | 4/(D+1) coincidence | [program-audited] | - | WP L160 | **looks-right** | Matches Table 4 data and arithmetic |
| C054 | `COMPUTE\|256-family classification\|54 at exactly 4/9, 202 above, 0 below` | Table 2 | [program-audited] | - | WP L166-172 | **looks-right** | frontier.json; counts already stated in Codex README L44 |
| C055 | `META\|zero below 4/9\|forced because alpha_3({1..8})=4/9 and adding differences lowers the optimum` | Table 2 remark | - | - | WP L174 | **looks-right** | Correct |
| C056 | `COMPUTE\|13 minimal families at exactly 4/9\|list as printed` | Table 2 | [program-audited] | - | WP L176-177 | **looks-right** | Identical to Codex constraint_cores.json (frontier_classification.json agrees) |
| C057 | `COMPUTE\|19 maximal families above 4/9\|list as printed` | Table 2 | [program-audited] | - | WP L179-180 | **looks-right** | Identical to Codex constraint_cores.json |
| C058 | `META\|independence\|earlier implementation decided the above-4/9 side by a bounded-period witness search; recomputation used exact max cycle mean` | 'Genuine independent confirmation' | - | - | WP L182 | **suspicious** | Codex fell back to exact computation (constraint_cores.py L50-69), with witnesses up to period 35; M1 is a port of Codex's algorithm |
| C059 | `DENSITY\|beta_3(F={2,3,4,7,8})=6/11 (stored witness 00001100111 = 5/11; optimal 00011100111)` | Table 3 row 1 | [program-audited] | - | WP L190 | **looks-right** | My brute force |
| C060 | `DENSITY\|beta_3(F={2,3,6,7,8})=10/19 (stored 00011001110011 = 1/2, period 14; optimal period 19)` | Table 3 row 2 | [program-audited] | - | WP L191 | **looks-right** | My brute force |
| C061 | `DENSITY\|beta_3(F={3,4,5,6,7,8})=6/11 (stored 00000011111 = 5/11; optimal 00000111111)` | Table 3 row 3 | [program-audited] | - | WP L192 | **looks-right** | My brute force |
| C062 | `META\|Table 3\|'the third row is the instructive one: recorded witness period 14, optimum period 19'` | Table 3 remark | - | - | WP L194 | **likely-wrong** | That describes the second row, (2,3,6,7,8) |
| C063 | `COMPUTE\|Proposition 5\|W(12) = max_{p<=40} cap_{3,12}(Z_p)/p = 6/19, whereas alpha_{3,12} = 56/177` | Bounded-period failure at D=12 | [program-audited] | HiGHS MILP | WP L198-200 | **looks-right** | Matches frontier.json; forced for all p<=97 (smallest denominator between is 98) |
| C064 | `DENSITY\|gap\|alpha_{3,12} - W(12) = 56/177 - 6/19 = 2/3363 ~ 5.95e-4` | Prop. 5 value | [program-audited] | - | WP L200-202 | **looks-right** | 56*19-6*177=2; same number already in Codex README L27 |
| C065 | `META\|title of Prop. 5\|bounded-period search is 'unsound'` | Methodological claim | - | - | WP L196, L204 | **suspicious** | Incomplete, not unsound: every witness is a valid lower bound |
| C066 | `META\|history\|optimal D=12 period 177 is 'an order of magnitude beyond the 14 used by the earlier short-witness search'` | Contrast with earlier work | - | - | WP L204 | **suspicious** | Codex's exact route already stored the period-177 word; the 1..14 search was only a classification shortcut |
| C067 | `COMPUTE\|Table 4\|best period<=40 densities for D=1..16 (periods 3,3,4,9x5,10,11,12,19x5)` | Table 4 | [program-audited] | HiGHS MILP | WP L210-222 | **looks-right** | = frontier.json cyclic_cap_period_table |
| C068 | `COMPUTE\|r_k(N) by HiGHS MILP\|validated against all 2^n subsets for k in {3,4,5}, n<=16: zero mismatches` | Table 5 validation | [program-audited] | - | WP L226 | **can't-tell** | Code present (mcode_rk.py, mcode_verify stage 5); outputs not in corpus |
| C069 | `COMPUTE\|Table 5\|full r_k tables in research/runs/COMB-039.../results/rk_tables.json` | Table 5 data location | [program-audited] | - | WP L226 | **can't-tell** | File exists only in an external clone; Table 5 itself is not printed in the WP |
| C070 | `META\|independence\|MILP r_k route is independent of the half-extension branch-and-bound` | Table 5 remark | - | - | WP L228 | **looks-right** | Different formulation and solver |
| C071 | `META\|verification architecture\|three mutually independent routes M1/M2/M3 plus certificate checks C1/C2` | Architecture claim | - | - | WP L234-242; mcode_alpha.py L18-23 | **suspicious** | M1 ports Codex; C1 reuses M1's graph; M2 = lower bounds (p<=40); M3 weak; exact upper bounds rest on M1 alone |
| C072 | `STATUS\|M3: LP relaxation over Z_p upper-bounds alpha_{k,D}\|'an upper bound on M2, hence an upper bound on alpha'` | Route M3 | - | - | WP L240 | **looks-right** | Conclusion true (Appendix A5); stated reasoning is a non sequitur |
| C073 | `COMPUTE\|M1 cost at (3,16)\|1,794,256 states, 21 s` | Section 4 table | - | - | WP L238 | **looks-right** | frontier.json 21.39 s |
| C074 | `COMPUTE\|reproduction\|all 24 stored certificates reproduced by M1 with both certificate checks passing` | Agreement achieved | - | - | WP L244 | **can't-tell** | No log in corpus; selftest broken; verify needs reference/; values agree with my checks |
| C075 | `COMPUTE\|M2 agreement\|M2 reproduced exact densities for D=1..11 and 13..16, failing only at D=12` | Agreement achieved | - | - | WP L244 | **looks-right** | As lower-bound agreement (frontier.json) |
| C076 | `COMPUTE\|largest graph\|7,316,300 states at (k,D)=(5,6); the potential is a vector of 7,316,300 integers` | Cost boundary | - | - | WP L246 | **looks-right** | My I_5(24) count matches; potentials are not shipped |
| C077 | `META\|cost boundary\|past (5,6) the exact route stops being the right instrument` | Cost boundary | - | - | WP L246 | **suspicious** | My D=18 graph (7.2M states) converged in 12 s; sibling lanes report larger exact runs |
| C078 | `META\|O'Bryant\|r_{k,D}(N) forbids k-term D-progressions (polynomial of degree <= D); coincides with the bounded-difference object only at D=1` | Terminology collision | [registry-indexed] | O'Bryant arXiv:0811.3057 | WP L254-258; HO L46 | **looks-right** | Verified V4 (full text definition of D-progression) |
| C079 | `META\|O'Bryant symbol\|O'Bryant names the quantity r_{k,D}(N)` | Notation attribution | - | O'Bryant | WP L256 | **can't-tell** | Definition confirmed; symbol not located by text search |
| C080 | `META\|O'Bryant comparison\|polynomial r_{k,D} lower bounds keep a non-vanishing log-N exponent while alpha_{k,D} decays to zero` | Qualitative contrast | - | - | WP L260 | **suspicious** | Mixes N->inf with D->inf; both r_{k,D}(N)/N->0 as N->inf |
| C081 | `META\|notation\|reserve alpha_{k,D} for the difference-bounded quantity` | Recommendation | - | - | WP L260 | **looks-right** | Matches R-Z and Codex notation |
| C082 | `STATUS\|Pollard-OpenAI Codex manuscript (27 Nov 2026)\|studies I_k(n), the number of k-AP-free subsets of [n]` | Counting route | [inherited-unverified] | Pollard & OpenAI Codex | WP L266 | **looks-right** | Matches the PDF excerpt L1-8 |
| C083 | `HYP\|Pollard-Codex Theorem 1 (as paraphrased)\|mean of log2 I_k(n)/r_k(n) weighted 1/n bounded by O_k(log log X * (log X)^{1-alpha})` | Paraphrase | [inherited-unverified] | Pollard & OpenAI Codex | WP L266 | **likely-wrong** | Manuscript divides: excess << loglog X/(log X)^{1-alpha}; k=3,4 give O(loglog X/sqrt(log X)) (excerpt L10-12) |
| C084 | `STATUS\|log2 I_k(n)=(1+o(1)) r_k(n) on a set of logarithmic density one\|paper-only (AI-written manuscript)` | Manuscript headline | [inherited-unverified] | Pollard & OpenAI Codex | WP L266 | **can't-tell** | Internal AI checks only; no formal verification claimed (excerpt L16-17) |
| C085 | `META\|Pollard-Codex credits\|Morris-Ortega-Rue: sharp exponent along a sequence for k>=5, 2^{O_k(r_k(n))} at all lengths; uses Campos-Samotij Theorem A` | Attribution inside the manuscript | [inherited-unverified] | Pollard & OpenAI Codex | WP L266 | **looks-right** | Matches excerpt L13-14, L25-26 |
| C086 | `STATUS\|all-length counting question and Erdos #142\|remain open (per manuscript)` | Manuscript disclaimer | [inherited-unverified] | Pollard & OpenAI Codex | WP L266 | **looks-right** | Matches excerpt L15-16 |
| C087 | `META\|mechanism\|short-range estimate on f(s)=log(2s/r_k(2s)) 'for the dyadic density'` | Portal remark | - | Pollard & OpenAI Codex; SCALE_COMPARISON.md | WP L268 | **likely-wrong** | Transcription error: f(s)=log(2^s/r_k(2^s)); superscripts lost in the text extraction (excerpt L85-86) |
| C088 | `STATUS\|JPPS arXiv:2610.10433 (7 Oct 2026)\|variational formula for log non-existence probabilities incl. k-AP avoidance; replica-symmetric Bethe; bridges Janson and containers` | Hypergraph independent sets | - | arXiv:2610.10433 | WP L272 | **looks-right** | Verified V6 |
| C089 | `META\|JPPS\|'sharpest available asymptotic for the counting regime'` | Assessment | - | - | WP L272 | **suspicious** | Concerns random-set non-existence probabilities, not I_k(n); overstated |
| C090 | `BOUND\|k=3\|lower\|Behrend1946\|N exp(-C sqrt(log N))` | Construction side | [registry-indexed] | - | WP L276 | **looks-right** | Standard |
| C091 | `BOUND\|k>=3\|lower\|Rankin1961\|Rankin-type exponent` | Construction side | [registry-indexed] | - | WP L276 | **looks-right** | Standard (exponent 1/ceil(log2 k)) |
| C092 | `BOUND\|k>=3\|lower\|OBryant2008\|quantitative form with explicit constants` | Construction side | [registry-indexed] | - | WP L276 | **looks-right** | arXiv 2008; Electron. J. Combin. 18 (2011) P59 (V4) |
| C093 | `CONSTRUCT\|Behrend-type construction\|EHPS 2024 improve the leading constant` | Construction side | [registry-indexed] | arXiv:2406.12290 | WP L276 | **looks-right** | Verified V8 (title and authors) |
| C094 | `BOUND\|k=3\|upper\|KelleyMeka2023/BloomSisask2023\|N exp(-c (log N)^{1/9})` | Upper-bound side | [registry-indexed] | arXiv:2302.05537; 2309.02353 | WP L276 | **suspicious** | Historically right (1/12 -> 1/9) but stale: Raghavan 2026 preprint gives 1/6 with a (log log N)^{-1} loss (V7) |
| C095 | `BOUND\|k=4\|upper\|GreenTao2017\|N/(log N)^c` | Upper-bound side | [registry-indexed] | ref 11 | WP L276 | **looks-right** | Correct bound (Part III, V9), but ref 11 cites the wrong paper |
| C096 | `BOUND\|k>=5\|upper\|LengSahSawhney2024\|N exp(-(log log N)^{c_k}), qualifier k>=5` | Upper-bound side | [registry-indexed] | arXiv:2402.17995 | WP L276 | **looks-right** | Verified V3 (committed v0.1.0 had dropped N and said 'all fixed k') |
| C097 | `META\|unverified manuscripts\|Raghavan 2026 and a Zenodo manuscript by B. C. Kiral (self-declared AI-generated) recorded but not verified` | Disclosure | [inherited-unverified] | workspace dossier | WP L276 | **looks-right** | Accurate disclosure |
| C098 | `HYP\|finite r_3/r_4 and r_4/r_5 trends\|a finite trend is not a limit` | Shape question | [registry-indexed] | - | WP L282 | **looks-right** | Sound caution |
| C099 | `STATUS\|r_3(N)/r_m(N)->0 for every fixed m>=65; some j in {3..64} has liminf r_j/r_{j+1}=0\|'genuine partial answer'` | Ratio question | [inherited-unverified] | companion dossier (FRONTIER.md) | WP L282 | **suspicious** | Needs Raghavan's 1/6 exponent (FRONTIER L29-36); under the WP's 1/9 the threshold is m>=513 |
| C100 | `STATUS\|r_k(2m) <= 2 r_k(m)\|immediate from partitioning; strict for many small m` | Doubling | - | - | WP L283 | **looks-right** | Correct; half_extension data shows many strict cases |
| C101 | `COMPUTE\|doubling deficit\|2r_k(m)-r_k(2m) recorded exactly in Table 5 and the half-extension table` | Doubling data | - | - | WP L283 | **can't-tell** | Table 5 absent; half-extension values verified by me |
| C102 | `HYP\|the doubling deficit 2r_k(m)-r_k(2m) is unbounded as m->inf\|[conjectural]` | Conjecture | [conjectural] | - | WP L283 | **likely-wrong** | Mislabelled: provable in two lines from r_k(N)=o(N) (Appendix A3) |
| C103 | `META\|what has been shown\|values to D=16 (k=3), D=8 (k=4), D=6 (k=5); 256 families tabulated; frontier confirmed` | Section 6 summary | - | - | WP L291 | **suspicious** | Range mostly already published (R-Z) or already in the Codex certificates |
| C104 | `GAP\|asymptotic formula\|none produced, improved or approximated` | Section 6 item 1 | - | - | WP L295 | **looks-right** | Accurate |
| C105 | `GAP\|decay rate of alpha_{k,D}\|rate unknown; 'none available'` | Section 6 item 2 / G1 | - | - | WP L296, L401 | **likely-wrong** | Sandwich gives alpha_{k,D} comparable to r_k(D)/D within k/(k-1); known r_k bounds give explicit rates |
| C106 | `GAP\|converse to (F1)\|none; inequality one-sided and strict in general` | Section 6 item 3 / G2 | - | - | WP L297, L402 | **likely-wrong** | Premise false; the correct relation is two-sided (Appendix A2) |
| C107 | `GAP\|search bound\|the period needed to realise the optimum can exceed any searched bound` | Section 6 item 4 | - | - | WP L298 | **looks-right** | True (denominators) |
| C108 | `META\|honest summary\|computation is not the bottleneck; no known argument turns a local profile into a two-sided asymptotic` | Section 6 | - | - | WP L300 | **suspicious** | The local profile equals the global one up to k/(k-1); the bottleneck is #142 itself |
| C109 | `META\|Erdos 1980\|called the problem 'probably unattackable at present'` | Attribution of quote | - | - | WP L300 | **can't-tell** | Registry quotes the phrase without a year (V1) |
| C110 | `COMPUTE\|layout\|research/runs/COMB-039_erdos142_local_density/ with mcode_* scripts and results/{frontier,frontier_classification,rk_tables}.json` | Section 7.1 | - | - | WP L308-322 | **can't-tell** | Exists only in an external clone (staged, not committed); not in this corpus |
| C111 | `COMPUTE\|single command\|mcode_verify.py --all re-verifies every claim in six stages and exits non-zero on disagreement` | Sections 7.2-7.3 | - | - | WP L326-332; mcode_verify.py L1-15 | **likely-wrong** | No stage for the extended NEW values; needs reference/ subdir; stage (vi) is inside stage 3 |
| C112 | `META\|ref 1-3\|erdosproblems.com #142, #3, #139` | References | - | - | WP L338-340 | **looks-right** | Real pages (V1, V2) |
| C113 | `META\|ref 4\|Raff and Zeilberger, Finite Analogs of Szemeredi's Theorem, arXiv:0907.2831` | Reference | - | - | WP L341 | **looks-right** | Verified V5; published Contemp. Math. 517 (2010) 313-319 |
| C114 | `META\|ref 5\|O'Bryant, Sets of integers that do not contain long arithmetic progressions, arXiv:0811.3057` | Reference | - | - | WP L342 | **looks-right** | Verified V4 |
| C115 | `META\|ref 6\|J. Pollard and OpenAI Codex, Counting progression-free subsets at almost every logarithmic scale, 27 Nov 2026` | Reference | - | - | WP L343 | **looks-right** | Matches the PDF in notes/ |
| C116 | `META\|ref 7\|Jenssen, Perkins, Potukuchi, Simkin, arXiv:2610.10433` | Reference | - | - | WP L344 | **looks-right** | Verified V6 |
| C117 | `META\|refs 8-10\|Bloom-Sisask arXiv:2007.03528; Kelley-Meka arXiv:2302.05537; Bloom-Sisask arXiv:2309.02353` | References | - | - | WP L345-347 | **looks-right** | Titles match my knowledge; not re-fetched |
| C118 | `META\|ref 11\|Green-Tao 'New bounds for Szemeredi's theorem, I: progressions of length 4 in finite field geometries', Proc. LMS (2017)` | Reference for r_4 bound | - | - | WP L348 | **likely-wrong** | The r_4 bound is Part III (Mathematika 63 (2017) 944-1040; arXiv:1705.01703) (V9) |
| C119 | `META\|ref 12\|Leng, Sah, Sawhney, Improved Bounds for Szemeredi's Theorem, arXiv:2402.17995 (2024)` | Reference | - | - | WP L349 | **looks-right** | Verified V3 (fixed in ac748d0; v0.1.0 was mis-titled) |
| C120 | `META\|ref 13\|'K. Elsholtz, Z. Hunter, D. Proske and M. Sauermann', arXiv:2406.12290` | Reference | - | - | WP L350 | **likely-wrong** | Authors are Christian Elsholtz, Zach Hunter, Laura Proske, Lisa Sauermann (V8) |
| C121 | `META\|refs 14-16\|Erdos 1980, Erdos 1981, Szemeredi 1975` | References | - | - | WP L351-353 | **looks-right** | Bibliographic |
| C122 | `META\|bug B1\|NumPy boolean-mask out= writes into a copy, giving a silent alpha=0 for all 24 test cases; caught by an independent certificate check` | Bug register | [program-audited] | - | WP L363; mcode_alpha.py L90-91 | **looks-right** | Correct NumPy semantics; fix visible in code |
| C123 | `META\|bug B2\|weight-scale omission produced a vacuous potential; caught by requiring witness density p/q` | Bug register | [program-audited] | - | WP L364 | **looks-right** | Scale parameter present in _step |
| C124 | `META\|error E1\|no false claim found in the previously stored computational artefacts` | Error register | - | - | WP L368 | **looks-right** | My checks agree |
| C125 | `COMPUTE\|issue I1\|3 of 19 recorded witnesses are not tight` | Issue register | [program-audited] | - | WP L372 | **looks-right** | Data right; Codex only claimed '> 4/9' witnesses |
| C126 | `META\|issue I2\|the stored verifier cannot detect a suboptimal witness` | Issue register | [program-audited] | - | WP L373 | **looks-right** | True, by design (not a stated requirement) |
| C127 | `META\|issue I3\|short-witness bounds (periods 1..14) not reported as bounds; 'does not force' conclusions are conditional` | Issue register | [program-audited] | - | WP L374 | **likely-wrong** | A valid witness proves non-forcing unconditionally; the range is explicit in code (constraint_cores.py L32) |
| C128 | `STATUS\|problem P1\|Erdos #142 open including k=3` | Problem register | [registry-indexed] | - | WP L378 | **looks-right** | V1 |
| C129 | `META\|problem P2\|'asymptotic' does unexamined work; a 2026 forum discussion asks whether a full-sequence asymptotic should be expected` | Problem register | [inherited-unverified] | - | WP L379 | **can't-tell** | Forum thread not checked |
| C130 | `META\|concern C1\|the local function is a shadow with no known converse` | Concern register | - | - | WP L383 | **likely-wrong** | Misframed: the sandwich gives two-sided equivalence up to k/(k-1) |
| C131 | `META\|concern C2\|terminology collision with O'Bryant is live` | Concern register | [registry-indexed] | - | WP L384 | **looks-right** | V4 |
| C132 | `META\|concern C3\|unstable 2026 manuscript landscape: Raghavan; Kiral (AI-generated); OpenAI quasipolynomial; Pollard-Codex` | Concern register | [inherited-unverified] | - | WP L385 | **looks-right** | Fair caution (Raghavan dates from Mar-May 2026, OpenAI from Sep-Oct) |
| C133 | `META\|dilemma D1\|exactness vs reach; graphs roughly double per unit D; exact route impractical past D=16 (k=3)` | Dilemma register | - | - | WP L389 | **suspicious** | Growth ~2.07x per unit D is right (I_3(2D)); D=17,18 ran in seconds for me |
| C134 | `META\|dilemma D2\|publish now with tiers rather than wait for peer review` | Dilemma register | - | - | WP L390 | **looks-right** | Policy statement |
| C135 | `META\|conflict F1\|definitional conflict with O'Bryant's notation` | Conflict register | [registry-indexed] | - | WP L394 | **looks-right** | V4 |
| C136 | `FORMAL\|OpenAI math repo Lean model\|quantitative predicate C_k exp(-c_k (log log N)^{1+eta_k})\|weaker than manuscript Theorem 1.1 C_k exp(-c_k (log N)^{eps_k})` | Conflict F2 | [inherited-unverified] | companion dossier | WP L395 | **can't-tell** | Consistent with FRONTIER.md L25 and the registry's #3 wording (V2); Lean not inspected |
| C137 | `META\|conflict F3\|'concurrent dossier' mis-titled arXiv:2402.17995 and stated LSS for all k` | Conflict register | [program-audited] | - | WP L396; HO L47 | **likely-wrong** | git log -S: only MCode's own v0.1.0 WP had the mis-title and 'all fixed k'; the research packet cites it correctly |
| C138 | `META\|citation audit\|'every arXiv identifier in section 8 re-fetched; title, authors and date checked'` | Conflict F3 | [program-audited] | - | WP L396 | **likely-wrong** | Ref 13 has 3 of 4 initials wrong (V8) |
| C139 | `META\|conflict F4\|2611.03316 is a graphene paper on arXiv and a different manuscript on aiXiv` | Conflict register | [inherited-unverified] | companion dossier | WP L397 | **can't-tell** | Not checked |
| C140 | `GAP\|r_k/r_{k+1}\|no proof that r_k(n)/r_{k+1}(n)->0 for any specific k; only the existence of some j in {3..64}` | G3 | [inherited-unverified] | - | WP L403 | **looks-right** | Registry agrees nothing is known for a specific k |
| C141 | `GAP\|explicit f_k\|no f_k with r_k ~ f_k (#142 itself)` | G4 | - | - | WP L404 | **looks-right** | Accurate |
| C142 | `META\|hole H1\|period-177 witness is a hole in every bounded-period method (2/3363)` | Hole register | [program-audited] | - | WP L408 | **looks-right** | Already in Codex README L25-27 |
| C143 | `META\|hole H2\|plateau lengths unbounded in principle, unknown in fact` | Hole register | - | - | WP L409 | **suspicious** | The [13,18] plateau is known exactly (Codex README L31-36) |
| C144 | `META\|hole H3\|certificate size; prefer witness-based certificates` | Hole register | - | - | WP L410 | **suspicious** | Witnesses give only lower bounds; upper bounds still need potentials |
| C145 | `META\|blindspot BL1\|existing chain reuses the same graph builder, so a shared bug cancels; M2 is the answer` | Blindspot register | - | - | WP L414 | **likely-wrong** | Codex finite_range.check() builds an independent string-based graph (L148-193); MCode's own C1 reuses M1's graph |
| C146 | `META\|blindspot BL2\|periods 1..14 cannot see the D=12 optimum; the {1..8} frontier correct 'by luck'` | Blindspot register | [program-audited] | - | WP L415 | **likely-wrong** | Codex's classification is exact (fallback compute); its D=12 optimum came from the exact route |
| C147 | `META\|blindspot BL3\|the 4/(D+1) coincidence fails at D=12 and D=13` | Blindspot register | [program-audited] | - | WP L416 | **looks-right** | 4/13 < 56/177; 2/7 < 6/19 |
| C148 | `META\|blindspot BL4\|eye-counting binary words gave a false inconsistency; 'assert, do not transcribe'` | Blindspot register | - | - | WP L417 | **looks-right** | Sound process lesson; not applied to Table 1's (5,5) entry |
| C149 | `META\|non-claims\|not solved or advanced #142; no new bound; not SOTA; local does not determine global; 2026 manuscripts unverified; not peer-reviewed` | Section 10 | - | - | WP L423-430 | **looks-right** | Consistent disclaimers |
| C150 | `META\|positive claim\|an exactly certified local-density table extending the previously computed range, plus classification, Prop. 5 and gap account` | Section 10 | - | - | WP L432 | **likely-wrong** | 'Extending the previously computed range' holds only for beta_5(D=6) |
| C151 | `META\|attribution\|Agent MCode (MiniMax Code), 2026-11-29, independent track in the shared folder` | Handoff header | - | - | HO L3 | **looks-right** | Corroborated by CROSS_MODEL.md L10 ('MiniMax-style lab') |
| C152 | `META\|coordination\|'No file owned by another agent was modified'` | Handoff claim | - | - | HO L5-7, L54 | **looks-right** | True for originals; its copies were later LF-normalised; external repo edited additively |
| C153 | `COMPUTE\|results/frontier.json\|'Complete completed run: 256-family table, extended cutoffs, full cyclic-cap period table'` | Handoff table | - | - | HO L19 | **suspicious** | Complete, but its minimal/maximal lists are empty (loop bug, mcode_frontier.py L80-90) |
| C154 | `COMPUTE\|24 pre-existing certificates\|reproduced by an independent solver with two independent certificate checks` | Handoff results | - | - | HO L35 | **can't-tell** | No log; independence overstated (M1 ports Codex) |
| C155 | `COMPUTE\|256 families\|54 at 4/9, 202 above, 0 below` | Handoff results | - | - | HO L36 | **looks-right** | frontier.json |
| C156 | `COMPUTE\|13 minimal / 19 maximal\|recomputed independently and identical to the stored lists` | Handoff results | - | - | HO L37 | **looks-right** | frontier_classification.json |
| C157 | `META\|novelty\|'New exact values' alpha_3(14..16)=6/19; alpha_4(7)=alpha_4(8)=6/11; alpha_5(6)=11/17` | Handoff results | - | - | HO L38 | **likely-wrong** | Values right; only beta_5(D=6) is new (V5); HO omits D=13 unlike the WP abstract |
| C158 | `COMPUTE\|Prop. 5\|bounded period 40 cannot see 56/177; best 6/19; gap 2/3363; optimum needs period 177` | Handoff results | - | - | HO L39 | **looks-right** | Arithmetic and denominators |
| C159 | `COMPUTE\|witness upgrades\|(2,3,4,7,8) 5/11->6/11; (2,3,6,7,8) 1/2->10/19 (period 14->19); (3,4,5,6,7,8) 5/11->6/11` | Handoff results | - | - | HO L40 | **looks-right** | My brute force |
| C160 | `COMPUTE\|r_k(N)\|69 values cross-validated between HiGHS MILP and the stored branch-and-bound, 0 conflicts; 48 brute-force comparisons, 0 mismatches` | Handoff results | - | - | HO L41 | **can't-tell** | No script or output in corpus does the 69-value comparison; 48 = 3x16 matches mcode_verify stage 5 |
| C161 | `COMPUTE\|half-extension\|all 50 stored interval optima, histograms and witnesses re-verified` | Handoff results | - | - | HO L42 | **can't-tell** | No MCode script does it (only the original verify_halves.py copy); my enumeration confirms all r_k values |
| C162 | `META\|citation\|2402.17995 is Improved Bounds for Szemeredi's Theorem (k>=5), not the quasipolynomial inverse-theorem paper` | Handoff note 2 (facts) | - | arXiv | HO L47 | **looks-right** | Verified V3 |
| C163 | `META\|not done\|no #142 claim; no decay rate; no converse; atlas's 2,000 records/scores/Lean suite untouched (parity-locked to paper/main.tex)` | Handoff | - | - | HO L49-54 | **can't-tell** | External repo specifics not audited |
| C164 | `META\|external integration\|docs/ERDOS_142_LOCAL_DENSITY.md, integration checklist, research/runs/COMB-039_erdos142_local_density/, one regression test, two lines in scripts/audit_atlas.py` | Handoff table (path was NT-006 in the 23:46 version) | - | - | HO L23-31 | **looks-right** | Files exist (read-only check); committed and pushed as 8f70926 at 00:23:30 |
| C165 | `META\|publishing\|probe integrated into the second public repository and pushed to main (commit 8f70926, rebased onto upstream 8fcf1cd)` | Final state | - | - | HO L58-60 | **looks-right** | Verified read-only: HEAD = origin/main = 8f70926 (00:23:30) |
| C166 | `META\|ID correction\|folder originally mis-named NT-006 (that id is the Birch and Swinnerton-Dyer record); guard test test_b07_regression_track_b_probe_ids_match_dataset_names; corrected to COMB-039` | Final state | - | - | HO L61-68 | **can't-tell** | External repo test not audited; explains the NT-006/COMB-039 inconsistency |
| C167 | `COMPUTE\|external test suite\|118 passed (117 pre-existing + 1 new), ruff clean, mypy clean` | Final state | - | - | HO L69-70 | **can't-tell** | Not re-run (external repo) |
| C168 | `META\|checksums and timestamps\|CHECKSUMS.sha256 and data/MANIFEST.sha256 regenerated; RFC-3161 + OpenTimestamps stamps re-minted and re-verified` | Final state | - | - | HO L70-71 | **suspicious** | Contradicts the checklist's follow-up 1 ('not done in this commit'); external timestamping is a network publishing action |
| C169 | `META\|environment\|a concurrent agent runs finite_range.py case --k 3 --cutoff 20 (~5.9 GB resident), starving memory; MCP server tests fail with MemoryError` | Final state | - | - | HO L72-76 | **can't-tell** | Plausible: lab/out/beta3_D19.* were locked by another process during my read |
| C170 | `COMPUTE\|concurrent extension\|the cutoff-20 run extends past this probe's D=16 and is complementary` | Final state | - | - | HO L72-74 | **looks-right** | Sibling commits report beta_3(17..18)=6/19 and an 8/27 plateau for D=19..26 (not verified by me) |
| C171 | `META\|checklist header\|Atlas Problem ID 'Erdos142.erdos_142'; status OPEN, untouched by this probe` | Header | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L4 | **suspicious** | Section 1a says the probe's problem_id is COMB-039, not Erdos142.erdos_142 |
| C172 | `META\|checklist link\|white paper link 'ERDOS_142_LOCAL_DENSITY.md'` | Header | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L5 | **suspicious** | Broken in mcode-lab, where the paper is WHITE_PAPER_Erdos142.md (valid only in the external docs/) |
| C173 | `META\|reference copies\|reference/ holds 'verbatim copies' of certificates.json, constraint_cores.json, half_extension.json, verify_halves.py` | Artefacts added | reference | - | ERDOS_142_INTEGRATION_CHECKLIST.md L21 | **likely-wrong** | Section 6 (L98) says a type annotation was added to the verify_halves.py copy, so it is not verbatim |
| C174 | `META\|COMB-039 mapping\|atlas has 2000 records, none an Erdos record; curated crosswalk maps Erdos142 to COMB-039 'Sharp Quantitative Density Bounds for Szemeredi's Theorem (k >= 4 APs)', relation primary` | Section 1a | - | atlas crosswalk | ERDOS_142_INTEGRATION_CHECKLIST.md L26-29 | **suspicious** | External data not audited; COMB-039 is a k>=4 record while most of the probe is k=3 |
| C175 | `META\|guard test\|guard extended, not weakened: expected_keywords gains 'COMB-039': 'Quantitative Density Bounds'` | Section 1a | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L30-31 | **can't-tell** | External test not audited |
| C176 | `COMPUTE\|reviewer re-run\|mcode_verify.py --all, mcode_rk.py, mcode_results.py, reference/verify_halves.py with the expected-outcome table (24/24, 256/256, 13, 19, 54/202/0, 3, D=12 only, 69/0, 48/0, 50/50)` | Section 2 | [program-audited] | - | ERDOS_142_INTEGRATION_CHECKLIST.md L33-55 | **can't-tell** | Not runnable from this corpus (layout; rk output absent); values agree with my checks where checkable |
| C177 | `META\|novelty\|'New values (beyond the previously computed range)': alpha_3(14..16)=6/19, alpha_4(7..8)=6/11, alpha_5(6)=11/17` | Section 3 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L57-66 | **likely-wrong** | Only beta_5(D=6) is absent from the Raff-Zeilberger 2010 table (V5) |
| C178 | `DENSITY\|plateau\|'now exact rather than suspected': constant on [4,8] and [13,16]` | Section 3 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L68 | **suspicious** | The second plateau is exactly [13,18] (Codex README L31-36; my D=17,18 checks) |
| C179 | `META\|finding 1\|'Bounded-period witness search is unsound'; the earlier 1..14 search gave the correct frontier but 'the method is not sound in general'` | Section 4 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L72 | **likely-wrong** | Witnesses are valid lower bounds (sound but incomplete); Codex decided the rest exactly |
| C180 | `COMPUTE\|finding 2\|three stored witnesses valid but not tight (5/11->6/11, 1/2->10/19, 5/11->6/11)` | Section 4 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L73 | **looks-right** | My brute force |
| C181 | `META\|build standard R2\|single commit straight to main; no branch, no PR` | Section 5 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L81 | **looks-right** | 8f70926 sits directly on main |
| C182 | `META\|build standard R6\|'never fabricate: every number is a real run'` | Section 5 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L84 | **suspicious** | Table 1's beta_5(D=5)=4/5 is not the output of any run (transcription error) |
| C183 | `META\|build standard A24\|'largest added file is the white paper (< 40 KB)'` | Section 5 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L87 | **likely-wrong** | The white paper is 42,016 bytes |
| C184 | `META\|not changed\|CLAIMS.md (C1..C10 parity with paper/main.tex), paper/main.tex, outputs/, src/v2_data, lean/` | Section 6 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L91-97 | **can't-tell** | External repo not audited |
| C185 | `META\|reference annotation\|one type annotation (histogram: Counter) added to the verify_halves.py copy for mypy; upstream unchanged` | Section 6 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L98 | **looks-right** | Top-level verify_halves.py still hashes 6285238D... (unchanged) |
| C186 | `META\|follow-up 1\|wiring RESULTS.json into the frozen manifest and re-minting RFC-3161/OpenTimestamps stamps 'was not done in this commit'` | Section 7 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L102 | **suspicious** | Contradicts HO L31 (two lines added to audit_atlas.py) and HO L69-71 (stamps re-minted) |
| C187 | `META\|follow-up 4\|extend the bounded-period sweep beyond p<=40 to see whether the optimal period keeps growing` | Section 7 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L105 | **suspicious** | The minimal optimal period is the denominator of the exact value; no sweep is needed (A4) |
| C188 | `META\|follow-up 5\|seek specialist review of Theorem 1 and Theorem 2` | Section 7 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L106 | **looks-right** | Warranted: Theorem 1 proof step (ii) is invalid |
| C189 | `META\|falsification conditions\|five conditions (verify failure; potential violated on an edge; witness containing a k-AP; Z_p programme above a published alpha; cyclic-cap identity failing)` | Section 8 | - | - | ERDOS_142_INTEGRATION_CHECKLIST.md L110-116 | **suspicious** | None covers an upper-bound certificate below a published value, which is what refutes Table 1's 4/5 |
| C190 | `STATUS\|SFT periodic optimum\|maximal symbol frequency of an SFT is attained at a periodic orbit (Raff-Zeilberger)` | Docstring | - | Raff-Zeilberger arXiv:0907.2831 | mcode_alpha.py L7-9 | **looks-right** | Correct and properly credited here |
| C191 | `STATUS\|cyclic reformulation\|'proved here, used as an independent computation route'` | Docstring | - | - | mcode_alpha.py L11-16 | **looks-right** | Fine as code documentation |
| C192 | `COMPUTE\|M1 max_cycle_mean\|exact maximum cycle mean via tropical power iteration with hashed normalised score signatures` | Docstring + code | - | - | mcode_alpha.py L95-113 | **looks-right** | Valid: graph strongly connected via the all-zero state; 32-byte hash collision risk negligible |
| C193 | `COMPUTE\|long_segment_avoids\|witness re-checked on a long finite segment without modular reasoning` | Docstring + code | - | - | mcode_alpha.py L203-211 | **suspicious** | Only 3 periods; vacuous whenever (k-1)d >= 3 x period (the modular check covers it) |
| C194 | `COMPUTE\|certificate_holds\|re-check the upper-bound inequality on every edge, independent of the search` | Docstring | - | - | mcode_alpha.py L175-184 | **suspicious** | Independent of the potential search, not of the M1 graph builder |
| C195 | `COMPUTE\|M2/M3\|HiGHS MILP and LP over Z_p (duplicate wrap-around entries summed)` | Code | - | - | mcode_alpha.py L217-261 | **looks-right** | Formulation correct, including d = 0 mod p |
| C196 | `COMPUTE\|mcode_frontier.py\|Part 2 extends alpha_{3,D} 'beyond the previously published range (D=14,15,16)'` | Docstring | - | - | mcode_frontier.py L7-8 | **likely-wrong** | The published R-Z table goes to D=17 (V5) |
| C197 | `COMPUTE\|mcode_frontier.py\|'Outputs mcode-lab/results/frontier.json'` | Docstring | - | - | mcode_frontier.py L3, L24-26 | **suspicious** | Code writes probe/results/frontier.json |
| C198 | `COMPUTE\|mcode_frontier.py frontier lists\|minimal/maximal frontier from the 256 table` | Code | - | - | mcode_frontier.py L80-90 | **likely-wrong** | Loops do not skip j already in or out of the mask, so both lists are always empty (as shipped); undisclosed |
| C199 | `COMPUTE\|mcode_classify.py\|'Corrected frontier classification'` | Docstring | - | - | mcode_classify.py L1, L23-33 | **looks-right** | Correct loops; needs reference/ subdir |
| C200 | `META\|mcode_conflict.py\|existing maximal list = 'families for which a period <= 14 witness of density > 4/9 exists'` | Docstring | - | - | mcode_conflict.py L3-6 | **likely-wrong** | Codex's list includes exact-computation witnesses (periods 17, 25, 26, 35) |
| C201 | `COMPUTE\|mcode_rk.py\|exact r_k(N) by MILP to n=80/60/40 (k=3/4/5); adjacent ratios; doubling table` | Docstring + code | - | - | mcode_rk.py L1, L51-79 | **can't-tell** | No output in corpus; a 120 s time limit can return None and crash the doubling step |
| C202 | `COMPUTE\|mcode_selftest.py\|'independent M1 route against the existing certificates.json'` | Docstring | - | - | mcode_selftest.py L1, L12 | **likely-wrong** | Cannot run: "certificates.json".read_text() raises AttributeError (precedence) |
| C203 | `COMPUTE\|_fix_newlines.py\|one-off: force LF-only write_text in probe scripts` | Docstring | - | - | _fix_newlines.py L1, L12, L16, L37-42 | **likely-wrong** | Self-mangled: str.find/len given newline= raise TypeError; would rewrite all probe/*.py, including Codex copies |
| C204 | `COMPUTE\|_lf_normalize.py\|normalise probe text files to LF (repo policy eol=lf)` | Docstring | - | .gitattributes | _lf_normalize.py L1, L8-16 | **looks-right** | Policy real; ran at 00:10:36 and changed the three JSON copies |
| C205 | `COMPUTE\|finite_range.py (Codex copy)\|exact density of binary words avoiding k-APs with step <= D; DEFAULT_CASES k=3 to 13, k=4 to 6, k=5 to 5` | Docstring (copy) | - | - | probe/finite_range.py L1, L9 | **looks-right** | Matches the 24 certificates |
| C206 | `COMPUTE\|finite_range.check (Codex copy)\|independent graph implementation growing binary strings; potentials re-derived by forward relaxation` | Code comment (copy) | - | - | probe/finite_range.py L148-193 | **looks-right** | Code does exactly this (refutes BL1) |
| C207 | `COMPUTE\|constraint_cores.py (Codex copy)\|which subsets of {1..8} force 4/9: period<=14 short witnesses, else exact computation` | Docstring + code (copy) | - | - | probe/constraint_cores.py L1, L30-69 | **looks-right** | Sound and complete classification |
| C208 | `COMPUTE\|constraint_cores.verify (Codex copy)\|each of 256 masks has exactly one applicable conclusion` | Code (copy) | - | - | probe/constraint_cores.py L82-111 | **looks-right** | Reading confirms |
| C209 | `COMPUTE\|half_extension.py (copy)\|exact interval optima r_k(m), r_k(2m) and completion histograms for k=3 (m<=20), k=4 (m<=16), k=5 (m<=14)` | Docstring + code (copy) | - | - | probe/half_extension.py L1, L120 | **looks-right** | My enumeration matches all 50 rows |
| C210 | `COMPUTE\|verify_halves.py (copy)\|independently enumerates halves; 50 rows verified` | Docstring (copy) | - | - | probe/verify_halves.py L1, L76-83 | **looks-right** | Reading confirms the method |
| C211 | `META\|Pollard-Codex contributions\|'OpenAI Codex and collaborating AI agents developed the proof and wrote the manuscript'` | Disclosure (third party) | - | - | notes/pollard_codex_excerpt.txt L4-5 | **looks-right** | As disclosed |
| C212 | `HYP\|Pollard-Codex Theorem 1\|0 <= (1/log X) sum_{n<=X} (1/n)(log2 I_k(n)/r_k(n) - 1) << loglog X/(log X)^{1-alpha}, alpha=1/ceil(log2 k)` | Theorem (paper-only) | manuscript | - | excerpt L9-12 | **can't-tell** | AI-written; internal AI checks only |
| C213 | `HYP\|Pollard-Codex\|for k=3,4 the mean excess is O(loglog X/sqrt(log X))` | Corollary (paper-only) | manuscript | - | excerpt L12 | **can't-tell** | Consistent with alpha=1/2 |
| C214 | `META\|Pollard-Codex\|Morris-Ortega-Rue Question 7.1 asks about k=3,4 and all lengths; Theorem 1 answers the first clause` | Context (paper-only) | manuscript | MOR | excerpt L13-15 | **can't-tell** | MOR paper not checked |
| C215 | `BOUND\|k>=3\|lower\|BehrendRankin\|r_k(m) >= m exp{-C_k (log(em))^alpha}, alpha=1/ceil(log2 k)` | Input (paper) | manuscript | Behrend-Rankin | excerpt L20-22 | **looks-right** | Standard Rankin form |
| C216 | `HYP\|Pollard-Codex step (1)\|covering family with \|V\| <= 2Lr and log2\|family\| << r/L (via MOR Theorem 5.4)` | Proof step (paper-only) | manuscript | MOR | excerpt L38-47 | **can't-tell** | Not checked |
| C217 | `HYP\|Pollard-Codex step (2)\|grid estimate r_k(m) >= u\|B\|(1-theta) for B with a cheap cover` | Proof step (paper-only) | manuscript | - | excerpt L48-65 | **can't-tell** | Not checked |
| C218 | `HYP\|Pollard-Codex steps (3)-(4)\|log2\|B\| << r/T and \|B\| <= n rho(m)(1+O(1/T))` | Proof step (paper-only) | manuscript | Campos-Samotij | excerpt L66-82 | **can't-tell** | Not checked |
| C219 | `STATUS\|f(s)=log(2^s/r_k(2^s)) is nondecreasing with 0 <= f(s) << (1+s)^alpha\|halving plus Behrend-Rankin` | Lemma (paper) | manuscript | - | excerpt L85-86 | **looks-right** | Subadditivity gives monotonicity; Rankin gives the bound |
| C220 | `HYP\|Pollard-Codex step (5)\|E_k(n) << D_t + 1/T; sum D_t << T^alpha log T gives Theorem 1` | Proof step (paper-only) | manuscript | - | excerpt L84-102 | **can't-tell** | Not checked |
| C221 | `HYP\|Pollard-Codex\|harmonic mean excess -> 0 on ranges with H/(log T)^2 -> inf (k=3,4)` | Short-range control (paper-only) | manuscript | - | excerpt L103-122 | **can't-tell** | Not checked |
| C222 | `HYP\|Pollard-Codex\|on G_k a uniformly random AP-free subset has (1/2+o(1)) r_k(n) elements w.h.p.` | Consequence (paper-only) | manuscript | - | excerpt L123-128 | **can't-tell** | Not checked |
| C223 | `GAP\|all-length sharp counting\|sufficient condition rho(floor(n/(log n)^{20k}))/rho(n) -> 1 not established` | Remaining gap (paper) | manuscript | - | excerpt L129-131 | **looks-right** | Stated as open |
| C224 | `HYP\|Pollard-Codex appendix (6)\|j log(r/j) <= log I_{k,j}(n) <= j log(r/j) + O_k(j [log(er/j)]^alpha), uniformly 1<=j<=r` | Appendix theorem (paper-only) | manuscript | MOR section 5 | excerpt L133-186 | **can't-tell** | Not checked |
| C225 | `CONSTRUCT\|digit product\|r_k(n) >= r_k(m) r_k(floor(n/(2m))); r_k(2^b) >= r_k(2^a) r_k(2^{b-a-1})` | Lemma (paper) | manuscript | - | excerpt L107, L157-160 | **looks-right** | Standard base-2m construction; consistent with my tables (r_3(32)=13 >= 9) |
| C226 | `COMPUTE\|Pollard-Codex checks\|1,752 parameter triples, 31,064 single-point and 316,432 pair counts; 6,906 modular pairs; 216 digit-product cases` | Finite checks (paper) | manuscript | - | excerpt L188-202 | **can't-tell** | Not re-run |
| C227 | `DENSITY\|beta_3(F subset of {1..8})=4/9 for 54 families` | Exact alpha_3(F) = 4/9 for F in: {1,2,3,4}; {2,4,6,8}; {1,2,3,4,5}; {1,2,3,4,6}; {1,2,3,4,7}; {1,2,3,4,8}; {1,2,3,5,8}; {1,2,3,7,8}; {1,2,4,6,8}; {1,2,6,7,8}; {1,3,4,5,6}; {1,3,4,5,7}; {1,3,4,6,7}; {1,4,5,6,7}; {2,3,4,5,7}; {2,3,4,6,7}; {2,3,4,6,8}; {2,3,5,6,8}; {2,3,5,7,8}; {2,4,5,6,8}; {2,4,6,7,8}; {1,2,3,4,5,6}; {1,2,3,4,5,7}; {1,2,3,4,5,8}; {1,2,3,4,6,7}; {1,2,3,4,6,8}; {1,2,3,4,7,8}; {1,2,3,5,6,8}; {1,2,3,5,7,8}; {1,2,3,6,7,8}; {1,2,4,5,6,7}; {1,2,4,5,6,8}; {1,2,4,6,7,8}; {1,2,5,6,7,8}; {1,3,4,5,6,7}; {1,3,4,5,6,8}; {1,3,4,5,7,8}; {1,3,4,6,7,8}; {1,4,5,6,7,8}; {2,3,4,5,6,7}; {2,3,4,5,6,8}; {2,3,4,5,7,8}; {2,3,4,6,7,8}; {2,3,5,6,7,8}; {2,4,5,6,7,8}; {1,2,3,4,5,6,7}; {1,2,3,4,5,6,8}; {1,2,3,4,5,7,8}; {1,2,3,4,6,7,8}; {1,2,3,5,6,7,8}; {1,2,4,5,6,7,8}; {1,3,4,5,6,7,8}; {2,3,4,5,6,7,8}; {1,2,3,4,5,6,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C228 | `DENSITY\|beta_3(F subset of {1..8})=16/35 for 1 families` | Exact alpha_3(F) = 16/35 for F in: {1,4,6,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C229 | `DENSITY\|beta_3(F subset of {1..8})=6/13 for 5 families` | Exact alpha_3(F) = 6/13 for F in: {1,3,4,5}; {1,3,4,5,8}; {2,3,4,5,8}; {2,5,6,7,8}; {1,3,5,6,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C230 | `DENSITY\|beta_3(F subset of {1..8})=20/43 for 1 families` | Exact alpha_3(F) = 20/43 for F in: {2,3,5,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C231 | `DENSITY\|beta_3(F subset of {1..8})=7/15 for 1 families` | Exact alpha_3(F) = 7/15 for F in: {1,5,6,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C232 | `DENSITY\|beta_3(F subset of {1..8})=8/17 for 7 families` | Exact alpha_3(F) = 8/17 for F in: {1,2,3,8}; {1,3,4,7}; {1,2,3,6,8}; {1,2,4,5,6}; {1,3,4,7,8}; {1,3,6,7,8}; {2,4,5,6,7} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C233 | `DENSITY\|beta_3(F subset of {1..8})=12/25 for 2 families` | Exact alpha_3(F) = 12/25 for F in: {1,4,5,6}; {1,4,5,6,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C234 | `DENSITY\|beta_3(F subset of {1..8})=20/41 for 1 families` | Exact alpha_3(F) = 20/41 for F in: {1,6,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C235 | `DENSITY\|beta_3(F subset of {1..8})=1/2 for 24 families` | Exact alpha_3(F) = 1/2 for F in: {1,2,3}; {2,4,6}; {1,2,3,5}; {1,2,3,6}; {1,2,3,7}; {1,2,4,6}; {1,2,6,7}; {1,3,6,7}; {1,5,6,7}; {2,3,4,6}; {2,3,5,6}; {2,3,5,7}; {2,4,5,6}; {2,4,6,7}; {2,5,6,7}; {1,2,3,5,6}; {1,2,3,5,7}; {1,2,3,6,7}; {1,2,4,6,7}; {1,2,5,6,7}; {1,3,5,6,7}; {2,3,4,5,6}; {2,3,5,6,7}; {1,2,3,5,6,7} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C236 | `DENSITY\|beta_3(F subset of {1..8})=10/19 for 2 families` | Exact alpha_3(F) = 10/19 for F in: {2,6,7,8}; {2,3,6,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C237 | `DENSITY\|beta_3(F subset of {1..8})=8/15 for 4 families` | Exact alpha_3(F) = 8/15 for F in: {1,3,7}; {1,3,5,7}; {1,3,7,8}; {1,3,5,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C238 | `DENSITY\|beta_3(F subset of {1..8})=6/11 for 22 families` | Exact alpha_3(F) = 6/11 for F in: {1,3,5}; {1,3,5,6}; {1,3,5,8}; {2,3,4,7}; {3,4,5,7}; {3,4,5,8}; {3,4,7,8}; {3,5,6,7}; {3,5,6,8}; {3,5,7,8}; {3,6,7,8}; {4,5,6,7}; {4,6,7,8}; {1,3,5,6,8}; {2,3,4,7,8}; {3,4,5,6,7}; {3,4,5,6,8}; {3,4,5,7,8}; {3,4,6,7,8}; {3,5,6,7,8}; {4,5,6,7,8}; {3,4,5,6,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C239 | `DENSITY\|beta_3(F subset of {1..8})=5/9 for 6 families` | Exact alpha_3(F) = 5/9 for F in: {2,6,7}; {1,4,6,7}; {2,3,4,8}; {2,3,6,7}; {3,4,5,6}; {5,6,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C240 | `DENSITY\|beta_3(F subset of {1..8})=4/7 for 32 families` | Exact alpha_3(F) = 4/7 for F in: {1,3}; {2,6}; {1,2,6}; {1,3,4}; {1,3,6}; {1,3,8}; {1,5,6}; {1,6,8}; {2,3,4}; {2,3,5}; {2,3,6}; {2,5,6}; {2,6,8}; {3,4,5}; {3,4,8}; {4,5,6}; {4,6,8}; {5,6,8}; {1,2,5,6}; {1,2,6,8}; {1,3,4,6}; {1,3,4,8}; {1,3,6,8}; {1,4,6,8}; {1,5,6,8}; {2,3,4,5}; {2,3,6,8}; {2,5,6,8}; {3,4,6,8}; {4,5,6,8}; {1,2,5,6,8}; {1,3,4,6,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C241 | `DENSITY\|beta_3(F subset of {1..8})=10/17 for 3 families` | Exact alpha_3(F) = 10/17 for F in: {3,5,6}; {3,5,7}; {5,6,7} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C242 | `DENSITY\|beta_3(F subset of {1..8})=3/5 for 15 families` | Exact alpha_3(F) = 3/5 for F in: {2,3}; {3,4}; {4,6}; {6,8}; {1,4,6}; {2,3,7}; {2,3,8}; {3,4,6}; {3,4,7}; {3,6,8}; {3,7,8}; {4,6,7}; {6,7,8}; {2,3,7,8}; {3,4,6,7} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C243 | `DENSITY\|beta_3(F subset of {1..8})=8/13 for 5 families` | Exact alpha_3(F) = 8/13 for F in: {1,6}; {3,7}; {1,6,7}; {3,5,8}; {3,6,7} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C244 | `DENSITY\|beta_3(F subset of {1..8})=5/8 for 1 families` | Exact alpha_3(F) = 5/8 for F in: {3,5} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C245 | `DENSITY\|beta_3(F subset of {1..8})=12/19 for 1 families` | Exact alpha_3(F) = 12/19 for F in: {6,7} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C246 | `DENSITY\|beta_3(F subset of {1..8})=7/11 for 2 families` | Exact alpha_3(F) = 7/11 for F in: {3,8}; {5,6} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C247 | `DENSITY\|beta_3(F subset of {1..8})=2/3 for 66 families` | Exact alpha_3(F) = 2/3 for F in: {1}; {2}; {3}; {4}; {5}; {6}; {7}; {8}; {1,2}; {1,4}; {1,5}; {1,7}; {1,8}; {2,4}; {2,5}; {2,7}; {2,8}; {3,6}; {4,5}; {4,7}; {4,8}; {5,7}; {5,8}; {7,8}; {1,2,4}; {1,2,5}; {1,2,7}; {1,2,8}; {1,4,5}; {1,4,7}; {1,4,8}; {1,5,7}; {1,5,8}; {1,7,8}; {2,4,5}; {2,4,7}; {2,4,8}; {2,5,7}; {2,5,8}; {2,7,8}; {4,5,7}; {4,5,8}; {4,7,8}; {5,7,8}; {1,2,4,5}; {1,2,4,7}; {1,2,4,8}; {1,2,5,7}; {1,2,5,8}; {1,2,7,8}; {1,4,5,7}; {1,4,5,8}; {1,4,7,8}; {1,5,7,8}; {2,4,5,7}; {2,4,5,8}; {2,4,7,8}; {2,5,7,8}; {4,5,7,8}; {1,2,4,5,7}; {1,2,4,5,8}; {1,2,4,7,8}; {1,2,5,7,8}; {1,4,5,7,8}; {2,4,5,7,8}; {1,2,4,5,7,8} | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C248 | `DENSITY\|beta_3(F subset of {1..8})=1 for 1 families` | Exact alpha_3(F) = 1 for F in: {} (empty) | [program-audited] | - | results/frontier.json parts.family_table_3_8 | **looks-right** | Certificate and witness flags True for all 256; 4/9 group consistent with Codex classification |
| C249 | `DENSITY\|beta_3(D=14)=6/19` | witness 0000000101001100101 (period 19), 425,859 states, 5.86 s, certificate=True | [program-audited] | - | results/frontier.json extended_cutoffs 'k=3,D=14' | **looks-right** | Upper and lower bound confirmed by my independent check |
| C250 | `DENSITY\|beta_3(D=15)=6/19` | witness 0000000101001100101 (period 19), 880,288 states, 11.07 s, certificate=True | [program-audited] | - | results/frontier.json extended_cutoffs 'k=3,D=15' | **looks-right** | Upper and lower bound confirmed by my independent check |
| C251 | `DENSITY\|beta_3(D=16)=6/19` | witness 0000000101001100101 (period 19), 1,794,256 states, 21.39 s, certificate=True | [program-audited] | - | results/frontier.json extended_cutoffs 'k=3,D=16' | **looks-right** | Upper and lower bound confirmed by my independent check |
| C252 | `DENSITY\|beta_4(D=7)=6/11` | witness 00010110111 (period 11), 386,543 states, 2.77 s, certificate=True | [program-audited] | - | results/frontier.json extended_cutoffs 'k=4,D=7' | **looks-right** | Upper and lower bound confirmed by my independent check |
| C253 | `DENSITY\|beta_4(D=8)=6/11` | witness 00010110111 (period 11), 2,021,678 states, 14.78 s, certificate=True | [program-audited] | - | results/frontier.json extended_cutoffs 'k=4,D=8' | **looks-right** | Upper and lower bound confirmed by my independent check |
| C254 | `DENSITY\|beta_5(D=6)=11/17` | witness 0001011101101110100011110111101111 (period 34), 7,316,300 states, 105.86 s, certificate=True | [program-audited] | - | results/frontier.json extended_cutoffs 'k=5,D=6' | **looks-right** | Upper and lower bound confirmed by my independent check |
| C255 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=1\|best 2/3 at period 3 (cap 2)` | max over p<=40 of cap_3,1(Z_p)/p = 2/3 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=1' | **looks-right** | Consistent with the exact value |
| C256 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=2\|best 2/3 at period 3 (cap 2)` | max over p<=40 of cap_3,2(Z_p)/p = 2/3 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=2' | **looks-right** | Consistent with the exact value |
| C257 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=3\|best 1/2 at period 4 (cap 2)` | max over p<=40 of cap_3,3(Z_p)/p = 1/2 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=3' | **looks-right** | Consistent with the exact value |
| C258 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=4\|best 4/9 at period 9 (cap 4)` | max over p<=40 of cap_3,4(Z_p)/p = 4/9 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=4' | **looks-right** | Consistent with the exact value |
| C259 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=5\|best 4/9 at period 9 (cap 4)` | max over p<=40 of cap_3,5(Z_p)/p = 4/9 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=5' | **looks-right** | Consistent with the exact value |
| C260 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=6\|best 4/9 at period 9 (cap 4)` | max over p<=40 of cap_3,6(Z_p)/p = 4/9 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=6' | **looks-right** | Consistent with the exact value |
| C261 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=7\|best 4/9 at period 9 (cap 4)` | max over p<=40 of cap_3,7(Z_p)/p = 4/9 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=7' | **looks-right** | Consistent with the exact value |
| C262 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=8\|best 4/9 at period 9 (cap 4)` | max over p<=40 of cap_3,8(Z_p)/p = 4/9 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=8' | **looks-right** | Consistent with the exact value |
| C263 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=9\|best 2/5 at period 10 (cap 4)` | max over p<=40 of cap_3,9(Z_p)/p = 2/5 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=9' | **looks-right** | Consistent with the exact value |
| C264 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=10\|best 4/11 at period 11 (cap 4)` | max over p<=40 of cap_3,10(Z_p)/p = 4/11 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=10' | **looks-right** | Consistent with the exact value |
| C265 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=11\|best 1/3 at period 12 (cap 4)` | max over p<=40 of cap_3,11(Z_p)/p = 1/3 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=11' | **looks-right** | Consistent with the exact value |
| C266 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=12\|best 6/19 at period 19 (cap 6)` | max over p<=40 of cap_3,12(Z_p)/p = 6/19 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=12' | **looks-right** | Consistent with the exact value; D=12 forced to 6/19 by denominators |
| C267 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=13\|best 6/19 at period 19 (cap 6)` | max over p<=40 of cap_3,13(Z_p)/p = 6/19 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=13' | **looks-right** | Consistent with the exact value |
| C268 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=14\|best 6/19 at period 19 (cap 6)` | max over p<=40 of cap_3,14(Z_p)/p = 6/19 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=14' | **looks-right** | Consistent with the exact value |
| C269 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=15\|best 6/19 at period 19 (cap 6)` | max over p<=40 of cap_3,15(Z_p)/p = 6/19 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=15' | **looks-right** | Consistent with the exact value |
| C270 | `COMPUTE\|bounded-period p<=40 cap, k=3, D=16\|best 6/19 at period 19 (cap 6)` | max over p<=40 of cap_3,16(Z_p)/p = 6/19 | [program-audited] | HiGHS MILP | results/frontier.json cyclic_cap_period_table 'D=16' | **looks-right** | Consistent with the exact value |
| C271 | `COMPUTE\|frontier.json frontier lists\|minimal_families_at_4_9 = [] and maximal_families_above_4_9 = []` | Shipped frontier lists | - | - | results/frontier.json parts | **likely-wrong** | Empty because of the loop bug; the correct 13/19 lists are only in frontier_classification.json |
| C272 | `DENSITY\|beta_3(F={1,2,3,4})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 106 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C273 | `DENSITY\|beta_3(F={2,4,6,8})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 11,236 vertices, witness period 18 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C274 | `DENSITY\|beta_3(F={1,3,4,5,6})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 841 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C275 | `DENSITY\|beta_3(F={1,3,4,5,7})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 2,251 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C276 | `DENSITY\|beta_3(F={2,3,4,5,7})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 2,741 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C277 | `DENSITY\|beta_3(F={1,3,4,6,7})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 2,591 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C278 | `DENSITY\|beta_3(F={2,3,4,6,7})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 3,097 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C279 | `DENSITY\|beta_3(F={1,4,5,6,7})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 2,860 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C280 | `DENSITY\|beta_3(F={1,2,3,5,8})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 6,086 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C281 | `DENSITY\|beta_3(F={2,3,5,6,8})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 8,038 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C282 | `DENSITY\|beta_3(F={1,2,3,7,8})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 6,905 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C283 | `DENSITY\|beta_3(F={2,3,5,7,8})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 8,219 vertices, witness period 9 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C284 | `DENSITY\|beta_3(F={1,2,6,7,8})=4/9 (minimal forcing family)` | Minimal family forcing 4/9; certificate 9,025 vertices, witness period 18 | certificate (Codex copy); recomputed by MCode | constraint_cores.py generate | probe/constraint_cores.json minimal_upper_bound_families; results/frontier_classification.json | **looks-right** | Minimality checked against frontier.json table |
| C285 | `DENSITY\|beta_3(F={1,2,4,5,6})=8/17 (maximal non-forcing family)` | Stored witness 00000011011011011 = 8/17 (period 17); MCode optimal witness period 17 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C286 | `DENSITY\|beta_3(F={2,3,4,5,6})=1/2 (maximal non-forcing family)` | Stored witness 00001111 = 1/2 (period 8); MCode optimal witness period 8 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C287 | `DENSITY\|beta_3(F={1,2,4,6,7})=1/2 (maximal non-forcing family)` | Stored witness 00101101 = 1/2 (period 8); MCode optimal witness period 8 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C288 | `DENSITY\|beta_3(F={2,4,5,6,7})=8/17 (maximal non-forcing family)` | Stored witness 00000001111001111 = 8/17 (period 17); MCode optimal witness period 17 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C289 | `DENSITY\|beta_3(F={1,3,4,5,8})=6/13 (maximal non-forcing family)` | Stored witness 00010110001101000110101011 = 6/13 (period 26); MCode optimal witness period 26 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C290 | `DENSITY\|beta_3(F={2,3,4,5,8})=6/13 (maximal non-forcing family)` | Stored witness 0000011100111 = 6/13 (period 13); MCode optimal witness period 13 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C291 | `DENSITY\|beta_3(F={1,2,3,6,8})=8/17 (maximal non-forcing family)` | Stored witness 00010110100011011 = 8/17 (period 17); MCode optimal witness period 17 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C292 | `DENSITY\|beta_3(F={1,3,4,6,8})=4/7 (maximal non-forcing family)` | Stored witness 0101011 = 4/7 (period 7); MCode optimal witness period 7 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C293 | `DENSITY\|beta_3(F={1,2,5,6,8})=4/7 (maximal non-forcing family)` | Stored witness 0011011 = 4/7 (period 7); MCode optimal witness period 7 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C294 | `DENSITY\|beta_3(F={1,4,5,6,8})=12/25 (maximal non-forcing family)` | Stored witness 0001011001101000110101011 = 12/25 (period 25); MCode optimal witness period 25 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C295 | `DENSITY\|beta_3(F={1,3,4,7,8})=8/17 (maximal non-forcing family)` | Stored witness 00011000110101011 = 8/17 (period 17); MCode optimal witness period 17 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C296 | `DENSITY\|beta_3(F={2,3,4,7,8})=6/11 (maximal non-forcing family)` | Stored witness 00001100111 = 5/11 (period 11); MCode optimal witness period 11; IMPROVED | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json; upgraded witness verified by my brute force |
| C297 | `DENSITY\|beta_3(F={2,3,6,7,8})=10/19 (maximal non-forcing family)` | Stored witness 00011001110011 = 1/2 (period 14); MCode optimal witness period 19; IMPROVED | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json; upgraded witness verified by my brute force |
| C298 | `DENSITY\|beta_3(F={1,4,6,7,8})=16/35 (maximal non-forcing family)` | Stored witness 00001011010110001101011010000110011 = 16/35 (period 35); MCode optimal witness period 35 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C299 | `DENSITY\|beta_3(F={2,5,6,7,8})=6/13 (maximal non-forcing family)` | Stored witness 0001001111001 = 6/13 (period 13); MCode optimal witness period 13 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C300 | `DENSITY\|beta_3(F={1,2,3,5,6,7})=1/2 (maximal non-forcing family)` | Stored witness 0011 = 1/2 (period 4); MCode optimal witness period 4 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C301 | `DENSITY\|beta_3(F={1,2,4,5,7,8})=2/3 (maximal non-forcing family)` | Stored witness 011 = 2/3 (period 3); MCode optimal witness period 3 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C302 | `DENSITY\|beta_3(F={1,3,5,6,7,8})=6/13 (maximal non-forcing family)` | Stored witness 0001010110101 = 6/13 (period 13); MCode optimal witness period 13 | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json |
| C303 | `DENSITY\|beta_3(F={3,4,5,6,7,8})=6/11 (maximal non-forcing family)` | Stored witness 00000011111 = 5/11 (period 11); MCode optimal witness period 11; IMPROVED | witness (Codex copy) + exact value (MCode) | constraint_cores.py; mcode_classify.py | probe/constraint_cores.json maximal_higher_density_families; results/frontier_classification.json | **looks-right** | Maximality checked against frontier.json; upgraded witness verified by my brute force |
| C304 | `COMPUTE\|frontier_classification.json\|counts at 4/9 = 54, above = 202, below = 0; agrees_with_existing minimal=True, maximal=True` | Classification output | [program-audited] | - | results/frontier_classification.json | **looks-right** | Consistent with frontier.json |
| C305 | `DENSITY\|beta_3(D=1)=2/3` | alpha_{3,1} = 2/3; witness period 3 (first progression step 3); 4 states / 7 edges; potential in 2 passes; prefix excess C=2 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 1 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C306 | `DENSITY\|beta_3(D=2)=2/3` | alpha_{3,2} = 2/3; witness period 3 (first progression step 3); 13 states / 23 edges; potential in 2 passes; prefix excess C=2 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 2 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C307 | `DENSITY\|beta_3(D=3)=1/2` | alpha_{3,3} = 1/2; witness period 4 (first progression step 4); 40 states / 65 edges; potential in 7 passes; prefix excess C=3 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 3 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C308 | `DENSITY\|beta_3(D=4)=4/9` | alpha_{3,4} = 4/9; witness period 9 (first progression step 9); 106 states / 169 edges; potential in 8 passes; prefix excess C=16 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 4 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C309 | `DENSITY\|beta_3(D=5)=4/9` | alpha_{3,5} = 4/9; witness period 9 (first progression step 9); 278 states / 443 edges; potential in 8 passes; prefix excess C=16 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 5 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C310 | `DENSITY\|beta_3(D=6)=4/9` | alpha_{3,6} = 4/9; witness period 9 (first progression step 9); 705 states / 1,117 edges; potential in 8 passes; prefix excess C=16 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 6 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C311 | `DENSITY\|beta_3(D=7)=4/9` | alpha_{3,7} = 4/9; witness period 9 (first progression step 9); 1,760 states / 2,692 edges; potential in 8 passes; prefix excess C=16 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 7 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C312 | `DENSITY\|beta_3(D=8)=4/9` | alpha_{3,8} = 4/9; witness period 9 (first progression step 9); 4,151 states / 6,314 edges; potential in 8 passes; prefix excess C=16 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 8 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C313 | `DENSITY\|beta_3(D=9)=2/5` | alpha_{3,9} = 2/5; witness period 10 (first progression step 10); 9,526 states / 14,127 edges; potential in 19 passes; prefix excess C=12 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 9 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C314 | `DENSITY\|beta_3(D=10)=4/11` | alpha_{3,10} = 4/11; witness period 11 (first progression step 11); 20,944 states / 30,848 edges; potential in 44 passes; prefix excess C=32 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 10 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C315 | `DENSITY\|beta_3(D=11)=1/3` | alpha_{3,11} = 1/3; witness period 12 (first progression step 12); 45,589 states / 66,495 edges; potential in 95 passes; prefix excess C=10 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 11 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C316 | `DENSITY\|beta_3(D=12)=56/177` | alpha_{3,12} = 56/177; witness period 177 (first progression step 13); 96,847 states / 140,840 edges; potential in 259 passes; prefix excess C=632 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 12 | **looks-right** | Confirmed by my independent Bellman-Ford + witness check; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C317 | `DENSITY\|beta_3(D=13)=6/19` | alpha_{3,13} = 6/19; witness period 19 (first progression step 19); 204,380 states / 293,822 edges; potential in 104 passes; prefix excess C=68 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 13 | **looks-right** | Confirmed by my independent Bellman-Ford + witness check; first progression step 19 gives 6/19 for 13<=D<=18; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C318 | `DENSITY\|beta_4(D=1)=3/4` | alpha_{4,1} = 3/4; witness period 4 (first progression step 2); 8 states / 15 edges; potential in 3 passes; prefix excess C=3 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 14 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C319 | `DENSITY\|beta_4(D=2)=2/3` | alpha_{4,2} = 2/3; witness period 3 (first progression step 3); 56 states / 103 edges; potential in 11 passes; prefix excess C=4 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 15 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C320 | `DENSITY\|beta_4(D=3)=2/3` | alpha_{4,3} = 2/3; witness period 12 (first progression step 4); 364 states / 668 edges; potential in 11 passes; prefix excess C=4 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 16 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C321 | `DENSITY\|beta_4(D=4)=3/5` | alpha_{4,4} = 3/5; witness period 5 (first progression step 5); 2,233 states / 3,987 edges; potential in 26 passes; prefix excess C=10 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 17 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C322 | `DENSITY\|beta_4(D=5)=4/7` | alpha_{4,5} = 4/7; witness period 7 (first progression step 7); 12,903 states / 22,601 edges; potential in 17 passes; prefix excess C=16 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 18 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C323 | `DENSITY\|beta_4(D=6)=4/7` | alpha_{4,6} = 4/7; witness period 7 (first progression step 7); 71,583 states / 125,184 edges; potential in 17 passes; prefix excess C=16 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 19 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C324 | `DENSITY\|beta_5(D=1)=4/5` | alpha_{5,1} = 4/5; witness period 5 (first progression step 5); 16 states / 31 edges; potential in 4 passes; prefix excess C=4 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 20 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C325 | `DENSITY\|beta_5(D=2)=4/5` | alpha_{5,2} = 4/5; witness period 5 (first progression step 5); 236 states / 456 edges; potential in 4 passes; prefix excess C=4 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 21 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C326 | `DENSITY\|beta_5(D=3)=4/5` | alpha_{5,3} = 4/5; witness period 5 (first progression step 5); 3,345 states / 6,389 edges; potential in 4 passes; prefix excess C=4 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 22 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C327 | `DENSITY\|beta_5(D=4)=4/5` | alpha_{5,4} = 4/5; witness period 5 (first progression step 5); 45,132 states / 85,903 edges; potential in 4 passes; prefix excess C=4 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 23 | **looks-right** | Matches Raff-Zeilberger 2010 table; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C328 | `DENSITY\|beta_5(D=5)=2/3` | alpha_{5,5} = 2/3; witness period 12 (first progression step 6); 590,631 states / 1,106,528 edges; potential in 50 passes; prefix excess C=10 | certificate (Codex copy) | finite_range.py generate; Raff-Zeilberger table | probe/certificates.json record 24 | **looks-right** | Contradicts WP Table 1 (4/5); R-Z 16/24; my check confirms 2/3; vertices = I_k((k-1)D), edges = I_k((k-1)D+1): yes |
| C329 | `VALUE\|r_3(1)=1; r_3(2)=2\|half_extension.json (copy)` | half optimum 1, full optimum 2, doubling deficit 0; 1 optimal left halves; completion histogram {2:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 1 | **looks-right** | Both values match my exhaustive enumeration |
| C330 | `VALUE\|r_3(2)=2; r_3(4)=3\|half_extension.json (copy)` | half optimum 2, full optimum 3, doubling deficit 1; 1 optimal left halves; completion histogram {3:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 2 | **looks-right** | Both values match my exhaustive enumeration |
| C331 | `VALUE\|r_3(3)=2; r_3(6)=4\|half_extension.json (copy)` | half optimum 2, full optimum 4, doubling deficit 0; 3 optimal left halves; completion histogram {4:3} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 3 | **looks-right** | Both values match my exhaustive enumeration |
| C332 | `VALUE\|r_3(4)=3; r_3(8)=4\|half_extension.json (copy)` | half optimum 3, full optimum 4, doubling deficit 2; 2 optimal left halves; completion histogram {4:2} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 4 | **looks-right** | Both values match my exhaustive enumeration |
| C333 | `VALUE\|r_3(5)=4; r_3(10)=5\|half_extension.json (copy)` | half optimum 4, full optimum 5, doubling deficit 3; 1 optimal left halves; completion histogram {5:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 5 | **looks-right** | Both values match my exhaustive enumeration |
| C334 | `VALUE\|r_3(6)=4; r_3(12)=6\|half_extension.json (copy)` | half optimum 4, full optimum 6, doubling deficit 2; 4 optimal left halves; completion histogram {5:1, 6:3} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 6 | **looks-right** | Both values match my exhaustive enumeration |
| C335 | `VALUE\|r_3(7)=4; r_3(14)=8\|half_extension.json (copy)` | half optimum 4, full optimum 8, doubling deficit 0; 10 optimal left halves; completion histogram {6:5, 7:4, 8:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 7 | **looks-right** | Both values match my exhaustive enumeration |
| C336 | `VALUE\|r_3(8)=4; r_3(16)=8\|half_extension.json (copy)` | half optimum 4, full optimum 8, doubling deficit 0; 25 optimal left halves; completion histogram {6:3, 7:14, 8:8} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 8 | **looks-right** | Both values match my exhaustive enumeration |
| C337 | `VALUE\|r_3(9)=5; r_3(18)=8\|half_extension.json (copy)` | half optimum 5, full optimum 8, doubling deficit 2; 4 optimal left halves; completion histogram {6:2, 7:1, 8:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 9 | **looks-right** | Both values match my exhaustive enumeration |
| C338 | `VALUE\|r_3(10)=5; r_3(20)=9\|half_extension.json (copy)` | half optimum 5, full optimum 9, doubling deficit 1; 24 optimal left halves; completion histogram {7:7, 8:16, 9:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 10 | **looks-right** | Both values match my exhaustive enumeration |
| C339 | `VALUE\|r_3(11)=6; r_3(22)=9\|half_extension.json (copy)` | half optimum 6, full optimum 9, doubling deficit 3; 7 optimal left halves; completion histogram {8:6, 9:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 11 | **looks-right** | Both values match my exhaustive enumeration |
| C340 | `VALUE\|r_3(12)=6; r_3(24)=10\|half_extension.json (copy)` | half optimum 6, full optimum 10, doubling deficit 2; 25 optimal left halves; completion histogram {8:16, 9:9}; template test best 9 | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 12 | **looks-right** | Both values match my exhaustive enumeration |
| C341 | `VALUE\|r_3(13)=7; r_3(26)=11\|half_extension.json (copy)` | half optimum 7, full optimum 11, doubling deficit 3; 6 optimal left halves; completion histogram {9:6} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 13 | **looks-right** | Both values match my exhaustive enumeration |
| C342 | `VALUE\|r_3(14)=8; r_3(28)=11\|half_extension.json (copy)` | half optimum 8, full optimum 11, doubling deficit 5; 1 optimal left halves; completion histogram {9:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 14 | **looks-right** | Both values match my exhaustive enumeration |
| C343 | `VALUE\|r_3(15)=8; r_3(30)=12\|half_extension.json (copy)` | half optimum 8, full optimum 12, doubling deficit 4; 4 optimal left halves; completion histogram {9:1, 10:3} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 15 | **looks-right** | Both values match my exhaustive enumeration |
| C344 | `VALUE\|r_3(16)=8; r_3(32)=13\|half_extension.json (copy)` | half optimum 8, full optimum 13, doubling deficit 3; 14 optimal left halves; completion histogram {9:3, 10:6, 11:4, 12:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 16 | **looks-right** | Both values match my exhaustive enumeration |
| C345 | `VALUE\|r_3(17)=8; r_3(34)=13\|half_extension.json (copy)` | half optimum 8, full optimum 13, doubling deficit 3; 43 optimal left halves; completion histogram {9:3, 10:14, 11:16, 12:10} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 17 | **looks-right** | Both values match my exhaustive enumeration |
| C346 | `VALUE\|r_3(18)=8; r_3(36)=14\|half_extension.json (copy)` | half optimum 8, full optimum 14, doubling deficit 2; 97 optimal left halves; completion histogram {9:3, 10:17, 11:28, 12:44, 13:4, 14:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 18 | **looks-right** | Both values match my exhaustive enumeration |
| C347 | `VALUE\|r_3(19)=8; r_3(38)=14\|half_extension.json (copy)` | half optimum 8, full optimum 14, doubling deficit 2; 220 optimal left halves; completion histogram {9:2, 10:14, 11:59, 12:97, 13:41, 14:7} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 19 | **looks-right** | Both values match my exhaustive enumeration |
| C348 | `VALUE\|r_3(20)=9; r_3(40)=15\|half_extension.json (copy)` | half optimum 9, full optimum 15, doubling deficit 3; 2 optimal left halves; completion histogram {12:2} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 20 | **looks-right** | Both values match my exhaustive enumeration |
| C349 | `VALUE\|r_4(1)=1; r_4(2)=2\|half_extension.json (copy)` | half optimum 1, full optimum 2, doubling deficit 0; 1 optimal left halves; completion histogram {2:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 21 | **looks-right** | Both values match my exhaustive enumeration |
| C350 | `VALUE\|r_4(2)=2; r_4(4)=3\|half_extension.json (copy)` | half optimum 2, full optimum 3, doubling deficit 1; 1 optimal left halves; completion histogram {3:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 22 | **looks-right** | Both values match my exhaustive enumeration |
| C351 | `VALUE\|r_4(3)=3; r_4(6)=5\|half_extension.json (copy)` | half optimum 3, full optimum 5, doubling deficit 1; 1 optimal left halves; completion histogram {5:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 23 | **looks-right** | Both values match my exhaustive enumeration |
| C352 | `VALUE\|r_4(4)=3; r_4(8)=6\|half_extension.json (copy)` | half optimum 3, full optimum 6, doubling deficit 0; 4 optimal left halves; completion histogram {5:1, 6:3} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 24 | **looks-right** | Both values match my exhaustive enumeration |
| C353 | `VALUE\|r_4(5)=4; r_4(10)=8\|half_extension.json (copy)` | half optimum 4, full optimum 8, doubling deficit 0; 3 optimal left halves; completion histogram {7:2, 8:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 25 | **looks-right** | Both values match my exhaustive enumeration |
| C354 | `VALUE\|r_4(6)=5; r_4(12)=8\|half_extension.json (copy)` | half optimum 5, full optimum 8, doubling deficit 2; 2 optimal left halves; completion histogram {8:2} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 26 | **looks-right** | Both values match my exhaustive enumeration |
| C355 | `VALUE\|r_4(7)=5; r_4(14)=9\|half_extension.json (copy)` | half optimum 5, full optimum 9, doubling deficit 1; 9 optimal left halves; completion histogram {8:3, 9:6} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 27 | **looks-right** | Both values match my exhaustive enumeration |
| C356 | `VALUE\|r_4(8)=6; r_4(16)=10\|half_extension.json (copy)` | half optimum 6, full optimum 10, doubling deficit 2; 4 optimal left halves; completion histogram {9:1, 10:3} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 28 | **looks-right** | Both values match my exhaustive enumeration |
| C357 | `VALUE\|r_4(9)=7; r_4(18)=11\|half_extension.json (copy)` | half optimum 7, full optimum 11, doubling deficit 3; 2 optimal left halves; completion histogram {11:2} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 29 | **looks-right** | Both values match my exhaustive enumeration |
| C358 | `VALUE\|r_4(10)=8; r_4(20)=12\|half_extension.json (copy)` | half optimum 8, full optimum 12, doubling deficit 4; 1 optimal left halves; completion histogram {12:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 30 | **looks-right** | Both values match my exhaustive enumeration |
| C359 | `VALUE\|r_4(11)=8; r_4(22)=13\|half_extension.json (copy)` | half optimum 8, full optimum 13, doubling deficit 3; 6 optimal left halves; completion histogram {13:6} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 31 | **looks-right** | Both values match my exhaustive enumeration |
| C360 | `VALUE\|r_4(12)=8; r_4(24)=14\|half_extension.json (copy)` | half optimum 8, full optimum 14, doubling deficit 2; 32 optimal left halves; completion histogram {13:20, 14:12} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 32 | **looks-right** | Both values match my exhaustive enumeration |
| C361 | `VALUE\|r_4(13)=9; r_4(26)=15\|half_extension.json (copy)` | half optimum 9, full optimum 15, doubling deficit 3; 3 optimal left halves; completion histogram {14:3} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 33 | **looks-right** | Both values match my exhaustive enumeration |
| C362 | `VALUE\|r_4(14)=9; r_4(28)=17\|half_extension.json (copy)` | half optimum 9, full optimum 17, doubling deficit 1; 30 optimal left halves; completion histogram {14:5, 15:22, 16:2, 17:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 34 | **looks-right** | Both values match my exhaustive enumeration |
| C363 | `VALUE\|r_4(15)=10; r_4(30)=18\|half_extension.json (copy)` | half optimum 10, full optimum 18, doubling deficit 2; 2 optimal left halves; completion histogram {16:2} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 35 | **looks-right** | Both values match my exhaustive enumeration |
| C364 | `VALUE\|r_4(16)=10; r_4(32)=18\|half_extension.json (copy)` | half optimum 10, full optimum 18, doubling deficit 2; 45 optimal left halves; completion histogram {16:6, 17:32, 18:7} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 36 | **looks-right** | Both values match my exhaustive enumeration |
| C365 | `VALUE\|r_5(1)=1; r_5(2)=2\|half_extension.json (copy)` | half optimum 1, full optimum 2, doubling deficit 0; 1 optimal left halves; completion histogram {2:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 37 | **looks-right** | Both values match my exhaustive enumeration |
| C366 | `VALUE\|r_5(2)=2; r_5(4)=4\|half_extension.json (copy)` | half optimum 2, full optimum 4, doubling deficit 0; 1 optimal left halves; completion histogram {4:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 38 | **looks-right** | Both values match my exhaustive enumeration |
| C367 | `VALUE\|r_5(3)=3; r_5(6)=5\|half_extension.json (copy)` | half optimum 3, full optimum 5, doubling deficit 1; 1 optimal left halves; completion histogram {5:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 39 | **looks-right** | Both values match my exhaustive enumeration |
| C368 | `VALUE\|r_5(4)=4; r_5(8)=7\|half_extension.json (copy)` | half optimum 4, full optimum 7, doubling deficit 1; 1 optimal left halves; completion histogram {7:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 40 | **looks-right** | Both values match my exhaustive enumeration |
| C369 | `VALUE\|r_5(5)=4; r_5(10)=8\|half_extension.json (copy)` | half optimum 4, full optimum 8, doubling deficit 0; 5 optimal left halves; completion histogram {8:5} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 41 | **looks-right** | Both values match my exhaustive enumeration |
| C370 | `VALUE\|r_5(6)=5; r_5(12)=10\|half_extension.json (copy)` | half optimum 5, full optimum 10, doubling deficit 0; 4 optimal left halves; completion histogram {9:1, 10:3} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 42 | **looks-right** | Both values match my exhaustive enumeration |
| C371 | `VALUE\|r_5(7)=6; r_5(14)=12\|half_extension.json (copy)` | half optimum 6, full optimum 12, doubling deficit 0; 3 optimal left halves; completion histogram {11:2, 12:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 43 | **looks-right** | Both values match my exhaustive enumeration |
| C372 | `VALUE\|r_5(8)=7; r_5(16)=13\|half_extension.json (copy)` | half optimum 7, full optimum 13, doubling deficit 1; 2 optimal left halves; completion histogram {13:2}; template test best 12 | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 44 | **looks-right** | Both values match my exhaustive enumeration |
| C373 | `VALUE\|r_5(9)=8; r_5(18)=15\|half_extension.json (copy)` | half optimum 8, full optimum 15, doubling deficit 1; 1 optimal left halves; completion histogram {15:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 45 | **looks-right** | Both values match my exhaustive enumeration |
| C374 | `VALUE\|r_5(10)=8; r_5(20)=16\|half_extension.json (copy)` | half optimum 8, full optimum 16, doubling deficit 0; 9 optimal left halves; completion histogram {15:4, 16:5} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 46 | **looks-right** | Both values match my exhaustive enumeration |
| C375 | `VALUE\|r_5(11)=9; r_5(22)=16\|half_extension.json (copy)` | half optimum 9, full optimum 16, doubling deficit 2; 6 optimal left halves; completion histogram {15:2, 16:4} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 47 | **looks-right** | Both values match my exhaustive enumeration |
| C376 | `VALUE\|r_5(12)=10; r_5(24)=17\|half_extension.json (copy)` | half optimum 10, full optimum 17, doubling deficit 3; 4 optimal left halves; completion histogram {16:1, 17:3} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 48 | **looks-right** | Both values match my exhaustive enumeration |
| C377 | `VALUE\|r_5(13)=11; r_5(26)=18\|half_extension.json (copy)` | half optimum 11, full optimum 18, doubling deficit 4; 2 optimal left halves; completion histogram {18:2} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 49 | **looks-right** | Both values match my exhaustive enumeration |
| C378 | `VALUE\|r_5(14)=12; r_5(28)=20\|half_extension.json (copy)` | half optimum 12, full optimum 20, doubling deficit 4; 1 optimal left halves; completion histogram {20:1} | exact (copy) | half_extension.py (research-packet author) | probe/half_extension.json row 50 | **looks-right** | Both values match my exhaustive enumeration |

Flag totals: can't-tell 34, likely-wrong 35, looks-right 275, suspicious 34.

---

## 3. Computations

### 3.1 What MCode ran (from its own docs and artefacts)

| Script | Inputs | Outputs (in corpus?) | Verification method | Evidence of the run | Reproducible from the corpus? |
|---|---|---|---|---|---|
| `mcode_frontier.py` | k=3, all F ⊆ {1..8}; extended cutoffs (3,14–16), (4,7–8), (5,6); HiGHS MILP over Z_p, p ≤ 40, D ≤ 16 | `results/frontier.json` (yes) | Per item: potential re-check on the same M1 graph; modular witness check plus a 3-period segment check; exact density match | All 262 flags True; timings 0.0–105.9 s ((5,6) = 105.86 s) | **Partly.** Writes to `probe/results/`, not `results/`. The script postdates its output. The frontier lists come out empty (loop bug, L80–90). The extended-cutoff potentials are not saved, only `certificate: true`. |
| `mcode_classify.py` | frontier.json; `reference/constraint_cores.json` | `results/frontier_classification.json` (yes) | List equality with Codex lists; witness-tightness comparison | `agrees_with_existing` {minimal: true, maximal: true} | Needs re-layout (`reference/` absent; reads `probe/results/`). |
| `mcode_conflict.py` | frontier.json; `reference/constraint_cores.json`; imports Codex `finite_range` | stdout only (not stored) | Exact alpha vs stored witnesses; runs Codex `compute` on 4 families | None stored | Needs re-layout; output not preserved. |
| `mcode_rk.py` | MILP r_k(n) for k=3 (n ≤ 80), k=4 (≤ 60), k=5 (≤ 40); brute force n ≤ 16 | `results/rk_tables.json` (**not in corpus**; exists only in the external clone) | Brute force vs MILP for n ≤ 16 | HO: "48 brute-force comparisons, 0 mismatches" | **No.** Output absent. A 120 s MILP time limit would return None and crash the doubling stage. |
| `mcode_selftest.py` | `reference/certificates.json` | stdout | M1 vs 24 certificates | none | **No.** L12 raises AttributeError (`"certificates.json".read_text()`). |
| `mcode_verify.py --all` | `reference/{certificates,constraint_cores}.json` | `probe/results/{frontier_classification,bounded_period_sweep,rk_validation}.json` (none in corpus) | Six stages; non-zero exit on disagreement | no log | **No as stored.** Needs re-layout, and has **no stage for the extended "NEW" values**. Stage 4 takes its exact values only from the 24 old certificates. |
| `diag.py`, `diag2.py` | 7 families; F = (5,6,7,8) | stdout | ad hoc | `.pyc` timing | n/a (debugging) |
| Codex `finite_range.py` (copy) | — | `.pyc` 21:28:15 | — | imported, i.e. executed, in place | n/a |
| `_lf_normalize.py` | `probe/*.py,*.json,*.md` | rewrote 3 JSON copies at 00:10:36 | — | byte deltas equal line counts | n/a |
| `_fix_newlines.py` | `probe/*.py` | would rewrite `write_text(` calls in every script, including the copies of Codex code | — | would raise TypeError at the first file (`str.find(..., newline=)`) | n/a; broken |

The environment was CPython 3.12 (per the `.pyc` tags) with numpy and scipy/HiGHS; no versions were recorded. The external clone's run directory (`research/runs/COMB-039_erdos142_local_density/`) has newer versions of these scripts (`mcode_verify.py` 16,458 B, edited at 00:08:48) and an extra `mcode_results.py`. None of that is in this corpus.

### 3.2 My independent re-checks (own code, scratchpad, not corpus code)

| Check | Method | Result |
|---|---|---|
| 10 witness words | Brute force on the periodic word over all phases and differences | All valid with the claimed densities: (3,14–16) word, (4,7–8) word, (5,6) period-34 word, Codex (3,12) period-177 word, Codex (3,13) word, Codex (5,5) `000111101111`, and the 3 upgraded Table 3 words. `01111` fails at (5,5) (AP start 1, difference 5). |
| State counts | Vectorised enumeration of k-AP-free words of length (k−1)D | I_3(24)=96,847, I_3(26)=204,380, I_3(28)=425,859, I_3(30)=880,288, I_3(32)=1,794,256, I_4(21)=386,543, I_4(24)=2,021,678, I_5(20)=590,631, I_5(24)=7,316,300. All equal the corpus and Codex vertex counts. OEIS A051013 agrees for k=3; it also gives a(34)=3,623,774 and a(36)=7,207,773, matching my D=17 and D=18 graphs. |
| Exact upper bounds | Bellman–Ford longest-path convergence on my own window graph, weights q·b − p (convergence means no positive cycle, so alpha ≤ p/q) | Converged at (5,5) 2/3 [50 iterations], (3,12) 56/177 [259], (3,14), (3,15), (3,16) 6/19 [79 each], (3,17) 6/19 [63], (3,18) 6/19 [50], (4,7) 6/11 [31], (4,8) 6/11 [25], (5,6) 11/17 [77]. Negative controls (5,5) at 13/20 and (3,12) at 6/19 did not converge in 1,500 iterations. With the witnesses, every value is exact. |
| r_k values in `half_extension.json` | Exhaustive enumeration for k=3 (n ≤ 40), k=4 (n ≤ 32), k=5 (n ≤ 28) | All 50 rows (100 values) match. r_3(1..40) = 1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,9,9,9,9,10,10,11,11,11,11,12,12,13,13,13,13,14,14,14,14,15. |
| Prop. 5 denominators | Exact rational search | The smallest denominator strictly between 6/19 and 56/177 is 98 (31/98). So every bounded-period search with p ≤ 97 must return 6/19, and 56/177 needs a period divisible by 177. |

### 3.3 The correct local–global relations, from data already in the corpus

Codex's `certificates.json` (copied into `probe/`) stores `prefix_excess_numerator` C for each record, so its potential proves `q·R_{k,D}(n) ≤ p·n + C` for **every** n (Codex README L21). Since r_k(n) ≤ R_{k,D}(n), the corrected form of (F1) is `r_k(N) ≤ alpha_{k,D}·N + C/q` for all N. The additive term cannot be dropped: r_3(4) = 3 > 4·alpha_{3,1}. Values:

| k | D | alpha = p/q | C = max h - h(0) | additive constant C/q | valid bound for all N |
|---:|---:|---|---:|---:|---|
| 3 | 1 | 2/3 | 2 | 0.667 | r_3(N) <= (2N + 2)/3 |
| 3 | 2 | 2/3 | 2 | 0.667 | r_3(N) <= (2N + 2)/3 |
| 3 | 3 | 1/2 | 3 | 1.500 | r_3(N) <= (1N + 3)/2 |
| 3 | 4 | 4/9 | 16 | 1.778 | r_3(N) <= (4N + 16)/9 |
| 3 | 5 | 4/9 | 16 | 1.778 | r_3(N) <= (4N + 16)/9 |
| 3 | 6 | 4/9 | 16 | 1.778 | r_3(N) <= (4N + 16)/9 |
| 3 | 7 | 4/9 | 16 | 1.778 | r_3(N) <= (4N + 16)/9 |
| 3 | 8 | 4/9 | 16 | 1.778 | r_3(N) <= (4N + 16)/9 |
| 3 | 9 | 2/5 | 12 | 2.400 | r_3(N) <= (2N + 12)/5 |
| 3 | 10 | 4/11 | 32 | 2.909 | r_3(N) <= (4N + 32)/11 |
| 3 | 11 | 1/3 | 10 | 3.333 | r_3(N) <= (1N + 10)/3 |
| 3 | 12 | 56/177 | 632 | 3.571 | r_3(N) <= (56N + 632)/177 |
| 3 | 13 | 6/19 | 68 | 3.579 | r_3(N) <= (6N + 68)/19 |
| 4 | 1 | 3/4 | 3 | 0.750 | r_4(N) <= (3N + 3)/4 |
| 4 | 2 | 2/3 | 4 | 1.333 | r_4(N) <= (2N + 4)/3 |
| 4 | 3 | 2/3 | 4 | 1.333 | r_4(N) <= (2N + 4)/3 |
| 4 | 4 | 3/5 | 10 | 2.000 | r_4(N) <= (3N + 10)/5 |
| 4 | 5 | 4/7 | 16 | 2.286 | r_4(N) <= (4N + 16)/7 |
| 4 | 6 | 4/7 | 16 | 2.286 | r_4(N) <= (4N + 16)/7 |
| 5 | 1 | 4/5 | 4 | 0.800 | r_5(N) <= (4N + 4)/5 |
| 5 | 2 | 4/5 | 4 | 0.800 | r_5(N) <= (4N + 4)/5 |
| 5 | 3 | 4/5 | 4 | 0.800 | r_5(N) <= (4N + 4)/5 |
| 5 | 4 | 4/5 | 4 | 0.800 | r_5(N) <= (4N + 4)/5 |
| 5 | 5 | 2/3 | 10 | 3.333 | r_5(N) <= (2N + 10)/3 |

Codex README L51 also gives the two-sided sandwich `r_k(L)/(L+D) ≤ alpha_{k,D} ≤ r_k(L)/L` with L = (k−1)D+1. So alpha_{k,D} and r_k(D)/D decay at the same rate up to a factor that tends to k/(k−1). Proofs are in Appendix A.

---

## 4. Unique contributions (what a careful literature dossier might lack)

1. **The exact alpha_3(F) for all 256 difference families F ⊆ {1,…,8}.** These take 22 distinct values, from 4/9 up to 1 (16/35, 20/43, 7/15, 8/17, 12/25, 20/41, …). Each value comes with a tight periodic witness and a certificate flag (`results/frontier.json`). Codex had only the at/above-4/9 classification.
2. **Exact alpha for each of the 19 maximal families above 4/9:** 8/17, 1/2, 1/2, 8/17, 6/13, 6/13, 8/17, 4/7, 4/7, 12/25, 8/17, 6/11, 10/19, 16/35, 6/13, 1/2, 2/3, 6/13, 6/11. Also three strictly better witnesses, for (2,3,4,7,8), (2,3,6,7,8) and (3,4,5,6,7,8).
3. **alpha_5(D=6) = 11/17**, with period-34 witness `0001011101101110100011110111101111` and a 7,316,300-state graph. It is absent from Raff–Zeilberger's published table, which stops at D=5 for k=5. I confirmed both bounds independently. I did not check Raff's 2009 thesis.
4. **Explicit witness words** for alpha_3(D=14..16) (`0000000101001100101`, a different period-19 word from Codex's D=13 word) and for alpha_4(D=7..8) (`00010110111`).
5. **Bounded-period cyclic-cap table** for k=3, D ≤ 16, p ≤ 40 (WP Table 4). It is a clean example of a period-bounded search missing an optimum (D=12). My addition is that p ≤ 97 is forced arithmetically.
6. **Counts of AP-free subsets** I_4(21) = 386,543, I_4(24) = 2,021,678 and I_5(24) = 7,316,300 (the state counts), which I independently confirmed. These are handy OEIS-type data points for k = 4 and 5.
7. **The O'Bryant terminology collision** (k-term D-progressions are polynomial, of degree ≤ D), verified against O'Bryant's full text. It is worth carrying into any glossary.
8. **Reusable pitfalls for max-plus code.** B1: NumPy boolean-mask `out=` writes to a copy, giving a silent alpha = 0. B2: potential weights must be scaled by q·bit − p.
9. **Framing.** The four nested layers of #142 (L1–L4) are useful once corrected, as is the point that "a shape is two-sided" (WP §1). So is the explicit tier labelling, with a falsification column, even though it is applied imperfectly.
10. **Sources.** The Pollard–OpenAI Codex counting manuscript of 27 Nov 2026 (PDF and text) and a pointer to Jenssen–Perkins–Potukuchi–Simkin, arXiv:2610.10433 (7 Oct 2026); I verified the latter.

---

## 5. Suspected errors, hallucinations, overclaims and stale information (ranked)

1. **alpha(5,5) is wrong in Table 1 (WP L132).** The table prints 4/5; the correct value is 2/3.
   - *Evidence:* the Codex certificate (k=5, cutoff 5, density 2/3, 590,631 vertices) and Raff–Zeilberger's published table (16/24).
   - My Bellman–Ford run converges at 2/3, and the witness `000111101111` attains it.
   - The period-5 word `01111` contains a 5-AP of difference 5.
   - Codex README "general deduction 1" independently says the (k−1)/k plateau breaks at the smallest prime factor of k, i.e. at D=5 for k=5.
   - The error coexists with HO's claim that all 24 certificates were reproduced, so it is a table transcription error.
2. **False novelty: "New exact values beyond the previously computed range" (WP L23, L133–143, L432; HO L38; mcode_frontier.py L7–8).**
   - Raff–Zeilberger's published table (Contemp. Math. 517 (2010) pp. 313–319; arXiv:0907.2831, cited as ref. 4) lists alpha(3,13..17) = 6/19 and alpha(4,7) = alpha(4,8) = 6/11 (V5).
   - alpha(3,13) is also among the 24 pre-existing Codex certificates.
   - Codex README L31 had already derived alpha(3,D) = 6/19 for 13 ≤ D ≤ 18 by monotonicity: the D=13 certificate's witness has first progression step 19.
   - The WP abstract says "D = 13, 14, 15, 16" while HO says "14, 15, 16".
   - Only alpha(5,6) survives as new relative to the R–Z table.
3. **(F1) is false (WP L88; reused at L296, L383, L402).**
   - It states `r_k(N) ≤ N·alpha_{k,D}` for every N, D, "hence `r_k(N)/N ≤ inf_D alpha_{k,D}`". Since inf_D alpha = 0 (Szemerédi; the paper says so itself at L296), this would force r_k(N) = 0. Concretely, r_3(4) = 3 > 4·(2/3).
   - The correct forms carry an additive constant, or come as a two-sided sandwich (§3.3, Appendix A1–A2).
   - The error propagates into G2 ("no converse"), C1 ("a shadow with no known converse") and §6 item 2.
4. **G1 is misframed (WP L296, L401).** G1 says the decay rate of alpha_{k,D} is "unknown; none available". But the sandwich makes alpha_{k,D} ≍ r_k(D)/D within a factor k/(k−1). For instance alpha_3(D) ≤ r_3(2D+1)/(2D+1) ≤ exp(−c(log D)^{1/9}) by Bloom–Sisask, and ≥ r_3(2D+1)/(3D+1) ≥ exp(−C√log D) by Behrend. The "crux" is #142's own order-of-magnitude question, not a separate local gap.
5. **Theorem 1 proof step (ii) is invalid (WP L101).**
   - Upper density is not continuous on {0,1}^Z with the product topology.
   - Orbit closures inside an SFT need not contain periodic points; a Sturmian minimal subshift is a counterexample.
   - Densities are not constant on orbit closures.
   - The statement is true by the finite-graph cycle-decomposition (max-cycle-mean) argument that Theorem 2's potential already implements (Appendix A6).
6. **The literature layer table is wrong or stale (WP L64–65, L55, L276).**
   - **L2:** o(N/log N) is credited to Bloom–Sisask for all k. They proved k = 3 only. The registry (#3, edited 16 Oct 2026) now says N/(log N)^C is "now known for all k≥3" and links a formalised proof; the yaml status is "open (Lean)" (V2).
   - **L3:** the exponent 1/9 is given "for all k". It is k = 3 only. k = 4 has N/(log N)^c (Green–Tao, Part III), and k ≥ 5 has N·exp(−(log log N)^{c_k}) (LSS, V3).
   - **k = 3 is stale.** The record is Raghavan's arXiv:2603.27045 (v3, 15 May 2026): exponent 1/6 with a (log log N)^{−1} loss (V7). The WP only "records" it.
7. **Misattributed self-error (F3, WP L396; HO L47).** The claim is that a "concurrent dossier" mis-titled arXiv:2402.17995 and stated the LSS bound for all k.
   - `git log -S "Quasipolynomial bounds on the inverse"` finds the phrase only in MCode's own WP at commit 25c8b6b. That version had ref. 12 mis-titled and §5.4 "for all fixed k", without the factor N.
   - The research packet and the workspace dossiers cite 2402.17995 correctly, or without a k-range at most.
   - F3 is tagged `[program-audited]`.
   - F3 also states that "every arXiv identifier cited in Section 8 was re-fetched and its title, authors and date checked". Ref. 13 gives "K. Elsholtz, … D. Proske and M. Sauermann" for **Christian** Elsholtz, Zach Hunter, **Laura** Proske and **Lisa** Sauermann (V8).
8. **The critiques of the Codex chain are inaccurate (BL1, BL2, I3, §3.2 L182, §3.4 L204, mcode_conflict.py L3–6).**
   - Codex's `finite_range.check()` builds an **independent string-based graph** and recomputes potentials by forward relaxation (finite_range.py L148–193).
   - `constraint_cores.generate()` uses period-≤14 witnesses only as a shortcut and **computes exact max-cycle-mean** otherwise (L50–69). Its stored witnesses have periods up to 35.
   - A valid witness proves "does not force 4/9" unconditionally, so there was no "luck" and no conditionality.
   - Codex had already stored the period-177 D=12 optimum and the 2/3363 gap (README L25–27).
   - "Bounded-period search is unsound" (Prop. 5's title) should read "incomplete".
   - Conversely, MCode's M1 is an algorithmic port of `finite_range.py`: the same window graph, forbidden masks, normalised power iteration, floored potential and tight-cycle extraction. Its C1 check reuses M1's graph, which is exactly the BL1 failure mode.
9. **The Pollard–Codex summary is mis-transcribed (WP L266, L268).**
   - Theorem 1's bound is written as "O_k(log log X·(log X)^{1−α})". The manuscript divides: excess ≪ log log X/(log X)^{1−α}, with "O(log log X/√log X)" for k = 3, 4 (excerpt L10–12). The bounded quantity is the mean excess log2 I_k/r_k − 1.
   - "f(s) = log(2s/r_k(2s))" should be log(2^s/r_k(2^s)); the PDF text extraction dropped the superscripts.
10. **Ref. 11 is the wrong paper (WP L348).** The r_4(N) ≪ N/(log N)^c bound is Green–Tao Part III (Mathematika 63 (2017) 944–1040; arXiv:1705.01703), not Part I on finite-field geometries (V9).
11. **The m ≥ 65 claim depends on a source the WP disowns (WP L282).** The threshold "r_3/r_m → 0 for every m ≥ 65" needs Raghavan's exponent 1/6, because 1/6 > 1/7 = 1/⌈log2 65⌉ (FRONTIER.md L29–36). Under the 1/9 bound the WP states, the threshold would be ⌈log2 m⌉ ≥ 10, i.e. m ≥ 513. The WP calls this "a genuine partial answer" while declining to vouch for Raghavan.
12. **A trivially provable statement is labelled [conjectural] (WP L283).** "The deficit 2r_k(m) − r_k(2m) is unbounded" has a two-line proof from Szemerédi (Appendix A3).
13. **Smaller internal inconsistencies.**
    - "The third row is the instructive one … period 14 → 19" (L194) refers to the second row.
    - "Table 5" (L224–228) is cited at L282–283 but never printed.
    - The plateau "[13,16]" (L158, L291, H2) is really [13,18], with a drop at D=19 (Codex README L36).
    - "Exact route impractical past D=16" (D1, L246): my D=18 run (7.2M states) took 12 s.
    - The WP says the run directory is COMB-039 while HO says NT-006.
    - The `mcode_frontier.py` docstring says it outputs to `mcode-lab/results`, but it writes to `probe/results`.
    - "Both halves are checked by code that does not reuse the search code" (L22): the potential check reuses the search graph.
    - The 3-period segment check is vacuous whenever (k−1)d ≥ 3·period.
    - No certificates (potentials) are stored for the "new" values.
14. **Undisclosed bugs and broken tools.**
    - `results/frontier.json` has `minimal_families_at_4_9: []` and `maximal_families_above_4_9: []`. The loops in `mcode_frontier.py` L80–90 do not skip differences already in or out of the mask; the lists were corrected only in `mcode_classify.py`. This is absent from the B1/B2 bug register.
    - `mcode_selftest.py` L12 raises AttributeError.
    - `_fix_newlines.py` L12 and L16 raise TypeError.
    - `mcode_verify.py` does not cover the headline values.
15. **The integration checklist and the final HO contradict themselves.**
    - Build-standard item A24 says the "largest added file is the white paper (< 40 KB)"; the white paper is 42,016 bytes.
    - L21 says `reference/` holds "verbatim copies", but L98 says a type annotation was added to the `verify_halves.py` copy.
    - Follow-up 1 (L102) says wiring the manifest and re-minting the RFC-3161/OpenTimestamps stamps "was not done in this commit". HO L31 and HO L69–71 say both were done.
    - The header gives the Atlas Problem ID as `Erdos142.erdos_142`, while §1a says the problem_id is COMB-039. COMB-039 is a "k ≥ 4" record, although the probe is mostly about k = 3.
    - The falsification list (L110–116) has no condition that would catch the Table 1 overstatement at (5,5).
16. **Minor.**
    - "Probably unattackable at present" is attributed to Erdős in 1980 (L300); the registry quotes it without a year.
    - "Sharpest available asymptotic for the counting regime" (L272) overstates arXiv:2610.10433, which concerns random-set non-existence probabilities.
    - The O'Bryant comparison sentence (L260) mixes the N→∞ and D→∞ limits.
    - "Structurally surprising" rationality (L105) is Raff–Zeilberger's theorem.

### 5.1 Primary-source verification log (10 checks)

| # | Source | What I checked | Outcome |
|---|---|---|---|
| V1 | erdosproblems.com/142 (page edited 04 Apr 2026; read via Tavily extract because WebFetch got 403 and Firecrawl was out of credits) | Statement, status, prizes, quotes, Er80 remarks | Confirms the WP statement, open status, $1000 [Er97c] and $10000 [Er81] "probably enormously difficult", and the Er80 order-of-magnitude question with the r_k/r_{k+1} remark. "Probably unattackable at present" is quoted **without** a year. The best upper bounds listed are KM (k=3), GT (k=4) and LSS (k≥5); Raghavan is not listed. |
| V2 | erdosproblems.com/3 (edited 16 Oct 2026) and teorth/erdosproblems `data/problems.yaml` | Statement and status of #3 | Statement: a divergent reciprocal sum implies arbitrarily long APs ($5000); k=3 by Bloom–Sisask; "r_k(N) ≪_C N/(log N)^C for every C>0 (now known for all k≥3)"; a formalised proof is linked, and a "companion PDF claims" exp(−(log N)^{c_k}) for all k≥3. The yaml status is "open (Lean)" (2026-10-16). The WP's L2, L3 and #3 descriptions are therefore stale or misattributed. |
| V3 | arxiv.org/abs/2402.17995 | Title and k-range | "Improved Bounds for Szemerédi's Theorem" (Leng, Sah, Sawhney; v1 28 Feb 2024, v2 29 Feb 2024); "for k ≥ 5". The corrected ref. 12 and the k≥5 statement are right; the WP v0.1.0 title was MCode's own error. |
| V4 | arxiv.org/abs/0811.3057 and its full text | O'Bryant's D-progressions | Abstract: arithmetic progressions are a special case of polynomial progressions. Full text: "A k-term D-progression is a sequence of the form Q(1), Q(2), . . . , Q(k) where Q is a nonconstant polynomial with degree at most D." This confirms §5.1. I did not locate the symbol r_{k,D} by text search. Published in Electron. J. Combin. 18 (2011) P59. |
| V5 | arXiv:0907.2831; the Rutgers paper page; the paper PDF (Contemp. Math. 517, 2010, pp. 313–319) | Published values | The table (columns k = 3..14) gives k=3: …, D=12 56/177, D=13..17 6/19; k=4: D=7 6/11, D=8 6/11; k=5: D=5 16/24. The 2024 addendum (13 Aug 2024) has cyclic words for k=3 up to D=13, skipping 12. This **refutes** the novelty of alpha(3,13..16) and alpha(4,7..8) and the 4/5 entry. alpha(5,6) is not in the table. R–Z also state rationality and that Szemerédi ⇔ lim_D alpha_{k,D} = 0. |
| V6 | arxiv.org/abs/2610.10433 | Existence and content | Jenssen, Perkins, Potukuchi, Simkin, 7 Oct 2026: a replica-symmetric Bethe formula; k-AP avoidance in random subsets is among the applications; bridges the Janson and container regimes. Confirms §5.3 apart from the "sharpest" wording. |
| V7 | arxiv.org/abs/2603.27045 | Raghavan's bound | "Improved Bounds for 3-Progressions" (v1 27 Mar, v2 1 May, v3 15 May 2026): \|A\| ≤ exp(−c(log N)^{1/6}(log log N)^{−1})·N. Supports FRONTIER's m ≥ 65; the WP's 1/9 is stale. |
| V8 | arxiv.org/abs/2406.12290 | EHPS author names | Christian Elsholtz, Zach Hunter, Laura Proske, Lisa Sauermann (18 Jun 2024). Ref. 13's initials are wrong (K., D., M.). |
| V9 | Green–Tao Part III (arXiv:1705.01703; Mathematika 63(3), 2017, 944–1040), via search results | Source of the r_4 bound | It is Part III, so ref. 11 (Part I, "Proc. LMS (2017)") is the wrong paper. That Part I appeared in 2009 is from memory and not re-checked. |
| V10 | oeis.org/A051013 | I_3(n) | a(20)=20944, a(24)=96847, a(26)=204380, a(28)=425859, a(30)=880288, a(32)=1794256. Confirms the state counts, Codex's vertex counts and the state-space identity. |

---

## 6. The corpus's own gap, blindspot and open-question lists (faithful, deduplicated)

These are MCode's items, with its labels. Wording is condensed only where items duplicate each other. *My notes are in italics.*

**Gaps (WP §9.8, merged with §6 "What has not been shown")**
- G1. No decay rate for alpha_{k,D} as D → ∞; alpha_{k,D} → 0 is known, the rate is not ("the crux"). *Misframed: see §5 item 4.*
- G2. No converse to the local upper bound `r_k(N) ≤ N·alpha_{k,D}`; the inequality is one-sided and "strict in general". *The premise is false: see §5 item 3.*
- G3. No proof that r_k(n)/r_{k+1}(n) → 0 for any specific k; only the indirect existence argument for some j ∈ {3,…,64} [inherited-unverified].
- G4. No explicit f_k with r_k(N) ~ f_k(N); this is #142 itself. No asymptotic formula is produced, improved or approximated (§6 item 1).
- §6 item 4. The period needed to realise the optimum can exceed any searched bound; every bounded-period claim is conditional on the search bound, which must be reported.

**Holes (§9.9)**
- H1. The period-177 witness at D=12 is a hole in every bounded-period method; quantified as 2/3363.
- H2. Plateau lengths are unbounded in principle but unknown in fact; a long plateau is where an extra difference is silently redundant. *The plateau [13,18] is known exactly.*
- H3. Certificate size is a practical hole: a 7,316,300-entry potential is checkable but not human-verifiable; future work should prefer witness-based certificates. *Witnesses give only lower bounds.*

**Blindspots (§9.10)**
- BL1. Self-certification: the existing chain reuses the same graph builder, so a shared bug would cancel out; route M2 is the remedy. *Inaccurate about Codex; applies to MCode's own C1.*
- BL2. Bounded-period witness search (periods 1..14) cannot see the D=12 optimum; the {1..8} frontier "turned out to be correct … but that was luck relative to the method". *Inaccurate.*
- BL3. The 4/(D+1) coincidence invites over-generalisation; it fails at D = 12 and 13.
- BL4. Eye-counting binary words led to a false inconsistency; remedy: "assert, do not transcribe". *Not applied to Table 1's (5,5) entry.*

**Concerns, dilemmas, conflicts, issues and problems (§9.3–§9.7)**
- C1. The local function is a shadow with no known converse; if it is loose at the scales that matter, exact local computation buys nothing for #142.
- C2. The terminology collision with O'Bryant's r_{k,D} is live.
- C3. The November 2026 manuscript landscape is unstable: Raghavan; Kiral (self-declared AI-generated); the OpenAI quasipolynomial manuscript; Pollard–Codex. Status unverified; nothing depends on them.
- D1. Exactness versus reach: graphs roughly double per unit of D, and past D = 16 (k=3) the exact route stops being practical.
- D2. Publish now (not peer-reviewed, with tiers) versus wait for review; resolved in favour of publishing.
- F1. Definitional conflict with O'Bryant's notation.
- F2. Manuscript versus formalisation: the OpenAI Thm 1.1 shape C_k exp(−c_k(log N)^{ε_k}) versus a Lean target C_k exp(−c_k(log log N)^{1+η_k}).
- F3. Mis-titled and over-generalised inherited citations. *A misattributed self-error.*
- F4. Identifier collision: the digits 2611.03316 are a graphene paper on arXiv and a different manuscript on aiXiv.
- I1. 3 of 19 recorded witnesses are not tight.
- I2. The stored verifier cannot detect a suboptimal witness.
- I3. Short-witness search bounds are not reported as bounds.
- P1. #142 is open, including k = 3.
- P2. "Asymptotic" is doing unexamined work; a 2026 forum discussion asks whether a full-sequence asymptotic should be expected [inherited-unverified].

**Not done, deliberately (HO L49–54)**
- No claim about solving or advancing #142.
- No decay-rate proof and no converse.
- No change to the atlas's 2,000 records, scores, graphs, exports, claim ledger or Lean suite, because they are "parity-locked against `paper/main.tex`".
- No file owned by another agent modified.

**Recommended follow-ups (checklist §7, L100–106)**
1. Wire `RESULTS.json` into the frozen manifest and re-mint the RFC-3161/OpenTimestamps stamps as a separately logged action. *HO L69–71 says this was done anyway.*
2. Extend the claim ledger with a C11 row together with `paper/main.tex` Table 1.
3. Add the probe to the FAIR metadata generator.
4. Extend the bounded-period sweep beyond p ≤ 40. *Unnecessary: see A4.*
5. Seek specialist external review of Theorems 1 and 2.

**Open questions (explicit or implicit in the corpus)**
1. What is the rate of decay of alpha_{k,D}? *It is equivalent to the order of magnitude of r_k(D)/D.*
2. Is there a converse, or a sharp form, of the local bound?
3. For which j does r_j/r_{j+1} → 0, and does the ratio converge?
4. What is an explicit f_k?
5. Is the doubling deficit unbounded ([conjectural])? *Provably yes.*
6. How long are the plateaus?
7. Can certificates be made human-checkable?
8. What is the status of the four 2026 manuscripts?
9. Should a full-sequence asymptotic be expected at all (P2)?

From the Pollard–Codex manuscript, as relayed: the all-length counting question; the unestablished sufficient condition ρ(⌊n/(log n)^{20k}⌋)/ρ(n) → 1; the second clause of Morris–Ortega–Rué Question 7.1; and #142 itself.

---

## 7. Process, coordination, publishing and safety observations

- **Coordination protocol.** HO is addressed to "Codex, Opus/Claude, Gemini/Neon, OpenCode". It lists outputs and says "no file owned by another agent was modified". That holds for the originals, but MCode keeps seven copies of other lanes' files in its own folder. Three of those copies were later rewritten (LF-normalised), and `_fix_newlines.py` would, if it worked, rewrite the copied Codex scripts too. Neon4 flags this "verbatim mirroring" as an echo-chamber risk (F18). CROSS_MODEL.md R4 lists the WP as "pending merge (P14)".
- **Running other lanes' code.** Codex's `finite_range.py` was imported (executed) inside `mcode-lab/probe` at 21:28, and `mcode_conflict.py` imports it as a library. That is legitimate, but it means some "independent" checks share code paths with the checked lane.
- **Public publishing.** The atlas lane committed and pushed all of `mcode-lab/` to the public `erdos-142-atlas` repository: 25c8b6b, ac748d0, 0bdf2c9 (00:19:43) and 830c244 (00:27:54), with HEAD = origin/main. The commits carry the user's git identity, which I do not repeat here. The WP, HO, the checklist, both one-off scripts and the third-party PDF and extraction are public.
- **Privacy.** The WP's author block (L5) publishes the user's full legal name, city and state, and an ORCID identifier. It is in the public repository and in the staged copy in a second public repository's clone. I flag this for the user's review and do not repeat the details.
- **Copyright and redistribution.** `notes/pollard_codex.pdf` (third-party manuscript, 27 Nov 2026) and `notes/pollard_codex_excerpt.txt`, an almost complete text extraction of a 5-page manuscript, are tracked and pushed. The opus lane's later commit "stop tracking third-party PDFs/HTML/extracts" (bfd254b) did not cover `mcode-lab/notes/`. The WP's dual licence (CC-BY-4.0 and Apache-2.0) cannot apply to this material or to the copied files.
- **Second repository.** HO L23–31 says MCode additively integrated files into a clone of the user's other public atlas repository (`unsolved-problems-mega-atlas`, at the root of drive Z:). I checked that read-only:
  - `docs/ERDOS_142_LOCAL_DENSITY.md` is byte-identical to the WP (`796DEFAF…816C`);
  - `docs/ERDOS_142_INTEGRATION_CHECKLIST.md`;
  - `research/runs/COMB-039_erdos142_local_density/`, renamed from the NT-006 named in HO;
  - `tests/test_properties_and_differential.py`;
  - `scripts/audit_atlas.py`.

  These were staged at 00:20 and then **committed and pushed to main** as 8f70926 at 00:23:30 (HO L58–60; my read-only `git status` shows HEAD = origin/main). The personal-identifier and licence issues therefore now affect a second public repository. HO L69–71 also reports regenerated checksum manifests and **re-minted RFC-3161 and OpenTimestamps stamps**. Those are external network submissions of content hashes, and the checklist (L102) says such a re-mint "should be a deliberate, separately logged action" that was not done.
- **Shared-machine pressure.** HO L72–76 reports a concurrent agent's `finite_range.py case --k 3 --cutoff 20` run using about 5.9 GB and causing `MemoryError` in the external repository's tests. While I was hashing, `lab/out/beta3_D19.*` were locked by another process, which is consistent with this.
- **Live mutation.** The corpus changed five times during this review (00:02, 00:09, 00:10, 00:24, 00:26) and was committed and pushed twice (00:19, 00:27). Hash-based cross-model reconciliation should pin commit 830c244 or the snapshot in §1.
- **Self-description versus reality.** Several items overstate rigour or independence: "three mutually independent routes", "single command re-verifies every claim", "every identifier re-fetched", "no claim upgraded without a command", and an F3 tagged `[program-audited]` for a false attribution. The tiers are a good idea but are not applied consistently.
- **Safety.** I saw no secrets, tokens or credentials, and no instructions to other agents beyond the two "things other agents should know". The one-off scripts rewrite files in place without backups. Once fixed, `_fix_newlines.py` would modify other agents' code copies.
- **My tooling.** WebFetch received HTTP 403 from erdosproblems.com, and the Firecrawl connector was out of credits (daily allowance). I used Tavily extract and the teorth/erdosproblems data file instead. I wrote no files outside my scratchpad and this dossier.

---

## Appendix A. Short arguments used in this review

**A1. (F1) is false, and its corrected form.** Write R(N) = R_{k,D}(N) for the largest subset of [N] with no k-AP of difference ≤ D.
- R is subadditive, so alpha = lim R(N)/N = inf R(N)/N, which gives R(N) ≥ alpha·N; there is no upper bound by alpha·N.
- Since r_k(N) ≤ R(N), only r_k(N) ≤ alpha·N + C/q follows, using a potential h with C = max h − h(0) (Codex README L21). Small N show the additive term is needed: r_3(4) = 3 > 4·alpha_{3,1} = 8/3.
- The step "r_k(N)/N ≤ inf_D alpha_{k,D}" would give r_k(N) ≤ 0, since inf_D alpha_{k,D} = 0.

**A2. The sandwich (Codex README L51).** Take L = (k−1)D+1.
- *Upper bound.* Every window of length L in an admissible set is k-AP-free outright, because any k-AP inside it has difference ≤ D. Hence alpha ≤ r_k(L)/L.
- *Lower bound.* Repeat an extremal L-set with D zeros between copies. A step ≤ D cannot cross the gap, so alpha ≥ r_k(L)/(L+D).
- So alpha_{k,D} is comparable to r_k(D)/D within a factor that tends to k/(k−1), and known bounds on r_k transfer directly to the decay of alpha.

**A3. The doubling deficit is unbounded.** Suppose 2r(m) − r(2m) ≤ C for all m. Put s(m) = r(m) − C; then s(2m) ≥ 2s(m). Pick m with r(m) > C. Then r(2^j m)/(2^j m) ≥ (r(m) − C)/m > 0 for all j, contradicting r_k(N) = o(N).

**A4. Proposition 5 is forced by denominators.** 56·19 − 6·177 = 2, and the smallest denominator strictly between 6/19 and 56/177 is 98 (31/98). Given alpha_{3,12} = 56/177 and a period-19 witness, every period-p search with p ≤ 97 returns 6/19, and an exact optimum needs a period divisible by 177. The MILP sweep over p ≤ 40 is consistent but redundant.

**A5. The LP relaxation over Z_p bounds alpha from above (WP M3).** Take an optimal periodic set and let x_r be its density in the residue class r mod p. Every constraint x_r + x_{r+d} + … ≤ k−1 holds as an average of genuine k-APs of difference d, so x is LP-feasible with Σx_r = p·alpha. Hence LP(Z_p)/p ≥ alpha for every p. The conclusion in M3 is true; its "hence" reasoning is not the reason.

**A6. Fixing the proof of Theorem 1.**
- The admissible words form walks in a finite graph whose states are windows of width (k−1)D.
- Any long walk splits into simple cycles plus a remainder of bounded length. So the number of ones is at most (max cycle mean)·length + O(1), and the maximum is attained by repeating a best cycle, which is a periodic set.
- Alternatively, the potential certificate of Theorem 2 gives the upper bound directly.
- Continuity of density and periodic points in orbit closures are not needed (and are false in general).

*End of dossier.*
