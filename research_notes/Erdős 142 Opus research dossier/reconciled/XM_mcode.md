AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cross-model mapper "mcode", file prefix XMC), 2026-11-30 PT.

# XM · mcode-lab (MiniMax Code) mapped against our dossier

## 0. Scope, inputs, outputs

- **Inputs.** The inventory `X_mcode_lab.md` (378 claim rows; snapshot 2026-11-30 00:45 PT, with WP `796DEFAF…`, HANDOFF `151AA37C…`, checklist `545750FC…`). The current `mcode-lab/` was read without running anything (WP `409702B8…`, HANDOFF `D4AEC830…`, checklist `B719847A…`, `notes/REVIEW_REQUEST_ISSUE.md` `5A798E68…`). Our notes 00–24, 90, 91, C1, C2 and the `V_*` ledgers.
- **Outputs (this folder).**
  - `XMC_map.csv`: 393 rows. Rows 001–378 map the inventory rows C001–C378 one to one; rows 379–393 cover claims added after the snapshot.
  - `XMC_gaps.csv` (82), `XMC_conflicts.csv` (38), `XMC_nulls.csv` (13).
  - The CSVs carry no banner; this file is their digest.
- **Line numbers.** Map rows 001–378 cite lines of the snapshot files. Rows 379–393 cite the current files.
- **Verdicts.** agree 270; partly 36; disagree 14; error-in-model 41; new-to-us 7; unverifiable 25. Rows with a finding class: error 56, issue 22, concern 9, gap 8, bug 5, conflict 4, hole 1.

## 1. Version state

Other agents committed `mcode-lab/` and pushed it to the shared public repository; the last such commit is 830c244 (00:27 PT). After that, MCode changed the local copy:
- the WP, HANDOFF and checklist were modified between 01:48 and 01:53 PT;
- `notes/REVIEW_REQUEST_ISSUE.md` and five one-off scripts appeared, untracked (`_fix_pagecount.py`, `_patch_ledger.py`, `_patch_paper2.py`, `_patch_paper3.py`, `_split_claims_table.py`).

The public and local versions therefore differ. What the revision adds:
- WP §3.7, the "Roth-escape dichotomy" (Table 6), and bug B3;
- a HANDOFF "second pass": commit deb2ae8, claim row C11, a 12-page paper, FAIR wiring, a public review issue, and re-minted timestamps;
- checklist follow-ups now marked DONE.

**None of the inventory's 16 suspected-error items was fixed.** Table 1 still gives alpha(5,5)=4/5. The NEW labels, (F1), the Theorem 1 step (ii), the layer table, F3, and refs 11 and 13 all remain.

## 2. What MCode adds that our dossier lacked (adopted)

1. **alpha_{5,6} = 11/17 (XMC-C-046, C-254).** Our own exact code confirms it today (check A):
   - Bellman–Ford converges at 11/17 in 78 iterations on 7,316,300 states and 13,606,518 edges;
   - the control 16/25 does not converge;
   - the period-34 witness (22 ones) avoids every 5-AP of step ≤ 6.

   The value is absent from R–Z's 2010 table (the k = 5 column stops at D = 5), from Raff's 2009 thesis and from Zeilberger's 2024 addendum. Web and OEIS searches found nothing (XMC-N-002 to N-005). It is the only value that is new to our knowledge.
2. **Certified replications of (4,7) and (4,8) = 6/11.** The values are in R–Z's table. MCode gives the first potential certificate in this workspace, and our check K4 confirms both bounds (C2 had asked for this replication).
3. **The Roth-escape framing (XMC-C-379, C-380).** The unique optimal D = 12 orbit contains a 3-AP of step 13 (check E). Also sup_{p≥13} cap_3(Z_p)/p = 6/19 < 56/177. MCode left periods p > 60 open; we close the tail with an elementary argument (derived, unreviewed):
   - for 13 ≤ p ≤ 97, denominators force cap_3(Z_p)/p ≤ 6/19;
   - for p ≥ 98, cap_3(Z_p) ≤ r_3(p), and r_3(n)/n is at most 27/100 on [98, 211] (OEIS A003002);
   - for p ≥ 212, subadditivity over parts in [106, 211] finishes the argument.
4. **Cyclic-cap data and the bug B3 lesson.** cap_3(Z_14) = 4, cap_3(Z_18) = 5 and cap_3(Z_19) = 6, all by brute force (check D). Omitting the half-period difference gives 6 and 8, as MCode reports.
5. **Witness words for all 256 difference families** F ⊆ {1..8}. The exact densities were already in our C2 and match on 256/256; the per-family words are new to us.
6. **Terminology.** O'Bryant's r_{k,D}(N) counts sets with no k-term *polynomial* progression of degree ≤ D. We confirmed the definition and the symbol in his text (arXiv:0811.3057v3 p.3).
7. **JPPS, arXiv:2610.10433** (confirmed): a portal to the log-asymptotics of the probability that a random set has no k-AP. Our dossier had no entry.
8. **Reusable pitfalls.** NumPy boolean-mask `out=` writes to a copy; potential weights must be q·bit − p; even periods need the half-period difference.
9. **The minimal realising periods for D = 1..16** (3,3,4,9,9,9,9,9,10,11,12,177,19,19,19,19), and the point that a bounded-period sweep is a lower-bound device.
10. **The k = 5 subset counts I_5(24) = 7,316,300 and I_5(25) = 13,606,518.** They are not in OEIS; the k = 4 counts are already A066369.

## 3. Where MCode is wrong

We re-checked all 16 suspected errors in the inventory (§5 there) against primary sources, our own computations or our ledgers, and confirmed every one; our side withdrew none. MCode has withdrawn only two things: its follow-up 4 (a wider sweep) and the checklist's "not done" for the timestamps (XMC-X-024). The inventory's own slips are corrected in §8.

| Item | MCode | Correct, with evidence |
|---|---|---|
| Table 1, alpha(5,5) | 4/5 | **2/3**: Codex certificate; R–Z 16/24; C2 Howard; our check B. The word 01111 contains a 5-AP of step 5. |
| Novelty | (3,13..16), (4,7..8) and (5,6) are NEW | Only (5,6). R–Z 2010 (which they call "rigorously computed") and Raff 2009 list the others; the Codex certificate and V52 cover 6/19 for D = 13..18. |
| (F1) | r_k(N) ≤ N·alpha_{k,D} for all N and D | False: r_3(4) = 3 > 8/3. The correct form is C2 Corollary B, r_k(N) ≤ (1+D/N)·alpha·N. G1, G2, C1 and §6 inherit the error, because alpha_{k,D} ≍ r_k(D)/D within a factor k/(k−1). |
| Theorem 1, step (ii) | density is continuous; orbit closures contain periodic points | Both are false. The statement is true by the max-cycle-mean argument (C2 Lemma 2), and it is essentially Raff 2009 Cor. 2.9.4, which the WP does not credit. Rationality is R–Z's theorem. |
| Layer table L2, L3 | o(N/log N) for all k by Bloom–Sisask; 1/9 for all k | Bloom–Sisask covers k = 3 only. 1/9 is a k = 3 preprint; the refereed exponent is 1/12; the record is Raghavan v3. k = 4 is Green–Tao; k ≥ 5 is LSS; all-k #3 is OpenAI's Lean. GLM FINDINGS GR22 (the Grok seat) agrees. |
| F3 | a "concurrent dossier" mis-titled 2402.17995 | The mis-title is MCode's own: `git log -S` finds it only in its v0.1.0 white paper. |
| References | ref 11: GT Part I, PLMS 2017; ref 13 initials; refs 14–15 titles | Ref 11: the bound is Part III (Mathematika 2017), and Part I is PLMS 98 (2009). Ref 13: Christian, Zach, Laura, Lisa. Er80 and Er81 have different titles (01). |
| Pollard–Codex | bound "loglog X·(log X)^{1−α}"; f(s) = log(2s/r_k(2s)) | The bound is divided by (log X)^{1−α}, and f(s) = log(2^s/r_k(2^s)) (22; V22-19). |
| Quote date | "unattackable" said in 1980 | Er97c p.51, 1997 (01). |
| Doubling deficit | labelled conjectural | Unbounded is provable in two lines from r_k = o(N); only the liminf form is open (XMC-G-076). |
| Plateau | [13,16] | [13,18] (V52). |
| Codex critique | BL1, BL2 and I3 call the search "unsound" or lucky | Codex's check() builds an independent string graph and falls back to exact computation. Bounded search is *incomplete*, not unsound. |
| Independence | "three mutually independent routes" | M1 ports the Codex algorithm, and C1 reuses M1's graph. |
| §3.7 (F1) | D ≥ ⌊(p−1)/2⌋ ⇒ cap_D(Z_p) = cap_3(Z_p) | False for even p (p = 14, D = 6: 6 vs 4); the threshold is D ≥ ⌊p/2⌋. |
| Code | — | `frontier.json` ships empty frontier lists; `mcode_selftest.py` and `_fix_newlines.py` crash; `mcode_verify.py` (corpus copy) has no stage for the new values. |
| Checklist | A24 "< 40 KB"; R6 "every number is a real run"; "verbatim copies" | 48,007 B; Table 1 (5,5) matches no run; one copy is annotated. |

## 4. Unresolved disagreements and open items

- **Contradictions inside MCode's files:**
  - p ≤ 40 (Prop. 5, Table 4) against p ≤ 60 (§3.7);
  - the HANDOFF says the "claim ledger is untouched", but its second pass adds C11;
  - the checklist's Atlas ID header against its §1a.
- **Not checked on purpose.** Everything in the second public repository: the COMB-039 crosswalk, the tests, deb2ae8, the review issue and the timestamps. Reading it would put the account handle into external requests (XMC-N-011).
- **For the user to decide** (standards conflicts XMC-X-035 to X-037, and gaps G-064 to G-068):
  - MCode resolved the publishing dilemma (D2) itself;
  - it posted AI-authored public outreach (the review issue);
  - it re-minted the external timestamps;
  - personal identifiers and the account handle sit in public files;
  - a third-party manuscript is redistributed.
- **The ratio threshold depends on the source:** 65 (Raghavan v3), 513 (the Bloom–Sisask 1/9 preprint) or 4097 (refereed only; note 23's 2048 is superseded, XMC-X-018).
- **Unverified:** Pollard–Codex proof steps C216–C224, and MCode's r_k MILP tables (absent from the corpus).
- **New open question:** does 2r_k(m) − r_k(2m) tend to infinity (liminf)?

## 5. Provenance and attribution

- **Authors.**
  - MCode (self-declared "MiniMax Code"; the version "MiniMax 3.1 Pro" appears only in GLM FINDINGS X37) wrote the WP, HANDOFF, checklist, review request and the `mcode_*` and one-off scripts.
  - Codex wrote `finite_range.py`, `constraint_cores.*` and `certificates.json`, copied into `probe/`.
  - The research-packet author (inferred to be Codex) wrote `half_extension.*` and `verify_halves.py`.
  - Pollard and OpenAI Codex wrote the manuscript in `notes/`.
  - The atlas lane made the commits.
- **Copies count once.** Copies count as one piece of evidence with their originals (00 §(b)). Three JSON copies were LF-normalised and are no longer byte-identical.
- **Correlated checks.**
  - MCode's "independent confirmation" of the frontier compares its port of the Codex algorithm with the Codex lists.
  - Our independent checks (C2 Howard, the inventory reader's Bellman–Ford, XMC checks A, B, K4 and D) are separate code, but all of it is Claude-lineage.
  - No kernel check and no third-family replication exists. Agreement between models is not confirmation (00 §(d)); only the exact recomputations from our own code and the primary sources count.
- **Credit.** The D = 14..16 witness word is one of the three D = 13 orbits in the 2024 R–Z addendum. The cyclic-cap reformulation is in Raff 2009.

## 6. Key merge decisions

- **Adopted:**
  - alpha_{5,6} = 11/17, as numerical and exact (our recomputation), new to our knowledge;
  - (4,7) and (4,8) = 6/11, as certified replications;
  - the Roth-escape result with our tail closure (derived, unreviewed);
  - the cap_3 values; the O'Bryant glossary note; the JPPS portal; the code pitfalls;
  - the 256-family witness words.
- **Adopted with correction:** Theorem 1's statement (the proof is replaced and Raff 2009 credited); the plateau, as [13,18]; the m ≥ 65 remark, with its source conditions.
- **Not adopted:**
  - the (5,5) entry and every NEW label except (5,6);
  - (F1), G1, G2, C1 and the "shadow" framing;
  - the layer table, F3 and the faulty references;
  - "unsound" (we say "incomplete") and the independence claims;
  - the [conjectural] tag on the doubling deficit;
  - §3.7's (F1) threshold.
- **Open:** every second-repository claim, the r_k MILP tables, `roth_escape.json`, the Pollard–Codex proof steps, and the three standards conflicts for the user.

## 7. Checks run today (2026-11-30 PT)

**Computation.** Own code in the session scratchpad, exact integer arithmetic; the scripts are not in the project.

| Script (SHA-256) | Checks |
|---|---|
| `xmc_checks.py` (`19627b86…`) | A: (5,6) ≤ 11/17 with control and witness. B: (5,5) ≤ 2/3, control 13/20, the 01111 refutation. C: 31/98 is the smallest fraction between 6/19 and 56/177. D: cap_3(Z_p) for p = 14, 18, 19, with and without the half-period difference. E: the D = 12 word, read from our copy of the Codex certificate (`d2268688…`). F: the tail, from A003002 (`6efd1e6a…`); only n = 63 in [61, 211] has r_3(n)/n ≥ 56/177. |
| `xmc_checks_k4.py` (`0491bd5c…`) | (4,7) and (4,8) ≤ 6/11, with control 59/109 and the witness 00010110111. |
| `xmc_compare.py` (`1df632cc…`) | MCode's 256-family table against C2 (`d2fc6f15…`): 0 mismatches. The 13 and 19 lists equal Codex's. |

**Primary sources read today (10):**
1. arXiv:2610.10433;
2. arXiv:2406.12290;
3. arXiv:math/0509560 with Crossref 10.1112/plms/pdn030;
4. arXiv:0811.3057v3 (full text);
5. arXiv:2607.17746v1 (abstract and Question 7.1);
6. an OEIS sequence search (null) plus the A066369 b-file;
7. Raff's 2009 thesis PDF;
8. arXiv:0907.2831v2 (R–Z table and its rigour claim);
9. Zeilberger's ENDRE page;
10. web searches for 11/17 (null).

`git log -S` and `git status` were run read-only. Tools: WebFetch, alphaXiv, Tavily and WebSearch all worked. erdosproblems.com was not fetched (robots).

## 8. Corrections to the inventory (our lane)

- **V1 used a stale cached copy of /142.** It reported "edited 04 Apr 2026" and the old KM/GT/LSS sentence; cross-cutting C8 holds.
- **Raghavan's bound.** The inventory quoted only the abstract's (log log N)^{−1}; Theorem 1.4 of v3 has −1/6 (C3).
- **"Unique contributions" were overstated.**
  - Item 1: C2 already had all 256 exact densities.
  - Item 4: the witness word comes from the R–Z addendum.
  - Item 6: the k = 4 counts are already in OEIS.
- **Refs 14–15 were wrongly flagged looks-right.**
- **Can't-tell rows resolved:** C046, C079, C109, C129 and C139.

## 9. Limitations

- No mcode-lab or Codex code was run, and the second repository was not read.
- Pollard–Codex was checked only against note 22 and the V22 ledger.
- The Raff thesis reading rests on PDF text extraction.
- The tail closure and the Theorem 1 counterexamples are our own derivations and unreviewed.
- Every check here is Claude-lineage.
- **Deviation.** The `documentary` tag is not used: this role writes a map CSV, not a claims CSV.
