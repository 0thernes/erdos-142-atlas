AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, reader D2GD for the Grok seat), 2026-12-01 11:05 PT.

# X2 · The Grok seat's folder `grok-dossier/` between BASE and CUT

**Provenance of this delta.** The first edition of the dossier (finalized 2026-11-30 10:33 PT) was written by claude-fable-5-2 sessions. Fable's usage limit was reached on 2026-12-01, so this delta update runs under claude-opus-5-5 (triage, verification, merging, report, QA) with claude-sonnet-5-5 readers. This note is by a claude-sonnet-5-5 reader. Everything the Grok seat wrote is another model's file (unreviewed) and a lead, not a source; the checks below are mine, listed with what I ran.

## 1. Scope and cut-off

- Scope: `grok-dossier/` except `tsotchke-lab/` and `google-ai-verify/`, plus FINDINGS row GR214. 145 files (2,001,810 bytes), all added; none modified or deleted since BASE `d987d4dc2e`. 51 commits touch the scope between BASE and CUT `ee93511a59` (2026-12-01 18:19 UTC). The files were read at CUT with `git archive`; nothing in the repository was changed.
- The first edition never inventoried this seat (gap E142-G-1713). Only the 71 FINDINGS rows GR01-GR71 were mapped (XG2-C-444 to XG2-C-513, by the GLM-repo reader). This note is the first read of the folder itself.
- About 10 of the 51 commits (2026-11-30 22:23 PT to 2026-12-01 10:08 PT: prefix_cert, beta_ladder, lean-ci, the open-issues register and its generator) are in the style of another lane and edit Grok files. Every commit is under the owner's account, so the editing lane cannot be read from metadata (E142-G-0306 stands).
- After CUT, commits `e748e7a` and `247eb68` (GitHub runs of 18:35Z and 18:44Z) show grok-lean-core red; not read.

## 2. Delta inventory

| Group | Files | Bytes | What it is |
|---|---:|---:|---|
| root documents | 28 | 1,189,867 | white paper editions 1, 2.0, 2.1 (md and pdf, 0.9 MB); `OPEN_ISSUES_REGISTER.md` (171 KB, generated); `FINDINGS_PROPOSED.tsv` (R01-R71); `CONFLICTS_PROPOSED.tsv`; `resolutions.tsv`, `errata_status.tsv`, `open_issues_sweep.tsv`, `alex_only.tsv`; `ROUND4/5/6_PROGRESS.md`; `R3_RJ_REMARK.md`; `BETA_DECAY_GROK.md` and its script and JSON; `SEATS_TODAY.md`; `TSOTCHKE_MAP.md`; manifest; README |
| `white-paper-build/` | 23 | 118,382 | pandoc sources of edition 2.1 (frozen), references check, LC table |
| `beta_ladder/` | 10 | 36,677 | exact beta_3(D), D<=38, and beta_k(D) for k=4,5,6: witnesses, closure scripts, C searches |
| `lab/` | 44 | 404,277 | G1-G6 scripts and logs, `g2_k3..k6.jsonl` (326 rows), `verified_sat/` (312 cake_lpr rows), `prefix_cert/` (C++ producer, two verifiers), `r3_212/` |
| `lean-ci/` | 17 | 69,075 | Mathlib-dependent Lean proofs (A3, three_noPowerLaw, sandwich, Thm 5.5, Cor 5.9, fixed-index ratio), receipts, handoff |
| `lean-core/` | 5 | 18,955 | `GrokFinite.lean`, 70 `decide +kernel` theorems, core Lean only |
| `lean-coverage/` | 3 | 22,193 | 40-row coverage table of the paper's statements |
| `lasserre2/` | 3 | 3,918 | numerical order-2 Lasserre values n<=17 |
| `tools/` | 8 | 87,812 | R-row builder, open-issues generator, no-sorry gate |
| `pages/` | 4 | 50,654 | companion Pages generator, contributors list, CSS (added at ee93511) |

## 3. Advances the seat presents (and my verdict)

Nothing here bears on the asymptotics of r_k(N). All items are finite computations, certificates, formal checks of known mathematics, or variants. Importance 5 = changes our frontier tables or bottom line.

| # | Statement (with definitions) | Evidence given | Novelty claimed | My check | Imp. |
|---|---|---|---|---|---:|
| A1 | beta_3(D) exact for D<=38 (2/3, 2/3, 1/2, 4/9 x5, 2/5, 4/11, 1/3, 56/177, 6/19 to D=18, 8/27 to 26, 2/7 at 27, 8/29, 10/37 to 36, 10/39 to 38); beta_4(D) exact D<=21 (incl. Roth escapes 27/56 at 11, 33/70 at 12-13); beta_5(6)=11/17; beta_6(1..4). beta_k(D) = lim f_{k,D}(n)/n, f = most ones in a 0/1 word of length n with no k ones at x, x+d, ..., x+(k-1)d for 1<=d<=D | periodic witnesses plus strict-prefix closure (`beta_ladder/`) | "new as far as we can tell" beyond RZ 2009 (D>17, k=4 D>8); priority unverified | Independent C++ closure of my own: every maximum score M_D and every state count identical (D=27: 79,685; 28: 285,079; 29: 549,177; 37: 2,978,198), all 59 witnesses cyclically legal. Closes our report's "D=27 unchecked" cell and gives a third route for beta_5(6)=11/17 | 4 |
| A2 | Sorry-free Lean proofs of our `FV142A.exists_free_not_summable` (step A3, block gluing) and `FV142V.three_noPowerLaw`, and `variants_lower_of_erdos3` (Erdos #3 statement implies r_k = o(N/log N), k>1) | `lean-ci/proofs/GrokFV142A3.lean`, `GrokFV142Variants.lean`; CI run 46709847934 (rc 0, 0 errors, 0 sorry, 0 sorryAx) | no (handoff to us) | Statements diffed against our files: identical. Proofs read: sound (gluing along every third dyadic scale; Roth plus Behrend). Not kernel-run here: no Mathlib, no downloads allowed | 4 |
| A3 | Fixed-index ratio: from the two published estimates (as Lean hypotheses) some fixed j in [3,4096] has r_j/r_{j+1} small on a set of N of upper density >= 1/4094; pointwise min_j r_j/r_{j+1} <= (r_3/r_{65})^(1/62) | `GrokFixedIndex.lean`, `GrokCor59.lean`; commit 10c1702 (another lane) | no ("priority is the atlas's") | Same statement and constants as our ledger E142-C-0789/0790/0781; thresholds 65, 513, 4097 recomputed. The Lean file is the first kernel-level check of a dossier-derived theorem (conditional). Not independent as mathematics | 3 |
| A4 | 312 of 312 nontrivial UNSAT rows for the finite upper bounds (k=3 N<=77, k=4 N<=67, k=5 N<=102, k=6 N<=80) re-checked by drat-trim then LRAT then cake_lpr | `lab/g2_k*.jsonl`, `lab/verified_sat/results.jsonl` (hashes and logs only; CNF, DRUP and LRAT files deleted) | no | Own parse: counts 75/64/98/75, all `s VERIFIED UNSAT`, hash flags true, 326 witnesses valid k-AP-free sets matching OEIS, 16 empty proofs, 66,721,254 proof lines. Not replayed (no cake_lpr) | 2 |
| A5 | Theorems 5.3-5.5: sandwich max r_3(n)/(n+D) <= beta_3(D) <= min_{m<=2D+1} r_3(m)/m; finite certificate inequality; no power law | proofs plus Lean (5.3, 5.5 partly) | "likely folklore" | Proofs read; exact check D=1..51 (no violation; lower side tight at 3 cutoffs, upper at 2; D=51: 32/173 <= 3/13 <= 27/103); 29 exact n<=44, 59 at n=211; fit table to four digits | 2 |
| A6 | beta_4(22) <= 13/31, 18/43, 23/55 (three agreeing programs) | `lab/prefix_cert/` | computer-assisted | Superseded by exact 16/39 (other lane, 2026-12-01 09:38 PT); not rerun; two of three programs share an author and one had a 32-bit bug | 2 |
| A7 | Behrend dimension-rounding identity: extra loss ln2 delta^2/(d*+delta) <= 0.1020148/sqrt(ln N); the "ripple" is false | paper proof | "new as a refutation" | algebra and constant re-derived | 2 |
| A8 | First-round SA = 4N/7; U(N)<N/2 for N>=17; limit <= 0.47450945 (N=26); order-2 Lasserre numerics | certificates by Astra, Neon, Grok (tsotchke-lab, out of scope) | "new as far as we can tell" | arithmetic exact (own); certificates not rerun. Relaxations only | 1 |
| A9 | Top-coefficient log-concavity fails at N=58,59,63,64,65,74 (N<=92); Heisenberg/abelian order 64; Maker-Breaker thresholds | counters, MILP, solvers | data <=70 known | own counter matches rows 58-66 and 71; own solver gives MB 5/10 (k=3) and 13/17 (k=4, N<=18) | 1 |

## 4. Claim highlights

- **Literature facts read today.** arXiv 2603.27045v3: the abstract prints exp(-c log^(1/6) N loglog^(-1) N), Theorem 1.4 gives exp(-Omega(log^(1/6) N loglog^(-1/6) N)); the seat's CP16 and our report both cite Theorem 1.4. Bloom-Sisask arXiv 2309.02353: one version, no journal reference; a Crossref title query finds no journal record. The OEIS licence is CC BY-SA 4.0 (E28 correct).
- **Numbers recomputed.** Behrend 2.354820, EHPS 2.220039, 555tery 2.219010 (agree). Ten per-site Sherali-Adams decimals are the upward 6-place roundings of the certified fractions; 56/177 - 6/19 = 2/3363; 27^11 = 5,559,060,566,555,523; r_3(100), r_3(150), r_3(211) = 27, 35, 43; min over a of r_3(a)+r_3(212-a) = 44 at a=1 and 211 only.
- **Kernel check I ran.** `lean-core/GrokFinite.lean` (70 theorems, `decide +kernel`) compiles under Lean 4.35.0 with warnings as errors (2 min 4 s, no output); `TamperMustFail.lean` is rejected with a kernel mismatch. The finite values it states match my brute force (r_3 N<=12, r_4, r_5 N<=11; Proposition 5.16 for k=3..8, all N<=2k).
- **Own exact replays.** Strict-prefix closure (own `sp.cpp`): beta_3 D=1..38 and beta_4 D=1..21, beta_5(5), beta_5(6), beta_6(1..4) closed at the stated density with the stated maximum scores; the C-only rows beta_4(12), beta_4(13) at 33/70 (M=278) also close. Top-coefficient counts: ten rows agree.

## 5. Status changes for our registers

| Our id | Held | After the delta |
|---|---|---|
| E142-G-1713 blindspot, Grok seat not inventoried | open | covered by this note and D2GD files (fixed 2026-12-01); later lanes still unread after CUT |
| E142-G-1632 blindspot, Grok lab DRUP certificates | open | answered: 312 rows, hashes only, proofs not shipped; cake_lpr log; partly fixed (not replayed) |
| E142-G-1283 / G-1305 / G-1316, no certificates for A003003-5, no certified pipeline | open | partly fixed: g2 and verified_sat cover k=4 N<=67, k=5 N<=102, k=6 N<=80; trusted base is the unverified CNF encoder |
| E142-G-1592 hole, k>=65 separation depends on Raghavan | open | Grok states the dependency (R3_RJ_REMARK, Lean hypothesis); atlas row B028 unchanged (E142-G-0379 stays open) |
| E142-G-0036 error, D1+D2 "cleanest route" | open | Grok resolution CP03 matches ours; ATLAS.md:188 and :478 still carry the text at CUT; open |
| E142-G-0060, G-0061, G-0427, G-0428, G-0429 (errors inside GR16, GR17, GR15, GR48, plan-mode counts) | open | no `Corrects:` row and no text change in the delta; open |
| E142-G-0306, G-0746, G-0749 (attribution, correlated verification) | open | evidence added: mixed authorship in grok-dossier; the beta_4(22) agreement is correlated; open |
| report 3.7 cell "beta_3(27) in [2/7, 25/86] (unchecked)" | unchecked | exact 2/7: Astra, Grok seat and this reader (computer-assisted); update the cell |
| E142-C-1634 (no dossier-derived theorem has a kernel check) | confirmed | GrokFixedIndex is a conditional kernel-level check of E142-C-0789; relax the sentence |
| FV drafts: A3 and three_noPowerLaw sorries | unproved | proofs available (A2); apply after a local Mathlib build |
| conflicts E142-X-006, X-117, X-166, X-555 | resolved | Grok's CP03, CP14 (adds k=4: 13 and 17), CP02, C01/CP04 agree; no change |

## 6. Errors, overclaims, stale facts (mine)

1. `pages/build.py` (index and dossier pages) prints Behrend's constant as 2*sqrt(ln 2) = 2.35482. The decimal is right; 2*sqrt(ln 2) is 1.66511. The formula must be 2*sqrt(2 ln 2). Not deployed.
2. The same file labels Bloom-Sisask 1/9 "verified refereed" (copied from BOUND_ZOO B003). It is an arXiv preprint; the seat's own E26 says so. The row title is also garbled.
3. `contributors.json` merges two Claude lanes (opus-dossier, Antigravity; and our notes, report and computation) and gives ours a platform it has no evidence for. Neon's platform is stated three ways in three files.
4. Stale beta_4(22) windows inside Grok-owned files: prefix_cert README ("remains open"), GrokFinite docstring ([11/27, 23/55]), edition 2.1 Table 2 ([11/27, 7/16]). The density is 16/39.
5. "312/312 verified by a formally verified checker": true of one logged run; the proofs and CNFs are deleted and the encoder is unverified. Label: reported (log).
6. Lean coverage: "proved 8" includes other lanes' Lean; T5.5 "proved" covers only log beta/log D -> 0; `Stmt_Prop5_8` is unconditional although documented as conditional.
7. Personal data: the owner's full name and ORCID in editions 1-2.1, `00_front.md`, `alex_only.tsv`, the Pages files; a local user-profile path in the OI12 row; a Windows drive path in `TSOTCHKE_MAP.md`. I copy none of it. GR214 asks us to put the director's name in our site credit: a decision for the owner.
8. Licence: `REUSE.toml` overrides only one OEIS path; OEIS b-file copies in `erdos142-opus-computation/data/oeis/`, `verify_rerun/data/oeis/`, `delta_d2rb/oeis/`, `opus-dossier/data/` and `grok-dossier/lab/` sit under the aggregate Apache-2.0 label although they are CC BY-SA 4.0. Three of those paths are ours.
9. BOUND_ZOO B003, B006 (exponent 5), B035 still carry errors the seat reported on 29-30 Nov (OI22).
10. CDN scripts (KaTeX 0.16.21, mermaid@11) without integrity attributes.

## 7. The seat's own open issues, kept

All of these are carried in `D2GD_gaps.csv` with their IDs in `origin`: sweep items OI03-OI08, OI30, OI32 (errors in other lanes' files); OI09, OI25 (canonical paper, licence; marked fixed or accepted); OI12-OI15 (the I: drive); OI22 (126 GR rows open); OI26, OI27, K1-K7 (no human review, unrefereed inputs); AX01-AX09 (owner-only: DOI, Software Heritage, ORCID, timestamp, expert review, email to Raghavan unsent, signed tags); Q1-Q15 open questions; P1-P4, B1-B6, D1-D5, G1-G7; round-6 items B1-B8, C1-C6, D1-D10, E1 "not started"; no Lean checker for relaxation certificates; r_3(212) runs without proof output.

## 8. Process and meta notes

- Evidence order followed: arXiv pages and the OEIS agreement read today; CI log read through `gh` (read-only); own kernel run for the core-Lean file; own exact recomputations (C++ and Python, scripts kept in the scratchpad, not in the repository).
- Not done: Mathlib kernel checks (no toolchain, no downloads); cake_lpr, drat-trim, SDP replays; the 3/13 and 16/39 closures (hundreds of millions of histories).
- Grok's replay of beta_3 D<=38 and mine use the same method (strict-prefix positive language), so agreement shows the code is right, not that the method is; the method's proof (Lemma 5.2) I read and accept.
- Many Grok findings repeat what the GLM-repo reader already mapped (R01-R71); I did not re-map them one by one.
- Firecrawl credits ran out during the work; WebFetch and arXiv pages were used instead.
- Date and time stamps are Pacific Time.
