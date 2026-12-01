Table: Every conflict whose source row is not closed, with the v0.4.0 decision. Sources: conflict files, `grok-dossier/resolutions.tsv`.

| id | type | register status | decision |
|---|---|---|---|
| C01 | range/strength | decided | Keep both: the paper headline is paper-only; the Lean bound is kernel-checked and weaker than the headline but stronger than Green-Tao (k=4) and LSS (k>=5). See CP04. |
| C02 | status | decided | Keep both: the informal problem is open; the formal statement exists in Lean with answer := sorry. |
| C06 | strength | decided | No D-flow exponent is claimed anywhere; the D<=13 fit cannot discriminate (AGENTS.md). Extend D before any claim. |
| C07 | logic | decided | The Lean answer := sorry is the open problem, not a defect; the formula-class and vacuity proofs bound what a meaningful answer is. |
| CP01 | status | decided | Lower label wins (MERGE_PROTOCOL 3): Raghavan 1/6 is 'reported' until a human digest of v3. Residual: B03's label in scripts/gen_tables.py (atlas owners). |
| CP02 | value | decided | Grok G5 is right: liminf 1 and limsup 1.548563 are both correct and the limit set is the whole interval, so 'two limits' should read 'liminf/limsup'. Residual: C26 wording (atlas owners). |
| CP03 | strength | decided | D1 is a reformulation of O-C1 via the sandwich beta(D) <= delta(L_D) <= (1+D/L_D) beta(D); D-flow numerics are not independent evidence for O-C1. |
| CP04 | strength | decided | State the strength lattice: paper-only headline > OpenAI Lean bound > LSS (k>=5) and Green-Tao (k=4). |
| CP05 | convention | decided | Tier by artifact: kernel-checked Lean statements are tier P for what they prove; AI-generated prose is tier S or W and labelled AI-generated. |
| CP06 | convention | decided | AGENTS.md (ten classes, nine labels) wins inside the repo; P2 section 3 carries the crosswalk to the playbook's six classes. |
| CP07 | convention | decided | Score only post-dedupe canonical claims; seat charters' fixed points apply after dedupe. |
| CP08 | convention | handed off | seats/MERGE_PROTOCOL.md text should match the file header and the passes actually listed; protocol owners edit it. |
| CP11 | range | decided | C04 is restricted to in-repo archives: external DRAT/LRAT certificates exist (Ergezer 2606.04016), and Grok's DRUP logs are in the repo. |
| CP13 | strength | decided | 'Commutation of the three flows' is a metaphor except the N/D sandwich, which is a theorem. |
| CP14 | range | decided | Keep both move orders (Maker-first 5, Breaker-first 10 for k=3) and add k=4 (13, 17). |
| CP15 | convention | decided | Pin formal-conjectures to the upstream SHA d0fda09, not the fork commit b33be91. Residual: the pin lines in FORMALIZATION.md/ATLAS.md (owners). |
| CP16 | strength | decided | Cite Raghavan Theorem 1.4 ((log log N)\^{-1/6}); the abstract form is weaker. |
| CP17 | strength | decided | Cite Cao Theorem 1.4 (exp(O((log k)\^6 log log k))); the abstract form is weaker. |
| MCC01 | status/range | decided | Not a mathematical contradiction: beta_3(D)=8/27 for 19<=D<=26 rests on the Neon solver, an independent Rust verifier and a C++ check (computer-assisted); the canonical lab's own D=19 run failed. ATL… |
| MCC03 | convention | decided | Same words, different objects: O'Bryant's r_{k,D} is not the difference-bounded quantity; reserve alpha_{k,D} for the latter (P3 notation table). |
| CP18 | label | decided | Relabel the state identity 'derived' (ATLAS 3.5 proof); residual label edits are the owners'. |
| CP19 | logic | fixed | lab/dedupe.py now reads seats/CONFLICTS.tsv (read_conflict_register). |
| CP20 | convention | fixed | Fixed at v0.3.6: .gitignore un-ignores evidence logs. |
| CP21 | convention | fixed | Fixed at v0.3.6: just clean removes caches only. |
| CP22 | value | decided | Closed by derivation (GR90): cap_3(Z_p)/p <= 8/27 < 6/19 for p >= 20. Residual: the mcode white-paper sentence (MCode lane). |
| CP23 | logic | handed off | lean/Erdos142Patched.lean comments say 'single sorry' and 'truncation is harmless'; there are two sorries and the truncation is not RelOne-related. Owners fix the comments. |
| CP24 | version | fixed | Tags v0.3.5, v0.3.6, v0.3.7 and v0.4.0 exist with GitHub Releases; VERSION is 0.4.0. |
| CP25 | value | decided | Grok's resolution adopted: A3 is refuted at the construction level; T4 stays open. Residual text: Google-AI lane (edits pending on Z:). |
| CP26 | citation | decided | Describe EHPS from the paper; the digit-weight search is an unrelated idea. Residual text: Google-AI lane. |
| CP27 | value | decided | Relabel #6 as answered asymptotically; keep the exact disjoint values. Residual text: Google-AI and Codex lanes. |
| CP28 | logic | decided | Drop the caution: the order of magnitude of r_3 is unknown. Residual text: Google-AI lane. |
| CP29 | status | decided | Upgrade to verified (status fetched, text matches). Residual text: Google-AI lane. |
| CP30 | provenance | decided | Repoint 'GA01-GA10' to GR88, GR97-GR118. Residual text: Google-AI lane and Astra appendix. |
