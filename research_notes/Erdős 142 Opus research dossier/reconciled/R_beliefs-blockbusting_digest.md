AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, beliefs-blockbusting reconciler), 2026-11-30 PT.

# R · Beliefs, heuristics, abduction, games and conceptual blockbusting: reconciled digest (prefix BG)

This banner and author line also cover the four CSV files of this cluster: `BG_claims.csv`, `BG_gaps.csv`, `BG_conflicts.csv` and `BG_nulls.csv` (same folder). Paths are relative to the project root. Nothing here is a proof of #142; the problem is open.

## 0. Scope, inputs, method

**Scope.** Expert beliefs about where r₃(N) sits between the bounds, heuristic arguments, abduction (hypotheses, credences, Bayes factors), game theory (positional games, number-on-forehead games, minimax, prize and swarm incentives), and the 52 "conceptual blockbusting" ideas of note 12.

**Inputs read in full:** notes `08b_heuristics_beliefs_abduction_game_theory.md` and `12_conceptual_blockbusting_divergent.md`; ledgers `V_beliefs-games.md` (111 rows) and `V_blockbusting.md` (95 rows); `00_user_playbook_standards.md` §0 and §(a). **Read by section or keyword:** `90_completeness_critique.md` (§0–§9 on these topics), `91_subproblems_attack_plans.md` (index, SP-04/07/08/15/16/18–20/24–30/38–43/48–57, §2–§6). **Targeted reads for cross-cutting items:** note 24 and `V_extra-construction-frontier-compute.md` (wall, crossovers, GGK), notes 21–22 (2026 belief data), and the GLM atlas `FINDINGS.tsv` (other models' file: leads only, cited by row ID).

**Outputs (rows):** claims 206 (101 confirmed, 64 corrected, 8 refuted, 20 unverified, 13 not-checked); gaps 146; conflicts 53; nulls 24.

**Evidence order applied:** primary source read today > exact recomputation from pinned code > ledger verdict > later note (21–24 over 08b/12) > earlier note > other models' files (leads). Ledger-vs-cross-cutting disagreements are recorded as conflicts, never silently resolved.

**Spot checks re-run today against primary sources (2026-11-30 PT)**

| # | Claim checked | Source read | Outcome |
|---|---|---|---|
| SC1 | Raghavan's bound, versions and setting | arXiv:2603.27045 abstract pages v1–v3; v1 and v3 PDFs (alphaXiv reader) | All abstracts: A ⊆ {1..N}, exp(−c(log N)^{1/6}(log log N)^{−1})N. v1 Thm 1.4: A ⊆ Z/NZ, N odd, same −1 form. v3 Thm 1.4: A ⊆ {1..N}, exp(−Ω((log N)^{1/6}(log log N)^{−1/6}))N. Thm 1.3 (both versions) restates Bloom–Sisask's 1/9. Thm 1.5: prime q ≥ 3, exponent 1/5, "not a new result". §2.2: unclear whether Bohr-set increments can reach 1/2 − o(1). No journal-ref. |
| SC2 | Bloom–Sisask exposition 1/11 vs 1/12 | arXiv:2302.07211 v1, v2, v3; msp.org ENT 2 (2023) 15–44 | v1 (14 Feb 2023) and v2 (1 Apr 2025) abstracts: 1/11. ENT published version (received 20 Feb 2023, revised 21 Nov 2023, published 31 Dec 2023) and v3: 1/12. The refereed exponent is 1/12. |
| SC3 | Green–Sawhney density-increment barrier | arXiv:2411.17448v2 §9 (alphaXiv reader) | Prop 9.1: the authors read it as "the density increment method cannot give a bound ... superior to s(X) ≪ X exp(−c(log X)^{3/4})", for square differences; Thm 1.1 achieves X exp(−c₀√log X). Not √log; not all methods. |
| SC4 | Schoen–Shkredov exponent | arXiv:1106.1601 abstract | 1/7 − ε (08b copied 1/6 − ε from a survey). |
| SC5 | GGK survey status | arXiv:2501.01634 abstract page | v1 only (3 Jan 2025); no erratum for the Thm 4.18 statement error. |
| SC6 | EHPS venue | arXiv:2406.12290; author homepages; web search | v1 only, no journal-ref; "Duke Mathematical Journal, to appear" on the Sauermann (Bonn) and Elsholtz (TU Graz) pages; no DOI found. |

**Own computation (exact, not in the notes).** Maker–Breaker 3-AP game on [N], full game tree with memoisation, N = 3..13: Maker moving first wins exactly for N ≥ 5; moving second, exactly for N ≥ 10 (`numerical`, exact; script SHA-256 a54c274b…859b, output 151e20fc…9a15, Python 3.12.10; scratchpad only). It agrees with GLM atlas rows GR41/GR68 (leads). Constants and thresholds quoted below were recomputed in a scratchpad script, not typed by hand.

**Deviation recorded (as instructed):** claim_tag `documentary` is an addition to 00 §(a). Dedup keys write `§` as `s` and use `k=-` where k does not apply.

## 1. Canonical corrected picture

### 1.1 The window the beliefs are about (k = 3)

Write L(N) = log(N/r₃(N)) and θ(N) = log L / log log N.

| Fact | Value | Tag | Source |
|---|---|---|---|
| Refereed window | 1/12 ≤ liminf θ ≤ limsup θ ≤ 1/2 | paper proof, peer-reviewed | Kelley–Meka FOCS 2023 (arXiv:2302.05537v6); Bloom–Sisask ENT 2023 (doi:10.2140/ent.2023.2.15); Behrend 1946 |
| arXiv-only floor | liminf ≥ 1/9 | paper proof, preprint (arXiv v1) | arXiv:2309.02353 |
| Unrefereed record | liminf ≥ 1/6 (exponent 1/6 − o(1)) | paper proof, preprint (arXiv v3) | arXiv:2603.27045v3 Thm 1.4 |
| Cost exponent e = 1/β | [2, 12] refereed; [2, ≈6] if Raghavan holds | derived | above |
| Lower constant, natural log (base 2) | Behrend 2.354820 (2.828427); EHPS 2.220039 (2.666539) | numerical | arXiv:2406.12290v1 |
| Newer constant claims | 555tery any C > 2.219010 (GitHub, unrefereed, not replayed by us); Strjker ≈ 2.219927 (weaker) | reported | cross-cutting C5 |
| Pending claim | Kıral: r₃ ≤ CN exp(−c(log N)^{1/6}) (AI-generated, unrefereed); only its Thm 4.9 counterexample was checked | reported | cross-cutting C4 |
| Exact values | r₃ known to N = 211 (r₃(211) = 43); r₃(212) ∈ {43, 44} | documentary | OEIS A003002; arXiv:2606.04016 |
| Numerics at N = 10¹⁰⁰ | Behrend main term 3.03e−16, EHPS 2.34e−15; Raghavan's bound ≥ 0.155 for c ≤ 1 | numerical | arXiv:2406.12290v1; arXiv:2603.27045v3 (V_blockbusting M33) |

"Behrend shape" has two senses: exponent exactly 1/2 (open) and quasi-polynomial (settled by Kelley–Meka). Every row says which.

### 1.2 Dated belief record (paraphrases; documentary unless noted)

| Date | Who | What they said (paraphrase) | Status |
|---|---|---|---|
| 31 Jan / 1 Feb 2009 | Gowers (comments on Kalai's 2008 post) | Triangle-removal construction reproduces Behrend's bound; an unwritten Freiman-type route | located by V_beliefs-games C08 (08b had "not located") |
| Mar–Apr 2009 | Kalai's poll (interim) | Roth: 7 near Behrend vs 8 for N/(log N)^c; caps: 8 of 11 for (3−a)ⁿ | confirmed; final results only as an image |
| May 2011 | Green (MO 64211) | No better example is the main reason to believe Behrend; sharpness claims "tenuous" | confirmed |
| 2015 | Gowers survey | Nobody knows Behrend vs Sanders; weak evidence only | confirmed; two numeric slips inside (see §2) |
| Mar 2023 | Quanta (Green, Sisask, Bloom, Tao) | Bloom: people had begun to think Behrend near the truth | confirmed |
| 2023 / May 2025 | Bloom–Sisask exposition v3 | Expect ≈1/7 as the limit of these methods; 1/3 (perhaps 1/4) for Bohr increments; 1/2 the distant goal | **expectations, not theorems** |
| Jul 2024 | Kalai | Many believe exponent 1/2; he *does not know* whether anyone took 2√2 as the truth | corrected ("doubts" was wrong) |
| Jul 2024 | Hunter (comment) | Rankin exponent 1/⌈log₂k⌉; unproved constant improvements for all k | confirmed as a remark |
| 2024 (kept Dec 2025) | Green, Problem 9 | "I respectfully disagree" that Kelley–Meka essentially resolved r₃ | confirmed; not restated in 2026 |
| 2024 | ITCS paper (Hambardzumyan et al.) | Suspect large NOF improvements, i.e. corner-free sets beyond Behrend | confirmed; the clearest published dissent (corners) |
| 2025 | JLLOS (corners) | Their methods cannot approach 1/2 | confirmed |
| Jan 2026 | Green, JLMS | Might have guessed Behrend's constant was sharp; EHPS a real surprise | confirmed; his "2.218" is a slip for 2.2200 |
| Mar–May 2026 | Raghavan §2.2 | Unclear whether Bohr increments can reach 1/2 − o(1) | confirmed (SC1) |
| Jul 2026 | Bloom (forum, second-hand via note 22) | No reason to expect an asymptotic to exist | not re-read (robots.txt) |
| Aug 2026 | Forum user jleng01 | Why expect an asymptotic beyond a subsequence? | confirmed; identity of the account unverified |
| Nov 2026 | Sabatini (arXiv:2611.14464, via note 21) | "it seems a common belief" that Behrend is the right order | lead; missing from 08b |

**Reading.** Prominent experts leaned to exponent 1/2 from 2009; "common" only by 2023–24 (V_beliefs-games M33). The only belief data with a track record is the 2009 poll: its cap-set majority was right, its Roth plurality was refuted by Kelley–Meka, and its Roth minority survives. "Behrend is sharp" has no published model (GLM atlas S10, lead); it is folklore.

### 1.3 Heuristics: what survives

| Item | Corrected status |
|---|---|
| F1 robustness (78 years, 1946–2024) | true; first break was Hunter's preprint of 29 Jan 2024, merged into EHPS |
| F2 fixed-block products keep exponent 1/2 | true in the EHPS template; beating 1/2 needs μₙ → 1 **or** a smaller level-set loss (M19) |
| F3 related equations | Schoen–Shkredov is 1/7 − ε (SC4); Schoen–Sisask 1/7; Ruzsa's equation lower bound now N^0.5608687 (Hametner–Solymosi, preprint) |
| F4 shape matching; F5/A8 cap-set lesson | true but **non-discriminating** between exponent 1/2 and (1/6, 1/2) |
| F6 ideal-increment coincidence | numerology; inequalities were backwards in 08b, conclusion survives (M20) |
| F7 "1/3 cap" derivation | fails: Raghavan's radius control removes the mechanism; the 1/3 figure is an expectation (M21) |
| A2 EHPS surprise; A5 TCS dissent | true |
| A4 "theorems about methods" | **none exist for 3-APs**; nearest proven barrier is Green–Sawhney's (log X)^{3/4} for square differences (SC3) |
| A6 random/structured | random deletion gives ≈0.77√N, not N^{1/3}; base-3 N^0.6309; Behrend N^{1−o(1)} |
| A7 "stuck beliefs falsified" | a list of hits; no base rate; counter-instances (Warren Smith 2010, retracted; Green's W(3,r) reversals) |
| A10 W(3,r) | Green's W(3,r) is the off-diagonal two-colour number, not an r-colour r₃; "belief cluster" rests on one remark |

### 1.4 Abduction: the corrected structure

- **Partition over (θ_lo, θ_hi):** H1 θ* = 1/2; H2 θ* ∈ (1/6, 1/2); H3 θ_lo < θ_hi (no exponent; not excluded by any known inequality, M10); H4 θ* = 1/6; H5′ θ_lo ∈ [1/12, 1/6) (possible only if Raghavan fails). **Meta-variables, not hypotheses:** P(Raghavan's proof has a gap) and independence (θ* = 1/2 and r₃ ~ F are Π₃; M17).
- **08b's credences** (one model's speculation, 2026-11-29): H1 0.60, H2 0.28, H3 0.04, H4 0.03, "H5" 0.02, H6/other 0.03. Not a partition; prior unstated; not independent evidence.
- **Bayes arithmetic, recomputed:** the ten factors multiply to 3.3278, i.e. 0.769 only at an unstated 1:1 prior. E3, E5, E6 do not discriminate (both H1 and H2 are quasi-polynomial), and E7 has the wrong sign. Without E3/E5/E6 the product is 1.790 (0.642); with E7 also neutral, 2.106 (0.678). H1 does **not** predict the corners exponent (M18), and a sub-1/2 construction refutes H1 without confirming H2 (M15).
- **Value of information (survives):** only an exponent-1/2 upper bound or a sub-1/2 construction moves H1 against H2; exponent progress below 1/2 barely does.
- **Constant:** P(c* = Behrend's 2.3548) = 0 (EHPS). 08b's 0.1 on c* = EHPS's 2.2200 drops to 0 if 555tery holds.

### 1.5 Game theory

- **Positional games.** Beck: (W*(n))^{1/n} → 2 and 2^{k−7k^{7/8}} < W*(k) < k³2^{k−4} (cite Beck 1981 via arXiv:1711.07251, not 2309.09145). The AP achievement number on [N] is (1+o(1))log₂N, **half** the random-play value 2log₂N; W*(k) ≈ 2^k matches the Local-Lemma scale. Biased game: W_t(k)^{1/k} → t+1; threshold bias Θ(n^{1/(k−1)}), reached by uniform random Maker. Exact k = 3 thresholds: 5 (Maker first) and 10 (Breaker first).
- **Avoider–Enforcer.** In the (1:b) 3-AP game the threshold bias is at least N/r₃(N) − 1 (pigeonhole). "Strategic r₃" is uncomputed anywhere.
- **Number-on-forehead.** Exactly-N complexity lies between (log N)^{Ω(1)} (JLLOS 2025) and O((log N)^{1/2}) (Behrend via Chandra–Furst–Lipton). "Behrend sharp for corners" means L_corner = Θ(√log N), a constant-level statement; for corners the constant already fell from 2.828 to 2.402 (Linial–Shraibman) and 1.822 (Green), base 2.
- **Minimax and duality.** Gowers' Hahn–Banach decompositions and RTTV are real; reading Kelley–Meka spreadness as "literally minimax" is an analogy (M28); LP duality certifies only the useless fractional value (≥ 2N/3).
- **Incentives.** The $10000 prize (site; payer the Combinatorics Foundation) is negligible next to expert-years; priority and verification drive behaviour. The Oct 2025 GPT-5 episode shows literature search relabelled as problem-solving. No formal incentive model exists (90 H3).

### 1.6 Blockbusting (note 12): survives / fails

| Survives (with corrections) | Fails or corrected |
|---|---|
| Diagonal model Z_p^n, ln p ≍ n: r₃/|G| = exp(−Θ(√ln|G|)); optimising reproduces 2.35482 and 2.22004 (novelty unchecked) | "3-AP-free sets have doubling ≍ 1/δ" (refuted; open for near-extremal sets; literature exists: Freiman, Ruzsa, Sanders, Henriot, Elsholtz–Ruzsa–Wurzinger 2025) |
| Torus-slice wall C ≥ 1.17524 (base 2: 1.41160): Hunter's Jan 2024 barrier, proved by note 24 for fixed-block slices; θ ≥ 2 forced | "The F_p^n polynomial method caps the best integer method" (false in general) |
| k/ln N → ∞ gives r_k ~ N; ⌊N/k⌋ ≤ N − r_k ≤ (2+o(1))N ln N/k; Korsky's √N scale; Fox–Hunter density 1/3 at k = o(log N) | r₁ = 0 (wrong: r₀ = r₁ = N in formal-conjectures; r₂ = 1) |
| Supersaturation and W(3;r) live in the same window ((ln·)² to (ln·)^{6+o(1)}) | I-19 "equivalent to Behrend-sharpness" (sufficient, not equivalent) |
| r₄'s best published construction is EHPS's 3-AP-free set | "Extremal sets are not self-similar" (only optimised Behrend sets) |
| Precision ladder: r ~ F needs log(N/F) to within additive o(1); ln r₃ ~ ln N is already known | "Complex k is a 3-AP in Z[i]" (it is a Gaussian corner) |
| Lean loophole: answer := r closes `erdos_142` (generic answer-sorry convention) | Exponent chain with 1/11 and "convergence process" |
| S-unit hosts allow positive density; finite windows cannot prove o(N) (proof: S + 2mZ) | "Pure L² provably stalls" (no theorem; Bloom–Sisask 2020 broke the barrier) |

## 2. Corrections (note claim → corrected claim → evidence)

| Note claim | Corrected | Evidence |
|---|---|---|
| 08b: "theorems saying proof paradigms cannot reach 1/2" | none for 3-APs; expert expectations only | V_beliefs-games M22; SC3 |
| V_beliefs-games M22: Green–Sawhney barrier is √log | (log X)^{3/4}, square differences, long-progression increments | 90 C-07; SC3 |
| 08b, 12: Bloom–Sisask 1/9 [PROVEN] | arXiv-only preprint; refereed floor 1/12 | cross-cutting C2; SC2 |
| 08b: v1 1/11, v3 1/12 (reason unknown) | v1 and v2 1/11; ENT 2023 and v3 1/12 (the change happened in refereeing) | SC2 |
| 12: "Raghavan v1 states 1/9" | Thm 1.3 restates Bloom–Sisask | V_blockbusting C08; SC1 |
| 12: Raghavan 1/5 for prime powers | prime q ≥ 3 only | V_blockbusting C09; SC1 |
| 08b: Behrend loses to base-3 until 10¹⁶–10¹⁸ | family-dependent; GGK's valid version wins at 10⁹; centred even-m sphere first wins at N = 51,219 | V_beliefs-games M08; V_extra V19–V20; note 24 |
| V_beliefs-games M08: 8.5e11 at 10¹⁷ (12× base-3) | figure from GGK's invalid (non-3-AP-free) tables | V_extra V16 |
| 08b: random deletion gives N^{1/3} | ≈ 0.77√N | V_beliefs-games C12 |
| 08b: Schoen–Shkredov 1/6 − ε | 1/7 − ε | V_beliefs-games C11; SC4 |
| 08b: Green's 2.218 | slip for 2.2200 | V_beliefs-games C21 |
| 08b: Kalai "doubts" | "does not know" | V_beliefs-games C17 |
| 08b: Green disputes KM in 2024 and 2026 | 2024 list update only | V_beliefs-games C22 |
| 08b: most common view since 2009 is Behrend shape | leaning from 2009, "common" by 2023–24 | V_beliefs-games M33 |
| 08b: E3/E5/E6 favour H1; E7 against H1 | non-discriminating; wrong sign | V_beliefs-games M39, M40 |
| 08b: H1 predicts corners NOF exponent | it does not (implication runs the other way) | V_beliefs-games M18 |
| 08b: F7 derives the 1/3 cap | mechanism removed by radius control | V_beliefs-games M21; SC1 |
| 08b: games sit at the random scale | achievement number is half random play | V_beliefs-games M29 |
| 08b: W(3,r) belief cluster | off-diagonal number; one remark; Green's reversals | V_beliefs-games C57 |
| 12: θ = 2 rigid; changing the modulus can change shape | θ ≥ 2; only the constant moves | V_blockbusting M27; note 24 |
| 12: I-07 novel and unconditional | Hunter's 2024 barrier; theorem only for fixed-block slices | note 24; V_extra V09 |
| 12: lim J(p) recalled; Green's list unopened | J∞ = 0.8414343723; list opened by 06/08b | V_blockbusting C14; 90 C-29 |
| 12: Beck's W*(k) from arXiv:2309.09145 | Beck 1981 (via 1711.07251) | V_blockbusting C28 |
| 12: LSS for all k | k ≥ 5 | V_blockbusting C31 |
| 12: "[name]'s question" (an inferred name; redacted 2026-11-30) | forum user jleng01 (identity unverified) | V_blockbusting U01 |
| Note 23: refereed-only ratio answer j ≤ 2048 | j ≤ 4096 (refereed exponent 1/12) | SC2; cross-cutting C17 |
| Cross-cutting C19: first win at N = 52,406 | 51,219 (translates allowed) | V_extra V20 |

## 3. Falsifiers for the headline claims

1. **Refereed window 1/12 ≤ θ ≤ 1/2.** Refuted by a refereed exponent above 1/12 (raises the floor) or a construction with exponent < 1/2 for infinitely many N. Watch journal versions of 2309.02353 and 2603.27045.
2. **No method-limit theorem for 3-APs.** Refuted by a proven barrier for a defined class of Bohr-set increments (91 SP-38). Search citations of Green–Sawhney §9.
3. **Torus-slice wall for fixed-block slices.** Refuted by a fixed admissible block with μ(T)^{1/d} > 0.841434, or a transfer failure for some odd prime. Test with certified block searches (91 SP-18/19).
4. **Diagonal model is Behrend-shaped both ways.** Refuted only by an error in EHPS Thm 1.3 or Ellenberg–Gijswijt; check the one-page proof with another model family.
5. **"Behrend is sharp" is folklore with no model.** Refuted by a published heuristic model predicting β₃ = 1/2 with testable consequences.
6. **H3 is not excluded by known inequalities.** Refuted by an AP-specific near-lossless gluing inequality that the toy Φ violates.
7. **Exact k = 3 Maker–Breaker thresholds 5 and 10.** Refuted by a second-player Maker win on [9] or a Breaker win on [5] with Maker first; re-run with an independent solver.
8. **Crossover is family-dependent and below 10⁵ (first win).** Refuted by a 3-AP inside the 1025-element witness or a recount showing base-3 ≥ 1025 there.

## 4. Weird, opposite and distorted angles (kept; tagged)

- [weird, verified] The best construction family *contains* the trivial one: base-3 is the m = 2 member of the centred-sphere family, so the "crossover" is the optimal digit count leaving 2.
- [weird, derived] A 1-D EHPS block can never beat Behrend (reflection bound μ ≤ 1/2); the 2-D ceiling 2/5 comes from a 25-element group (note 24).
- [distorted, verified] A survey tabulated sets that contain 3-APs (GGK Thm 4.18, one-word level swap), and a ledger quoted them.
- [opposite, derived] Positional games sit at "half the random scale" while extremal r₃ is far from random.
- [uncanny, numerical] At N = 10¹⁰⁰ the proven upper bound on density is essentially 1 and the lower bound about 10⁻¹⁵.
- [inductive trap, numerical] On all exact data the best-fitting model is a power law, which is provably false.
- [speculation] The bounds' history looks like a density increment (×4/3, ×3/2); by the field's expectations it should stall near 1/3.
- [speculation] "Strategic r₃": can Behrend-like rigidity survive an Enforcer who takes elements away?
- [opposite, derived] For k ≫ log N the asymptotic formula is r_k ~ N "for free"; density 1/3 already at k = o(log N).
- [nonsense made sensible] k = ∞ collapses; "negative k" is a hitting set; "complex k" is a Gaussian corner; "fractional k" asks whether the truth is stepwise in ⌈log₂k⌉.
- [coincidence, speculation; no look-elsewhere check] Popular differences fail exactly where Rankin's exponent first jumps (k = 5).
- [distorted, derived] Roth fails in multiplicative hosts: {2,3}-smooth numbers keep positive density 3-AP-free.
- [meta] The formal #142 can be "proved" by reflexivity; a $10000 problem is formally trivial in its current Lean form.
- [meta, verified] Version drift (1/11 vs 1/12; abstract vs theorem) and normalization drift (2.218, 1.848, 1.80) were the dominant AI failure modes on this topic; this reconciliation found one more inside a ledger (M22).

## 5. Conflicts summary (53 rows)

Resolved 34; equivocation 5; source-dependent 4; moving-target 4; **open 6**:
- Kıral's claim vs Raghavan's stated bound (main claim unchecked);
- formal-conjectures `variants.lower` "open" vs `erdos_3` "solved" (library inconsistency);
- evidential weight of related equations (Kalai vs Gowers vs Bloom);
- GEWU AI digest misattribution (page never opened);
- window-LP usefulness: GGK's LP vs 91's unchecked window-LP lemma;
- identity behind the forum handle jleng01.

Equivocations to keep visible: "Behrend shape" (two senses); W(3,r) vs W(3;r); "these methods" in the 1/7 expectation; constant vs shape in "Behrend is sharp"; "resolved" in the Kelley–Meka debate. Moving targets: the lower constant (EHPS → 555tery?), the k = 3 record (1/9 → 1/6, Kıral pending), Ruzsa's equation, citation counts.

## 6. Gaps (146 rows)

By class: gap 82, error 19, issue 18, concern 10, blindspot 9, problem 5, dilemma 2, hole 1. Status: open 94, fixed 45 (dated), accepted 7.

**Ten most important**
1. No model predicts β₃; 08b's credence table must be rebuilt as a partition with a stated prior by a non-Claude lane (90 A5, H2; SP-52).
2. No method-limit theorem for 3-APs (SP-38).
3. No super-Behrend search inside the valley; no relaxed-reducibility block search (SP-54, SP-18/19).
4. Raghavan unrefereed; Kıral's claim and the Thm 4.9 defect unchecked (SP-14).
5. H3 (no exponent) cannot be excluded; regular variation open (SP-33/34/48/56).
6. Correlated verification: notes, ledgers and this pass are one model family (00 §(d)).
7. The belief record misses 2026 voices (Sabatini, Bloom's forum post, MOR Q7.1) and key experts; no base rate for "stuck" beliefs.
8. None of 12's 52 tests was run except via note 24; Avoider–Enforcer and k = 4 Maker–Breaker uncomputed.
9. Dilemmas for the user: refereed vs latest frontier; publishing credences.
10. Process: robots.txt workarounds, absolute paths in this cluster's ledgers, naming people behind forum handles.

## 7. Cross-links to other clusters

- **k3-upper / k3-lower:** Raghavan versions, Bloom–Sisask versions, EHPS status, 555tery/Strjker/Kıral (cross-cutting C1–C5); crossover and walls (note 24, C19).
- **k4plus-ratio-sources:** Rankin exponent (C9), ratio thresholds (C17: j ≤ 4096 refereed), r₄ inherits EHPS, prize (C10), Er97c.
- **meaning-asymptotic:** H3 and regular variation (C18), precision ladder, Π₃ classification, jleng01's question.
- **formal-ai:** `erdos_142` vacuity, r₁ conventions, `variants.lower` inconsistency (C12), OpenAI family 159 (C13).
- **analogues-connections:** corners, NOF, cap sets (C21), JLLOS exponents (C11), W(3;r) and w(3,k).
- **computation:** OEIS frontier (C14, C15), small-N fit warnings, minimum-sample policy (C22).

## 8. What nobody checked

- Raghavan v2's body; the ENT exposition's text beyond its abstract; Green's JLMS PDF (not re-opened today).
- The final 2009 poll numbers; Warren Smith's 2010 claim; Lovett's seminar; the GEWU page; JLLOS's ECCC remark.
- Beck 1981 and Beck's book; Hefetz–Krivelevich–Szabó; RTTV's min-max wording; Alon 2002; Kleinberg–Raghavan; Hong–Page.
- Komlós–Sulyok–Szemerédi; Keleti; Łaba–Pramanik; Fraser–Shmerkin–Yavicoli; Stanley-sequence bounds; five title-only arXiv leads.
- Novelty of the diagonal model, the low-dimensional walls and the F₇/Z₈/Z₉ by-products.
- Note 24's θ ≥ 2 and transfer proofs, line by line, by another model family.
- 555tery's construction and Kıral's argument (no replay by us).
- Erdős's own wording in Er97c and Va99 (licensed copies needed; human task).
- Anything on erdosproblems.com after the ledger reads of 2026-11-29/30.
