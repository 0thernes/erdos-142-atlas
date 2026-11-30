AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cross-model mapper "neon", prefix XNE), 2026-11-30 PT.

# XM_neon — the Neon 4 (Gemini) dossier mapped against ours

This file is also the README for `XNE_map.csv`, `XNE_gaps.csv`, `XNE_conflicts.csv` and `XNE_nulls.csv` in this folder; the CSV files carry no banner.

## 1. Scope and method

- **Input.** `X_neon_4_dossier.md`, all sections: 253 claim rows (N001–N407), the ranked suspect list (§5.1) and the gap list (§6). I read the originals in `neon4-dossier/` but never ran or edited them. Their hashes still match the inventory snapshot, so nothing drifted after 00:27 PT. Files checked: `CLAIMS.md`, `NEON4_MASTER_DOSSIER.md`, `AUDIT_LEDGER_R7.md`, `beta_exact_rust.jsonl`, `probe_wave2_flows.json`, `Base4Saturation.lean`, `verify_beta_independent.log` and the upstream proposal.
- **Our evidence.** Map rows cite our notes and ledger rows. "XNE check A/B/C" are three scripts I wrote today from the definitions. They import no Neon code and read Neon's result files only as data.
  - A covers: comparison with our OEIS b-files (fetched 2026-11-29 for C2), Lee–Yang roots, Sprague–Grundy values, Maker–Breaker, exact s₃ for N ≤ 36, Behrend sphere counts, base-3 constants and all 37 β witness words.
  - B covers: exact s₄ for N ≤ 22, the size spectrum of maximal sets for N ≤ 25, and cyclic Def A and Def B maxima for N ≤ 26.
  - C covers: base-3 greedy against A003002, the sphere count at (d,m) = (10,3), the pigeonhole numbers and the r₃ plateau.
  - All three ran on Python 3.12.10, taking 25 s, 19 s and under 1 s.
- **Primary sources read today.**
  - arXiv: 1406.3558v13 (Larsson, problem 2009.4.1), 2401.06283 (Csajbók–Nagy, v4 of 27 Sep 2025), 2606.30186, 0907.2831v2 (Raff–Zeilberger table) and 1310.2277v1 (McNew; Rankin's constant).
  - Kıral's Zenodo record 24643030 and its PDF, and the raw `142.lean` of formal-conjectures (main).
  - Three OEIS searches, and web searches for Larsson's μ(n) and for "aiXiv 2611.03316".
  - The Read tool could not render a PDF (no renderer installed), so I used alphaXiv text extraction instead (null XNE-N-024).
- **Counts.**
  - Map: 253 rows. Verdicts: agree 136, partly 53, new-to-us 22, error-in-model 17, disagree 13, unverifiable 12. Merge decisions: adopted 171, not adopted 53, open 29.
  - Gaps: 96 rows. 41 are Neon's own ledger items F01–F41 (Neon's class kept), 8 are other Neon open items, 39 are findings about Neon's artifacts and 8 are limits of this review.
  - Conflicts: 33. Nulls: 24.

## 2. What Neon adds that our dossier lacked

Adopted, each checked by us unless stated:

- **Exact saturation numbers.**
  - s₃(1..36): our exact search agrees for every N. s₃(37..65) is Neon-only, but every witness is valid.
  - s₄(1..22): our exact search agrees.
  - For N ≤ 25 the sizes of maximal 3-AP-free sets form an interval [s₃, r₃], with no holes.
  - None of these sequences is in OEIS (searched today).
  - The data satisfy both of Larsson's 2009 conjectures in this range: μ(4ᵗ) = 2ᵗ for t ≤ 3, and μ(n) ≥ √n for n ≤ 65.
- **Games.** The Sprague–Grundy values G₃(1..21) have 15 P-positions. In the Maker–Breaker game, Maker wins as first player from N = 5 and as second player from N = 10. Our recomputation agrees on both. The OEIS has no match for the Grundy sequence.
- **Independence polynomial.** For N ≤ 24 the coefficients of Z_N of the 3-AP hypergraph agree with ours, and they are log-concave (we checked up to N = 30). Neon's reading of the zeros is rejected (§3).
- **Cyclic tables.** Def A and Def B maxima in ℤ/N, verified for N ≤ 26, including the drop pattern.
- **Behrend sphere count.** At (d,m) = (11,14) the count is 9,194,279,765 at R = 617, which is 1.070355 × 2³³. This number holds for the full-box family only.
- **Base-3 count.** Neon gives the exact limsup 2^{log₃2} of the base-3 count ratio, and we confirmed the argmax 9842 on [3⁸, 3⁹]. X_other_opus_dossier (C083) already has this.
- **β values.**
  - β₅(6) = 11/17: the lower bound is verified; the upper bound is open.
  - β₄(9,10) = 6/11 is derived.
  - The D = 19 witness word, 000001011010001000010000011, is valid for every D ≤ 26.
- **Formal audit.** These points agree with 08a and C12:
  - there is no 3 ≤ k guard (re-checked on main today);
  - the statement is vacuous;
  - the variants.lower tag is stale;
  - the small-k conventions clash.
- **Leads.** The F₁–F₆ answer classes, β_k(D) as a max-plus eigenvalue, and the collapse of entropy at D = ∞.
- **Possibly new.** The construction for general N behind s₃(N) ≤ 2√N (`Base4Saturation.lean`).
  - Larsson's 2009 note gives only μ(3ᵗ) ≤ 2ᵗ and μ(4ᵗ) ≤ 2ᵗ.
  - Csajbók–Nagy treat ℤ_m and 𝔽_pⁿ, not [n].
  - Our 09 (item 18) lists the general-n upper bound as open.
  - The inventory reader checked the construction numerically up to N = 600; we did not rebuild the Lean.
  - **Open:** rebuild it in a non-Gemini lane, then search zbMATH or MathSciNet for prior work.

## 3. Where Neon is wrong

| # | Neon claim | Evidence | Class |
|---|---|---|---|
| 1 | The Lee–Yang zeros approach ℝ>0 (C10) | Every root has Re < 0 for N = 10..24. Neon's "min_dist" is \|z\|. | error |
| 2 | Opus E6 understated the limsup by 16.60% (F05, C14, C21) | E6 itself says "two distinct subsequential limits" and calls "the grid limsup (~1.54)" larger still (`opus-dossier/lab/erdos142_lab.py:223-225`); Neon quoted lines 222–224 only. Also, 2^α is 19.90% above 1.29152. | error |
| 3 | SA₂ = 2N/3 identically (C19) | Neon's JSON gives 3 at N = 4 and 4 at N = 5, and any relaxation is ≥ r₃(N). The LP₁ column is hard-coded, and float LP values are labelled exact. | error |
| 4 | Lean proves SoS₂ ≥ N/2 | No SA or SoS relaxation object is formalized. | error |
| 5 | The Grundy pairing holds for 8 consecutive pairs (C13, F37) | It holds for 7, and Neon's own range N = 2..15 contains 7. | error |
| 6 | Spectral ranges (C12, F27); outer quartiles "up to 1.80×" (C11, F26, F38) | Neon's JSON gives +19.8% doubling at N = 20, and boundary ratios of 2.917 at N = 9 and 0.8 at N = 20. | error |
| 7 | Module headers say "zero-Classical.choice" | Neon's own `#print axioms` lists Classical.choice for 4 theorems in those modules. | error |
| 8 | The LP hierarchy is non-monotone (C09, F12) | The levels use cuts {3, L} only, so they are not nested. | error |
| 9 | Behrend overtakes base-3 only at 3³³, and data below 10⁶ show only pre-Behrend artifacts (C14, F15, F36) | True only for full-box corner spheres. Centred even-m spheres win from 52,406 (51,219 with translates), and truncated corner spheres from 1.741·10¹⁴ (24, C1, C19). | error |
| 10 | Opus E8's m = 2 optimum is an artifact (F10) | Neon's own exact envelope also has m = 2 best below 10⁷. | error |
| 11 | No Lean formalization of Behrend exists (F28) | Mathlib has `Behrend.roth_lower_bound` (constant 4) and a qualitative Roth (08a). | error |
| 12 | Upstream proposal: "r 1 N = 0" and a "0 ~ 0" loophole | formal-conjectures proves maxCard_one N = N (FC issue #8176 makes the same error). The loophole is moot because r_k ≥ 1. | error |
| 13 | Logic levels | Neon puts the strict cut in Π⁰₂ (it is Σ⁰₃) and the limit constant in Δ⁰₃ (it is Δ⁰₂: 08a, V_meaning-logic C-12). It also says "PSPACE" for O(N) space and "ergodic proofs can never". | error |
| 14 | Literature | Sidon "√N + O(N^{1/4}) exact": the two-sided error is open, Erdős #30 (06 §5). ω < 2.371552 is stale: now 2.371177 (V_connections V09). 0.7334 belongs to Beigel–Gasarch and Lewko, not Ruzsa. | error |
| 15 | History and naming | "Deceived Erdős and Turán (1936)": the 1936 paper reports Szekeres's conjecture (01 Q4). "Salem–Spencer base-3 set" is a misnomer (03 Q1), also used in opus-dossier and GLM files. | error |
| 16 | Status | "#3 proved" omits the teorth database's "open (Lean)" (C13). F06 flags "#3 open" in the user's external status.md as an error, although the database agrees with it. | issue / error |
| 17 | Stale internal state | MASTER says 17 theorems in 5 modules; F20 says 13/17 choice-free; F30 says Θ(√N) is open. CLAIMS says 23 theorems, 15/23, and C18 claims Θ(√N). | error |
| 18 | Code | `witness_211_audit` never verifies a witness (bug). A docstring has a typo. The Maker–Breaker "negative test" re-reads stored booleans (hole). The specific-heat "peaks" sit at the edge of the scan. | bug / hole / issue |
| 19 | Overreach | x+2z=3y "Behrend regime"; an F₁-obstruction "theorem"; MCMC "ergodicity breaking"; the F26 and F27 "conflicts", which are not conflicts. | error |

## 4. Unresolved disagreements

- **β₃(19..26) = 8/27 (Neon) vs our interval [8/27, 875/2774]** (C2; 90 C-31).
  - The lower bound is agreed by all.
  - No lane we can check has replayed the upper certificate. `lab/neon_plateau_replay` (another model's C++ replay) is a lead only.
  - Note 27 did not exist when I wrote this file.
  - β₅(6) = 11/17 has the same status.
- **s₃(N) ≤ 2√N for all N (Neon C18) vs "open" in our 09.** Pending a rebuild and a novelty search.
- **aiXiv:2611.03316 as Kıral's identifier** (Neon F16; GLM X34, via FRONTIER.md). Neither the Zenodo record nor the PDF shows it, and no listing was found.
- **Source-dependent.**
  - k = 3 exponent window: [1/6, 1/2] with the preprint, [1/12, 1/2] refereed only.
  - #3: formal status vs informal status.
  - Who first conjectured the base-3 pattern: Szekeres or Erdős–Turán.
  - Behrend crossover numbers, which depend on the construction family.
- **Moving target.** The matrix multiplication exponent ω.
- **Equivocation.** In the ratio question, Neon (F29) means lim and C17 means liminf; both statements are true.

## 5. Provenance and attribution

- **Model identity.** Neon names itself three ways ("Gemini 4 Neon", "Neon 4 (Gemini 4)", "Seat: Neon 4 (Gemini)") and records no model ID or version. Record it as "self-described Gemini 4 Neon; model ID unknown" (00 §(c)). Its git commits are under the user's account and appear to be bundled by a coordinating agent (inventory §1.1).
- **Prior work Neon uses without citation.**
  - Larsson 2009: the counting bound √(2n/3) and μ(4ᵗ) ≤ 2ᵗ. Neon labels them class (B) "new" and renames the problem "Opposite Erdős #142".
  - Raff–Zeilberger 2009/2010: β₃ up to D = 17, β₄ up to 8, β₅ up to 5 and β₆ up to 4, presented as "extended exact".
  - OEIS A051013 and A262347: I₃ and the maximum-set counts up to N = 52, presented as "extended".
  - Neon does cite Raff–Zeilberger elsewhere (F23, F34), and its Csajbók–Nagy 2025 citation is correct.
- **Correlated checks.**
  - Neon's "independent" β verifier was written by the same model, using the same certificate idea.
  - Several of Neon's cross-checks reuse sibling data: the opus-dossier OEIS copies, GLM's `lab/out` and our folder.
  - The inventory reader and this mapper are both Claude, so their agreement counts as one family, not two. The independent anchors are the OEIS b-files and the primary sources.
- **Inventory items our side withdrew.**
  - V9, "no public record of Pollard–Codex": our ledger (V22-19) found a Project Diderot listing.
  - V2, "the README has no rule on trivial answers": 08a found that CONTRIBUTING.md puts trivial answers out of scope.
  - Now settled: the inventory's "can't-tell" rows for s₄, the FC maxCard values, β₅(5) and β₆(1..4).
- **Privacy.** Neon's committed build files embed absolute local paths that include the OS user-profile name, and its headers carry the user's personal details. Both were pushed to a public remote (inventory §7). None of it is copied here. Clean-up is the user's decision.
- **Publishing.** The upstream proposal contains two errors. Filing anything with formal-conjectures is a publishing action, and the user writes any outreach (00 §(c)).

## 6. Most important merge decisions

1. **Adopt, with our verification noted:** s₃ up to 36, s₄ up to 22, the Grundy and Maker–Breaker values, the Z_N coefficients, the cyclic tables up to 26, and the (11,14) sphere count. s₃(37..65) is adopted as Neon-only data.
2. **Adopt only the lower bounds** of β₃(19..26) = 8/27 and β₅(6) = 11/17. The upper bounds stay open until a non-Gemini replay (SP-13 (a); note 27).
3. **Keep s₃(N) ≤ 2√N open.** Attribute the lower bound and the 4ᵗ construction to Larsson 2009.
4. **Reject:**
   - the Lee–Yang reading, the SA₂ identity and the "Lean" SoS₂ claim;
   - the 16.60% critique of E6, the 8 pairs and the LP hierarchy;
   - the universal Behrend horizon, F10, and F28 as written;
   - the upstream r₁ = 0 and the 0 ~ 0 loophole;
   - the hierarchy levels, Sidon "exact" and the stale ω.
5. **Attribute** Raff–Zeilberger, OEIS and Larsson wherever Neon's values are used.
6. **Wording.** Use C13 wording for #3. Show the preprint and refereed k = 3 windows side by side.
7. **Nothing dropped.** Every Neon F-finding survives in `XNE_gaps.csv` with its own class and our status. Over all 96 gap rows: 61 open, 18 accepted, 9 refuted, 5 unknown and 3 fixed.

## 7. Deviations and limits

- **Code not run.** No Neon code was run, and the Lean and Rust were not rebuilt.
- **Not read or audited.** `seats/neon*.md` was not read, and GLM's `lab/out` was not audited.
- **Not recomputed.** The one-flip table (P1C), the x+2z=3y values, the LP values (P1D), the Fourier and Gowers values (P2C), the 2-swap components and the Grundy opening moves. Also cyclic N = 27..34 and s₃ for N = 37..65.
- **Scripts outside the project.** The XNE scripts live in the session scratchpad, so the 00 §(b) run-log is not met (XNE-G-092).
- **Dedup keys.** Neon's own results carry the source tag `Neon2026`, while literature content keeps the literature tag (for example `RaffZeilberger2009`, `Larsson2009`).

SHA-256 of the scripts and outputs (scratchpad copies):

| File | SHA-256 |
|---|---|
| xne_checks.py | 441af3b7e83191a9a0311fd48a0034871b69e3dfb85201d55617c84d90419572 |
| xne_checks2.py | 813f8402a7556e7943a3bc7cd0c81edf6df63d4423680edd011a37c36eb74064 |
| xne_checks3.py | 9b21ff417ee00f2189aeee9992f86d88bad83cc6d9f0e370a30fd9b11f945768 |
| xne_checks_out.json | a771f56b3ef7c49c7ee00aa5b03024fa46240b0d2b95cee6f541eec57862cead |
| xne_checks2_out.json | fb4963923d9cda1349626296836d9f379dd9355e7693b25ce83cc0c47dc2481b |
| xne_map_rows.py | 359521c33b5ff5f5b4e92ea426d6ff57be0883acd728d887491d520fd88e434f |
| xne_write.py | ae94b1116420626436247d3d20bcc48a20c6313d45d48878b84887841fca4a46 |
| XNE_map.csv | b421502e8fd30d2fac6a9b70473d0a1b2a36251c417aa4db5bb78f9ffad8ebd9 |
| XNE_gaps.csv | 550929eb70d7bf2ac6d03d0cd511ad626c94f25bc45c9289a87d2338b88adf31 |
| XNE_conflicts.csv | 20df309863332b4a1e5a9100396ca1e90244bb1076d1d6c7e4805fa2e7bbd5db |
| XNE_nulls.csv | 6702bfaf7f552f99b4e7e5becd2def1f94a9c417a683b78ae984e3cba74c41e4 |
