# 91 · Erdős #142: ranked sub-problem catalogue and attack plans

> **AI-assisted working document, not peer-reviewed.** Prepared for the user by `claude-opus-5-5` (Claude Opus 5.5), acting as sub-problem miner and attack planner in a Claude Code workflow. Written 2026-11-29/30 PT (the session crossed midnight PT; 2026-11-30 UTC). No human specialist has checked anything here. Most authors and verifiers of this folder are models of my own family, so my agreement with them is **not** independent confirmation.

---

## 0. How to read this file

**What it is.** 57 sub-questions, milestones and side-quests for Erdős #142 (an asymptotic formula for r_k(N), the largest subset of {1,…,N} with no k-term arithmetic progression). They are ranked from "plausibly tractable now" (E142-SP-01) to "moonshot" (E142-SP-57). Every entry gives:
- a precise statement;
- its status, with citations taken from the dossier;
- why it matters for #142;
- tractability (1–5), plus impact and class;
- prerequisites;
- attack ideas, including unorthodox ones;
- falsifiable intermediate checkpoints;
- the best-suited tool;
- a dedup key and cross-references.

**IDs are stable.** The number records the rank at creation (2026-11-30 PT). A later pass that re-ranks keeps the ID and edits the tier field. IDs are never reused; a retired entry stays, with a note.

**Sources and rules.**
- **Read in full:** the 34 files present at about 23:30 PT on 2026-11-29. They are notes 00–10 and 12–14 (08 split into 08a and 08b), C1, C2, the 16 `V_*.md` ledgers and `X_other_opus_dossier.md`.
- **Read in part:** two files that appeared after midnight PT.
  - `X_codex_astra_top_level.md` (00:30 PT): §0, §2.4, §4, §5 and §6 in full; the claim tables by keyword.
  - `90_completeness_critique.md` (00:34 PT): §0, §4.A–E, §5 and §9 (R1–R5) in full; the rest by keyword.
- **Ledger rule.** Where a note and its `V_*` ledger disagree, the ledger wins. For the seven ledger-versus-ledger conflicts I use the primary-source resolutions in 90 §5.1 and say so. 90 is another Claude pass, so it is correlated with me.
- **Citations.** Only citations that appear in the dossier, with arXiv IDs as the dossier records them. "Derived here" marks mathematics worked out in this pass. Its novelty is unchecked.
- **Computations.** This pass computed in the session scratchpad, reading copies of the OEIS b-files in `opus-dossier/data/` read-only. Hashes are in §4. This file is my only write in the project.
- **Not done.** I did not fetch erdosproblems.com: its robots.txt disallows AI crawlers.

**Status tags.**

| Tag | Meaning |
|---|---|
| [P-ref] | refereed proof |
| [P-pre] | proof in an unrefereed preprint |
| [P-site] | claimed on a website |
| [D-dossier] | derived in a dossier note and confirmed by its ledger |
| [D-here] | derived in this file; single model, unchecked |
| [OBS] | observed in data |
| [HEUR] | heuristic |
| [UNV] | unverified |
| [COND: X] | conditional on X |

**Normalization.** h_k(N) = log(N/r_k(N)) is the deficit, so r_k = N·e^{−h_k}. λ_k(N) = log h_k(N)/log log N, and θ_k = lim λ_k if the limit exists.

| Quantity | Natural log | Base 2 (C₂ = C/√ln 2) |
|---|---|---|
| Behrend | 2√(2 ln 2) = 2.35482 | 2√2 = 2.82843 |
| EHPS (arXiv:2406.12290) | 2√(ln(24/7)) = 2.22004 | 2√(log₂(24/7)) = 2.66654 |
| Hunter (arXiv:2401.16106v1, first break of Behrend) | — | ≈ 2.706 |

Known bounds on θ₃:
- θ₃ ≤ 1/2 (Behrend; EHPS);
- θ₃ ≥ 1/12 (Kelley–Meka, FOCS 2023) [P-ref];
- θ₃ ≥ 1/9 (Bloom–Sisask, arXiv:2309.02353) [P-pre];
- θ₃ ≥ 1/6 − o(1) (Raghavan, arXiv:2603.27045) [P-pre].

Green's printed 2.218 and CLP's 1.848 are slips (90 C-05).

**Tiers.**

| Tier | Tractability | Meaning |
|---|---|---|
| T5 | 5 | Days to weeks with existing tools; very likely to succeed if executed carefully. |
| T4 | 4 | Months with standard techniques; success likely, not assured. |
| T3 | 3 | Needs one new idea in a mapped area; a good research project. |
| T2 | 2 | A recognized open problem with partial routes. |
| T1 | 1 | Moonshot; #142's core or equivalent to it. |

Impact:
- **H** changes what is known about #142 itself.
- **M** changes a bound, a formal status or the evidence base.
- **L** is hygiene or infrastructure.

**Dedup keys.** The form is `KIND|object|target`, with KIND one of STATUS, PROOF, FORMAL, COMPUTE, CONSTRUCT, LIT, META. It follows the canonical keys of `X_other_opus_dossier.md` (row C182, "Canonical keys") and `X_codex_astra_top_level.md` (§0, "Keys"), so lanes can match claims mechanically. Before starting an entry, grep every lane for its key and for the cross-reference IDs listed.

**Claim protocol (proposed).**
1. Claim an item by its key in a shared register. CLAIMS.md does not exist yet (90 §0).
2. Every result carries its inputs with versions, the script and its hash, the certificate format and the producer lane.
3. A result counts as "checked" only after a lane of a **different model family** reproduces it from the inputs.
4. Anything resting on an unrefereed preprint carries [COND].
5. Never edit another lane's files; write new ones.

### Executive summary

- **Do first (T5):** SP-01 to SP-13. Highlights:
  - Two Lean closures of the stale `variants.lower` (SP-01 by dyadic gluing from #3, SP-02 by the H4 bridge).
  - A strict replay of the OpenAI Lean (SP-03) and a kit of non-vacuous formal variants (SP-04).
  - The weak ratio theorem (SP-05).
  - Cheap certificates: the frontier (SP-09), Szekeres at n = 6 (SP-10), r₃(244) (SP-11), cap-set replays (SP-12), δ₃(19..26) (SP-13).
- **New in this file [D-here, unchecked]:**
  - (a) Lemma G, r_{k+1}(N) ≥ r_k(M) + r_{k+1}(L) whenever M + 2L ≤ N. It implies r_{k+1}(N) − r_k(N) → ∞ along a set of N of natural density 1 (SP-06). It held in every one of 11,653 data pairs.
  - (b) The smallest doubling ratios in the k = 3 data sit at 2·T_n with T_n = (3^n+1)/2: r₃(2T_n) = 3·2^{n−1} − 1 for n = 2, 3, 4. This predicts r₃(244) = 47 (SP-11).
  - (c) A window-LP lemma: AP-window LPs can never beat the subadditivity density (SP-16).
  - (d) In F_p^n with p large, some adjacent pair r_j/r_{j+1} tends to 0 as a full limit, by Ellenberg–Gijswijt plus Elsholtz–Klahn–Lipnik. The F₅^n case reduces to one finite block (SP-36).
  - (e) A uniform-in-N form of the weak ratio theorem, and an L1-conditional corollary: infinitely many j (SP-05).
  - (f) Log-density 0 of bad doubling scales already gives lower natural density 0 (SP-33).
- **Moonshots (T1):** θ₃ (SP-52); a Behrend-shape upper bound (SP-53); a super-Behrend construction (SP-54); r₃ = o(r₄) (SP-55); a negative #142 (SP-56); the formula itself (SP-57).

### Ranked index

| ID | Short title | Tier | Best tool | Class | Impact |
|---|---|---|---|---|---|
| SP-01 | Lean: #3(k) ⇒ `variants.lower` by dyadic block gluing | T5 | Lean | gap | M |
| SP-02 | Lean bridge H4: `QuantitativeDensityBound` ⇒ `variants.lower` | T5 | Lean | gap | M |
| SP-03 | Strict independent replay of the OpenAI family-159 Lean | T5 | Lean (sandbox) | concern | M |
| SP-04 | Non-vacuous formal variants (θ_k, ratio, H1, H5, precision ladder) | T5 | Lean + human | hole | M |
| SP-05 | Weak ratio theorem: write-up, uniform form, thresholds, novelty | T5 | human + lit search | gap | M |
| SP-06 | Additive gap r_{k+1} − r_k → ∞ on a density-1 set (new) | T5 | human → Lean | gap | M |
| SP-07 | "No formula of type X" exclusion theorems | T5 | Lean + human | hole | L–M |
| SP-08 | Diagonal model Z_p^n, ln p ≍ n: Behrend shape both ways | T5 | human | gap | M |
| SP-09 | Certified recomputation of the exact-value frontier | T5 | SAT/ILP | hole | M |
| SP-10 | Szekeres at n = 6: is r₃(365) > 64? | T5 | search + SAT | gap | L–M |
| SP-11 | Doubling minima at 2·T_n: test r₃(244) = 47 (new) | T5 | search + SAT | gap | L |
| SP-12 | Replay the cap-set certificates 2.2292 / 2.2296 | T5 | computation | hole | L |
| SP-13 | δ₃(D): verify 8/27 for 19 ≤ D ≤ 26, extend, compress, PoC ≤ Δ | T5 | computation + SAT | hole | L–M |
| SP-14 | Line-by-line verification of Raghavan (and of the Kıral claim) | T4 | human + AI check | concern | M |
| SP-15 | Exact counts of optimized Behrend/EHPS sets: oscillation, crossover | T4 | computation | conflict | L–M |
| SP-16 | Certified r₃ upper bounds to N = 10^5; the window-LP dead end | T4 | computation + SDP | gap | L |
| SP-17 | Close r₃(212); replay the Ergezer campaign | T4 | SAT/ILP | hole | L |
| SP-18 | Beat 7/24: optimize the EHPS building block | T4 | AI-assisted search | gap | M |
| SP-19 | EHPS premises and the torus-slice wall as a theorem | T4 | human | issue | M |
| SP-20 | Convexity wall for convex-potential slice constructions | T4 | human | gap | M |
| SP-21 | Hunter's (1−η)·c_k for k ≥ 4 | T4 | human | gap | M |
| SP-22 | A 4-AP construction beating the inherited EHPS constant | T4 | search + human | gap | M |
| SP-23 | Explicit EHPS error terms; an infinite-set version | T4 | human + computation | gap | L |
| SP-24 | Extremal-set structure: counts, uniqueness, echo, commitment | T4 | computation | gap | L |
| SP-25 | The regime k ≫ ln N and the threshold k_{1/2}(N) | T4 | human + computation | gap | L–M |
| SP-26 | The √N scale: the hitting number f(n², n) | T4 | human + computation | problem | L–M |
| SP-27 | Exact formulas for N linear in k (Ahmed–Dybizbański–Snevily) | T4 | human + computation | gap | L |
| SP-28 | Measure density-increment costs on Behrend-type sets | T4 | computation | gap | M |
| SP-29 | Fully explicit constants and thresholds for KM, BS, Raghavan | T4 | human | gap | L |
| SP-30 | Proof complexity of exact values | T4 | SAT | gap | L |
| SP-31 | Lean: O'Bryant/Rankin lower bounds for all k | T4 | Lean | gap | L–M |
| SP-32 | [N] versus Z/MZ: an exact-constant transfer | T4 | computation + human | gap | M |
| SP-33 | Bad doubling scales: from log density to natural density | T3 | human | gap | M |
| SP-34 | Uniform doubling: liminf r₃(2N)/r₃(N) > 1? | T3 | human | problem | M |
| SP-35 | liminf of the additive gap r_{k+1} − r_k | T3 | human | problem | M |
| SP-36 | The ratio question in F_p^n (p large) and F₅^n (new) | T3 | human + SAT | gap | M |
| SP-37 | The (p, n) twilight regime for r₃(F_p^n) | T3 | human | gap | M |
| SP-38 | A density-increment barrier theorem for r₃ | T3 | human | gap | H |
| SP-39 | Method test-bed: analytic increments in F_q^n | T3 | human | problem | M |
| SP-40 | Protocol portal: NOF protocols as constructions | T3 | human + search | gap | M |
| SP-41 | Supersaturation: the minimal 3-AP count at density α | T3 | human | problem | M |
| SP-42 | Sharp transference to sparse random hosts | T3 | human | problem | L–M |
| SP-43 | Counting AP-free sets for k = 3, 4 at every n (MOR Q7.1) | T3 | human | problem | M |
| SP-44 | Sister problems #201, #1186, #1178 | T3 | human + SDP | gap | L–M |
| SP-45 | Lean: Kelley–Meka, then Raghavan (LeanAPAP) | T3 | Lean | gap | M |
| SP-46 | Infinite 3-AP-free sets: best liminf A(N)/r₃(N) | T3 | human | problem | M |
| SP-47 | k = 3 upper exponent beyond 1/6 (target 1/5) | T2 | human | problem | H |
| SP-48 | Regular variation H1: r_k(2N) ~ 2·r_k(N) | T2 | human | problem | H |
| SP-49 | OpenAI Theorem 1.1: human verification and explicit ε_k | T2 | human + AI check | concern | H |
| SP-50 | r₄ exponent > 1/3, hence r₄ = o(r₅) | T2 | human | problem | H |
| SP-51 | Stability and inverse theorems for near-extremal sets | T2 | human + computation | problem | H |
| SP-52 | Existence and value of θ₃ | T1 | human | problem | H |
| SP-53 | Behrend-shape upper bound r₃ ≤ N·exp(−c√log N) | T1 | human | problem | H |
| SP-54 | Super-Behrend construction (θ₃ < 1/2) | T1 | search + human | problem | H |
| SP-55 | r₃ = o(r₄) | T1 | human | problem | H |
| SP-56 | Negative #142: no asymptotic in a fixed class (H5) | T1 | human | blindspot | H |
| SP-57 | The asymptotic formula itself | T1 | human | problem | H |

---

## 1. The catalogue

### T5: plausibly tractable now

#### E142-SP-01 · Lean: #3(k) ⇒ `erdos_142.variants.lower` by dyadic block gluing

- **Statement.** In Lean 4 with Mathlib, prove for each k ≥ 2: if every A ⊆ ℕ with Σ_{a∈A} 1/a = ∞ contains a k-term AP (#3 for k), then r_k(N) = o(N/log N). The route, per V_meaning-logic P2, uses a_m = r_k(2^m)/2^m.
  1. #3(k) implies Σ_m a_m < ∞. Suppose Σ a_m = ∞. Take m in an arithmetic progression of step 2, and put an extremal k-AP-free subset of [2^m] at offset P_m ≥ max(2E, 2^m + E), where E is the end of the previous blocks.
     - No k-AP spans blocks. With one term in the last block, that term is ≤ 2E < P_m. With two or more terms there, d < 2^m and the preceding term falls in the empty gap.
     - Every block ends by 3·2^m, so block m has reciprocal mass ≥ a_m/3.
     - Because a_m is monotone, the sum over every other m still diverges.
     
     This gives a k-AP-free set with divergent reciprocal sum, contradicting #3(k). V_critique V30 checked a version with δ ≤ 1/2 and gap s ≥ 2.
  2. a_m is non-increasing, because r(2n) ≤ 2r(n). So Σ a_m < ∞ forces (m/2)·a_m ≤ Σ_{m/2<j≤m} a_j → 0, and r_k(N) ≤ r_k(2^{m+1}) = o(N/log N).
- **Status.**
  - [D-dossier] V_meaning-logic P2 and V_critique V30 prove the equivalence #3(k) ⇔ Σ_m r_k(2^m)/2^m < ∞ (V30: "block construction with δ ≤ 1/2 and gap s ≥ 2"). V_formal-ai Overclaim 2 ("sufficient only") is wrong (90 C-06). I re-derived the gluing above; I am the same model family.
  - Not formalized.
  - FC is internally inconsistent: `erdos_3` is "research solved" while `variants.lower`, which follows from it, is "research open" (90 D3).
- **Why it matters.** It closes the only open formal variant of #142 within reach without trusting OpenAI's Lean-level quantitative bound (L2). It needs only the statement certified at L3: Comparator certifies the reciprocal-sum theorem, #3. It also repairs FC's inconsistency.
- **Tractability** 5 · **Impact** M · **Class** gap.
- **Prerequisites.**
  - The exact text of FC `erdos_3` and of OpenAI's reciprocal theorem. They may differ: one k versus all k, ℕ versus ℕ⁺.
  - FC conventions: r₀ = r₁ = N (`maxCard_zero`, `maxCard_one`) and r₂ = 1.
  - Mathlib summability lemmas.
- **Attack ideas.**
  - State the result as an implication, so it compiles now and any accepted proof of #3 plugs in.
  - Reuse the block recursion P_m ≥ L_m + 2(P_{m−1} + L_{m−1}) from V_meaning-logic E-12.
  - Prove the analytic lemma (Pringsheim: monotone and summable ⇒ m·a_m → 0) separately.
  - Unorthodox: prove the contrapositive constructively. Its output is an explicit counterexample set, reusable for every #3-type statement.
- **Checkpoints.**
  1. A different model family reviews the informal proof.
  2. Lean: the analytic lemma.
  3. Lean: the gluing lemma for fixed k.
  4. The full implication, with `#print axioms` showing only `propext`, `Classical.choice` and `Quot.sound`.
  5. Composition with an accepted proof of #3 in one toolchain.
- **Best tool.** Lean (AI-assisted proof search) with a human proof plan.
- **Dedup key.** `FORMAL|erdos_3 ⇒ erdos_142.variants.lower|dyadic block gluing`.
- **Cross-refs.** X_other G06 and H4 (a different route); V_meaning-logic P2, E-12, F-14, F-15; V_critique V30; 90 D3 and R5; SP-02; SP-04; SP-06.

#### E142-SP-02 · Lean bridge H4: OpenAI `QuantitativeDensityBound` ⇒ FC `variants.lower`

- **Statement.**
  - Prove `extremalNumber k N = maxCard k N` for k ≥ 2. The two differ at k ∈ {0, 1}: 0 versus N (X_other F4).
  - Derive `variants.lower` from `QuantitativeDensityBound k`: ∃ C, c, η > 0 such that ∀ N ≥ 3, r_k(N) ≤ C·N·exp(−c(log log N)^{1+η}).
  - Both steps in one aligned toolchain.
- **Status.**
  - Proposed as H4 in X_other.
  - An unpublished scratch file from the GPT-6 Astra audit reportedly checked the bridge (V_formal-ai item 13, citing V35; 90 D2).
  - The toolchains differ:
    - OpenAI: Lean v4.34.1, Mathlib d13f23b, pins adc7f12 and HEAD 3344da5;
    - FC: Lean v4.33.1, Mathlib 0df444a, main d0fda09.
- **Why it matters.** It is a second, independent route to the closure in SP-01. Its trust base is larger: L2 is kernel-checked only through third-party replays and is not a Comparator target (90 D1). So SP-01 is the preferred route, and SP-02 is its cross-check.
- **Tractability** 5 · **Impact** M · **Class** gap.
- **Prerequisites.**
  - Ask the user whether Astra's scratch file can be shared; do not redo it blind.
  - Building the OpenAI code needs a sandbox and user approval (00).
- **Attack ideas.**
  - Import only the *statement* of `QuantitativeDensityBound` into FC's toolchain, as a hypothesis. No OpenAI code is needed for the bridge itself.
  - Key asymptotic: c(log log N)^{1+η} − log log N → ∞, so the bound is o(N/log N).
- **Checkpoints.**
  1. The agreement lemma for k ≥ 2.
  2. The asymptotic lemma.
  3. The bridge as an implication.
  4. Comparison with Astra's scratch file; publish with hashes.
- **Best tool.** Lean.
- **Dedup key.** `FORMAL|OpenAI QuantitativeDensityBound ⇒ FC variants.lower|extremalNumber=maxCard (k≥2) bridge`.
- **Cross-refs.** X_other F4, F5, G05, G06, H4; V_formal-ai item 13; 90 D2; 90 R5 Q3; trap T-07.

#### E142-SP-03 · Strict independent replay of the OpenAI family-159 Lean

- **Statement.** In a fresh sandbox:
  1. Build openai/math at 3344da5 from source, without precompiled artefacts and without `lake update`.
  2. Run Comparator in its strictest setting, with nanoda or another external kernel enabled.
  3. Run lean4checker and `lake check --paranoid` (v4.35).
  4. Record `#print axioms` for the manuscript reciprocal-progression theorem and for `manuscriptQuantitativeDensityTheorem`.
  5. Write a Mathlib-only Comparator challenge for `QuantitativeDensityTheorem`.
- **Status.** No lane of this team has done any of this (90 D1).
  - `enable_nanoda` is false in the shipped configuration (X_other F9, G08).
  - `manuscriptQuantitativeDensityTheorem` is not a Comparator target, and `logarithmic` is not in the replayed closure (90 D1).
  - Toolchain risks: Lean issue #16877, and Comparator was merged into core as `lake check` in v4.35 (90 D8).
  - Bloom has not checked that any formalization compiles (V_k4plus V13).
- **Why it matters.** Every formal statement about #142 that leans on OpenAI's work rests on this. It also separates the three layers: L1 (the paper), L2 (the Lean bound) and L3 (the certified #3).
- **Tractability** 5 · **Impact** M · **Class** concern.
- **Prerequisites.** User approval to run untrusted code in isolation, plus a disk and time budget.
- **Attack ideas.**
  - Use two independent kernels and diff the axiom sets.
  - Unorthodox: a mutation test. Plant a false lemma and confirm the pipeline rejects it, which tests the checker as well as the proof.
- **Checkpoints.**
  1. Clean build log with hashes.
  2. Comparator verdict with nanoda enabled.
  3. Axiom lists.
  4. The `QuantitativeDensityTheorem` challenge passes.
  5. The mutation test fails, as it should.
- **Best tool.** Lean in a sandbox. Prefer a non-OpenAI model lane (§5).
- **Dedup key.** `FORMAL|OpenAI family-159 Lean|multi-kernel replay + QDT comparator challenge`.
- **Cross-refs.** X_other F9, G08, G09; 90 D1, D8, R5 Q1–Q4; note 14; V_openai-2026-preprint; trap T-02.

#### E142-SP-04 · Well-posedness kit: non-vacuous formal variants of #142

- **Statement.** Write Lean statements, either `answer`-free propositions or negated variants on the FC #765 model, for:
  - (a) "θ_k exists";
  - (b) liminf and limsup bounds on λ_k;
  - (c) r_k/r_{k+1} → 0;
  - (d) regular variation r_k(2N)/r_k(N) → 2 (H1);
  - (e) a negative #142 relative to an explicitly defined class 𝓕 (H5);
  - (f) the four-level precision ladder as separate propositions: exponent, constant, bounded factor, relative error → 0 (Codex R03).
- **Status.** None exists.
  - None of the ten commits to 142.lean contains a ratio statement (V_k4plus V23).
  - The headline `erdos_142` (`r k N ~ answer k`, with `answer := sorry`) is closed by `answer := r` (I-03; V_blockbusting M36).
  - Nobody has proposed non-vacuous variants (90 D4).
  - History of 142.lean:
    - Θ form until 2026-09-12 (#5810);
    - false by arity from 2026-10-14 to 11-23 (#7327; fixed by #7990, whose message says it fixes #7977);
    - `variants.lower` (an *upper* bound despite its name, hk : 1 < k) was false for k ≤ 1 until #1187;
    - last change c55b4a316a on 2026-11-23.
- **Why it matters.**
  - It makes the target precise.
  - It blocks fake "formal solutions" (X_other G46).
  - It turns SP-05, SP-06, SP-48, SP-52, SP-55 and SP-56 into checkable goals.
- **Tractability** 5 · **Impact** M · **Class** hole.
- **Prerequisites.**
  - FC's CONTRIBUTING.md and the #765 precedent.
  - Whether to open a PR is the user's decision, and outreach is written by the user (00).
- **Attack ideas.**
  - Encode θ_k with `Filter.Tendsto`.
  - For H5, fix 𝓕 first: Hardy field and o-minimal structure are different notions (trap T-24).
  - Give each statement a "witness pair": one model sequence that satisfies it and one that violates it. The Codex countermodel Φ/U (X_codex R10) violates H1 while satisfying every elementary property.
- **Checkpoints.**
  1. All statements compile.
  2. Witness pairs prove non-vacuity.
  3. A different family reviews faithfulness.
  4. Draft PR text for the user.
- **Best tool.** Lean with a human.
- **Dedup key.** `FORMAL|erdos_142 statement family|θ_k, ratio, H1, H5, precision ladder`.
- **Cross-refs.** X_other F1–F3, F7, G01, G02, G10, G18, G43; 90 D4 and R5 Q5; I-02; I-03; trap T-01.

#### E142-SP-05 · The weak ratio theorem: write-up, uniform form, thresholds, novelty

- **Statement.**
  - (i) [D-dossier] Some j ∈ [3, 512] has liminf_N r_j(N)/r_{j+1}(N) = 0. This follows from Bloom–Sisask's 1/9 [P-pre] and O'Bryant (EJC 18 (2011) P59). Kelley–Meka's 1/12 [P-ref] gives j ∈ [3, 4096]; Raghavan gives j ∈ [3, 64] [COND: Raghavan].
  - (ii) [D-here] Uniform form: lim_N min_{3≤j≤64} r_j(N)/r_{j+1}(N) = 0, because the minimum is ≤ (r₃(N)/r₆₅(N))^{1/62} [COND: Raghavan].
  - (iii) [D-here, COND: OpenAI Thm 1.1 = L1] For every k ≥ 3 some j ≥ k has liminf r_j/r_{j+1} = 0, so infinitely many such j exist. Choose K with ⌈log₂K⌉ > 1/ε_k.
  - (iv) The optimal threshold. An upper exponent β > 1/n gives r₃ = o(r_m) for m ≥ 2^{n−1}+1. The thresholds are 65, 33, 17, 9 and 5 for β > 1/7, 1/6, 1/5, 1/4 and 1/3 (the unlock table of X_other O3). Find the smallest m for which r₃ = o(r_m) is provable.
- **Status.**
  - Derived independently three times:
    - 08a line 166 (V_meaning-logic B-14: "mathematics is correct");
    - X_other OPUS142-O3 (row C071);
    - the Codex corpus's "65-separation" (X_codex §4 item 8).
  - Novelty UNVERIFIED. V_meaning-logic B-15: "Absence cannot confirm novelty."
  - Its robustness has been understated: it is unconditional at 513 and 4097 (X_codex X2).
  - Three derivations by correlated models are not three confirmations (trap T-16).
- **Why it matters.** It is the only proven progress on the ratio remark in [Er80], which is Szemerédi's. It also shows where exponent comparison stops: at the power-of-two transitions of ⌈log₂k⌉.
- **Tractability** 5 · **Impact** M · **Class** gap.
- **Prerequisites.** The O'Bryant exponent 1/⌈log₂k⌉, not 1/(k−1) (90 C-11).
- **Attack ideas.**
  - Removing Raghavan's log log loss does not lower 65. Kıral's Zenodo manuscript claims this removal (90 R1 Q1, unverified). At equal exponent 1/6 the comparison becomes a comparison of constants, and Raghavan's internal constant is c = 1/(2^13·100) (V_k3-upper V03). Threshold 33 needs β > 1/6 strictly.
  - Search zbMATH and MathSciNet, and the papers citing O'Bryant, for "r_k(n)/r_{k+1}(n)".
- **Checkpoints.**
  1. A two-page write-up of (i)–(iv), reviewed by another family.
  2. A logged novelty search with coverage limits (feeds 90 R3 Q1).
  3. A Lean statement using SP-31, with the KM or Raghavan bound as a marked hypothesis.
- **Best tool.** Human proof with an AI-assisted literature search.
- **Dedup key.** `STATUS|∃ j≤64 liminf r_j/r_{j+1}=0 (+uniform form, +L1 corollary)|paper proof from literature`.
- **Cross-refs.** X_other O3, C071, G20, G21; 08a line 166; V_meaning-logic B-14, B-15; X_codex §4.8, G12, X2; 90 A2 and R3.

#### E142-SP-06 · The additive gap r_{k+1}(N) − r_k(N) diverges on a density-one set [D-here, new]

- **Statement.**
  - *Lemma G.* For k ≥ 2, M ≥ 0, L ≥ 1 and M + 2L ≤ N: r_{k+1}(N) ≥ r_k(M) + r_{k+1}(L).
  - *Theorem G.* For each k ≥ 2 and each L, the set {N : r_{k+1}(N) − r_k(N) < r_{k+1}(L)} has natural density 0. Hence r_{k+1}(N) − r_k(N) → ∞ along a set of N of natural density 1, and the limsup is ∞.
  - *Open:* is liminf_N (r_{k+1}(N) − r_k(N)) = ∞ (SP-35)?
- **Proof.**
  - Put a maximum k-AP-free set A in [1, M] and a maximum (k+1)-AP-free set B in [N−L+1, N]. Write a (k+1)-AP in A ∪ B as t₁ < … < t_{k+1}; all A-terms come before all B-terms.
    - No B-terms: A is k-AP-free, so it is (k+1)-AP-free.
    - Exactly one B-term: then t₁…t_k is a k-AP in A.
    - Two or more B-terms, and at least one A-term: the common difference is d ≤ L − 1, so the last A-term is ≥ N − 2L + 2 > M.
    - Only B-terms: B is (k+1)-AP-free.
  - Take M = N − 2L. Then r_{k+1}(N) − r_k(N) ≥ r_{k+1}(L) − #{increments of r_k in (N − 2L, N]}.
  - Up to X, r_k has exactly r_k(X) = o(X) increments (Szemerédi). Each increment spoils at most 2L values of N, so the bad N up to X number at most 2L·r_k(X) = o(X).
  - Diagonalize over L.
- **Status.**
  - Derived here on 2026-11-30 PT; single model; novelty unchecked. 90 R3 Q1 lists "r_{k+1}(N) − r_k(N) → ∞" as a novelty question.
  - [OBS, `gap_lemma_check.py`] Lemma G holds on all admissible (N, L) pairs in the data:
    - 5,041 pairs for k = 3 → 4 (N ≤ 142), tight in 2;
    - 3,306 pairs for 4 → 5 (N ≤ 115), tight in 1;
    - 3,306 pairs for 5 → 6 (N ≤ 115), tight in 4.
  - Small-N gaps [OBS, `sp91_checks.py`]:
    - r₄ − r₃ ≥ 3 for 20 ≤ N ≤ 142 (25 at N = 142), with 18 drops;
    - r₅ − r₄ ≥ 2 for N ≥ 20 (17 at N = 115);
    - r₆ − r₅ = 0 at N = 43, 44, 69, 92, 93 and 94.
- **Why it matters.**
  - It is the weakest form of the ratio question, and it is provable now.
  - It isolates the obstruction to the liminf version: bursts of increments of r_k.
  - That is the same "isolated losses" obstruction that blocks H1 (Codex G20).
  - It generalizes r₃(2M) ≥ r₃(M) + 1 (the case k = 2).
- **Tractability** 5 for the write-up · **Impact** M · **Class** gap.
- **Prerequisites.** None beyond r_k = o(N).
- **Attack ideas (for the liminf).**
  - Reflection gives nothing new: both ends see r_k(N − 2L).
  - Increments in a window of length 2L are ≤ r_k(2L) by subadditivity. Beating r_{k+1}(L) with that bound is a ratio statement, so the argument is circular.
  - Unorthodox: a probabilistic alteration that lets A keep some points in the buffer while B avoids the APs those points complete.
- **Checkpoints.**
  1. A different family checks Lemma G.
  2. Lean proof of Lemma G (elementary; a warm-up for SP-01).
  3. Literature search.
  4. Either a liminf proof (SP-35), or a model sequence that obeys every known inequality and has a bounded gap infinitely often.
- **Best tool.** Human proof, then Lean.
- **Dedup key.** `PROOF|r_{k+1}−r_k → ∞ on density-1 set of N|block-plus-buffer lemma`.
- **Cross-refs.** 90 R3 Q1; C1 §5.1–§5.3; SP-35.

#### E142-SP-07 · "No formula of type X": exclusion theorems as negated variants

- **Statement.** Prove, and formalize where Mathlib allows, that r₃ is not asymptotic to any of the following:
  - c·N^α. If α < 1 this contradicts Behrend; if α = 1 it contradicts Roth.
  - N/(log N)^A for any A ≥ 0. This contradicts the (log N)^{1/12} saving of Kelley–Meka.
  - N·exp(−c(log N)^β) with β outside [1/12, 1/2] (unconditional), or outside [1/6, 1/2] [COND: Raghavan].
  
  For k ≥ 4, β ≤ 1/⌈log₂k⌉ (O'Bryant) and β ≥ ε_k [COND: L1]. V_critique V30 notes that Rankin forces ε_k ≤ 1/⌈log₂k⌉.
- **Status.**
  - The mathematics is elementary [D-here, from cited bounds].
  - Limit: the known inequalities do not exclude an oscillating λ₃. The Codex countermodel Φ/U is monotone, 1-Lipschitz, subadditive and almost multiplicative, yet still has sporadic dyadic losses (X_codex R10).
- **Why it matters.**
  - It pins the shape any answer must have.
  - It gives FC non-vacuous negated variants (SP-04).
  - It disposes of AI "solutions" of the wrong shape.
- **Tractability** 5 · **Impact** L–M · **Class** hole.
- **Prerequisites.**
  - Mathlib's Behrend construction and a Roth/corners theorem. Mathlib appears to have both, but I did not verify their names here; check them in the pinned Mathlib.
  - Kelley–Meka is not in Mathlib (X_other G35), so the polylog exclusion takes KM as a hypothesis.
- **Attack ideas.** Prove one master lemma, "if r ~ f then h₃(N) − log(N/f(N)) → 0", and derive each exclusion as a corollary.
- **Checkpoints.**
  1. The power-law exclusion, unconditional, in Lean.
  2. The polylog exclusion with KM as a hypothesis.
  3. The exponent-window exclusion with Raghavan as a hypothesis.
- **Best tool.** Lean with a human.
- **Dedup key.** `FORMAL|negated variants of erdos_142|power law, polylog, exponent window excluded`.
- **Cross-refs.** X_other G01, G18, G19; I-02; X_codex R10.

#### E142-SP-08 · The diagonal model: Behrend shape both ways in Z_p^n with ln p ≍ n

- **Statement.** For G = Z_p^n (p prime) with ln p = α·n, r₃(G) = |G|·exp(−Θ(√ln|G|)). Optimizing α reproduces the constants 2√(2 ln 2) and 2√(ln(24/7)) (I-08, I-09).
- **Status.**
  - [D-dossier] The statement is correct by combination: EHPS Theorem 1.3 gives the lower bound and Ellenberg–Gijswijt the upper bound (V_blockbusting §"I-08 and I-09", M29).
  - "It may well be folklore"; novelty unchecked (90 A12).
- **Why it matters.** It is the cleanest model in which the #142-type question is solved at the level of shape. It makes "Behrend shape" precise, and it is the test-bed for SP-19, SP-28 and SP-37.
- **Tractability** 5 · **Impact** M · **Class** gap.
- **Prerequisites.**
  - The hypotheses of EHPS Theorem 1.3: moduli m_i ≤ m (V_k3-lower V8).
  - The Ellenberg–Gijswijt constant J(p).
- **Attack ideas.**
  - A one-page proof.
  - A J(p)·p table [computed in this pass, `sp91_checks.py`]: 2.7551 (p = 3), 4.4616 (5), 6.1562 (7), 9.5337 (11); lim J(p) = 0.84143.
- **Checkpoints.**
  1. Write-up reviewed by another family.
  2. Literature search: Ellenberg–Gijswijt follow-ups, slice rank, papers citing EHPS.
  3. Explicit constants at both ends.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|diagonal model Z_p^n, ln p≍n|Behrend shape both sides`.
- **Cross-refs.** I-08, I-09, B5; V_blockbusting M29; 90 A12.

#### E142-SP-09 · Certified recomputation of the exact-value frontier

- **Statement.** Recompute with checkable certificates:
  - A003002 for N = 187–211 (r₃(211) = 43; values 194–211 come from Cariboni alone);
  - A003003 to N = 142 (58);
  - A003004 to N = 115 (67), plus the pending draft a(116) = 68;
  - A003005 to N = 147 (95);
  - A262347 (number of maximum sets; b-file to N = 140).

  Certificates: witness sets for lower bounds; DRAT → LRAT proofs, checked by cake_lpr, for upper bounds.
- **Status.**
  - No certificates exist, and Cariboni's method is undocumented (05 line 46).
  - C1's UNSAT steps are uncertified (90 C1).
  - C1's own recomputation matched OEIS at small N (C1 §1, §5.6).
- **Why it matters.** Every finite claim in this folder is conditional on these values: the gaps, the doubling minima, the plateaus, the Ergezer campaign and SP-11.
- **Tractability** 5 for N ≤ 190, 4 for the top values · **Impact** M · **Class** hole.
- **Prerequisites.** C1's `rk_exact.c` (about 33 h for N = 212 alone), and a SAT encoding with reflection symmetry breaking.
- **Attack ideas.**
  - Incremental SAT along N, reusing learned clauses.
  - AP-indexed window-cardinality constraints, in the style of Ergezer's refinement.
  - A different solver family for the cross-check.
- **Checkpoints.**
  1. Certificates for N ≤ 150.
  2. Certificates for N = 187–211.
  3. A second lane re-checks with a different solver.
- **Best tool.** SAT/ILP with exhaustive computation.
- **Dedup key.** `COMPUTE|OEIS A003002–A003005, A262347 frontier|certified recomputation`.
- **Cross-refs.** 05; C1 §1; 90 C1, C2; V_computation-lit; trap T-26.

#### E142-SP-10 · Szekeres at n = 6: is r₃(365) > 64? (And is r₅(469) > 256?)

- **Statement.**
  - Decide whether r₃((3^6+1)/2) = r₃(365) exceeds 2^6 = 64. This locates the first n where Szekeres's equality r₃((3^n+1)/2) = 2^n fails.
  - Same question for the base-5 analogue r₅((3·5^n+1)/4) = 4^n at n = 4 (N = 469).
- **Status.**
  - [OBS; C1 §5.4] The equality holds for n ≤ 5 (N = 2, 5, 14, 41, 122). The k = 5 analogue holds for n ≤ 3 (N = 4, 19, 94).
  - The first failure "is not located anywhere" (90 A15).
  - Wroblewski's lower bounds, which come without witnesses, reach N = 247 (03 line 306).
- **Why it matters.**
  - Where the Cantor-like regime ends is the first datum about the end of pre-asymptotics (X_other G23, G24).
  - A 65-element set is a cheap, decisive certificate.
- **Tractability** 5 for the lower bound; 2 for proving r₃(365) = 64 · **Impact** L–M · **Class** gap.
- **Prerequisites.** None for the search. An upper bound needs the SP-09 tooling.
- **Attack ideas.**
  - Seeded local search (tabu search, annealing) from Behrend-type and Szekeres-perturbed seeds.
  - SAT with "≥ 65" on [365] and symmetry breaking.
  - Unorthodox: let the conjectural "echo" of plateau counts (09 line 93) suggest where extra points fit.
- **Checkpoints.**
  1. The best witness, checked by an independent verifier.
  2. A 65-element set would show that the equality fails at n = 6.
  3. The same pair of checkpoints for r₅(469) against 256.
- **Best tool.** AI-assisted search with SAT.
- **Dedup key.** `COMPUTE|r_3(365) vs 64; r_5(469) vs 256|witness search`.
- **Cross-refs.** C1 §5.4; 90 A15 and R3; 09 "echo"; SP-11.

#### E142-SP-11 · Doubling minima sit at 2·T_n: test r₃(244) = 47 [OBS, new]

- **Statement.**
  - Let T_n = (3^n+1)/2. The data give r₃(2T_n) = 3·2^{n−1} − 1 for n = 2, 3, 4: r₃(10) = 5, r₃(28) = 11, r₃(82) = 23.
  - So r₃(2T_n)/r₃(T_n) = 3/2 − 2^{−n}, which is 1.25, 1.375 and 1.4375.
  - These are the smallest doubling ratios in the k = 3 data. The global minimum is 1.25 at m = 5; the minimum over m ≥ 20 is 1.4375 at m = 41.
  - Prediction for n = 5: r₃(244) = 47.
- **Status.**
  - [OBS, `sp91_checks.py`] Single implementation, three data points. This is a numerology risk (trap T-30). The pattern fails at n = 1 (r₃(4) = 3).
  - Context: Wroblewski's unwitnessed bounds r₃(239) ≥ 47 and r₃(247) ≥ 48 (03 line 306). Given them, the prediction is equivalent to "no 3-AP-free subset of [1, 244] has 48 elements", that is, to a(48) ∈ {245, 246, 247} in A065825 notation.
- **Why it matters.** It is a falsifiable regularity before the asymptotic regime. If it holds, doubling deficits concentrate just after Szekeres points. That bears on H1 (SP-48) and on recursion costs (the price of commitment, X_codex §4.1).
- **Tractability** 5 to falsify; 3 to prove · **Impact** L · **Class** gap.
- **Prerequisites.** A witness checker (trivial). An exact upper bound needs SP-09 and SP-30.
- **Attack ideas.**
  - Search [244] for a 48-element set; one witness falsifies the prediction.
  - Certify witnesses for Wroblewski's 47 at 239 and 48 at 247.
  - Explain 3·2^{n−1} − 1 constructively from the extremal sets at 10, 28 and 82 (C1 `k3_maxsets.csv`).
- **Checkpoints.**
  1. A 47-element witness in [244].
  2. Either a 48-element set (prediction falsified), or none within a stated search budget (weak evidence).
  3. A structural explanation for n = 2–4.
- **Best tool.** AI-assisted search with SAT.
- **Dedup key.** `COMPUTE|min doubling r_3(2T_n)=3·2^{n−1}−1|test at N=244`.
- **Cross-refs.** C1 §5.3, §5.4; X_other G23; SP-10.

#### E142-SP-12 · Replay the late-November cap-set certificates

- **Statement.** Independently verify two unrefereed lower bounds for the cap-set capacity. The upper bound is 2.7551 (Ellenberg–Gijswijt).
  - Lu, arXiv:2611.30110 (23 Nov 2026): Λ > 2.22920646813, "certified by finite enumeration and exact integer comparisons".
  - LaVerdi, 2.2296 (AI-assisted, 25 Nov 2026).
- **Status.** UNVERIFIED (06 lines 43–47 and 69; 90 A13). The record is a moving target, so cite it with dates (90 C-18).
- **Why it matters.**
  - The cap-set capacity is the analogue in which the limit provably exists (Fekete) and the constants do move.
  - A fragile certificate here would be a warning for AI-found construction records in general (SP-18).
- **Tractability** 5 · **Impact** L · **Class** hole.
- **Prerequisites.** The two papers or certificate files; exact integer arithmetic.
- **Attack ideas.** Re-implement the admissibility check from each paper's text, not from the authors' code, and compare products exactly.
- **Checkpoints.**
  1. Lu verified or refuted.
  2. LaVerdi verified or refuted.
- **Best tool.** Exhaustive computation.
- **Dedup key.** `COMPUTE|cap-set capacity lower bounds 2.2292 / 2.2296|certificate replay`.
- **Cross-refs.** 06; 90 A13, C-18, R1 Q6; trap T-27.

#### E142-SP-13 · Finite-range densities δ₃(D): verify 8/27, extend, compress, prove PoC ≤ Δ

- **Statement.**
  - (a) Independently verify Neon 4's report that δ₃(D) = 8/27 for 19 ≤ D ≤ 26. Neon reports V(19) = 14,273,328 (commit e8e976c, 00:05 PT on 2026-11-30; X_codex X9).
  - (b) Extend to D = 27–40.
  - (c) Compute the minimal automaton of the window language and test whether I_k((k−1)D) is compressible (X_codex §6.3).
  - (d) Prove or refute PoC ≤ Δ. Here PoC = r(2m) − max_L T(L) is the price of commitment and Δ = 2r(m) − r(2m) (C2 line 267). It was observed in 50/50 rows (X_codex §6.3); 90 U-08 counts only 9 of those rows as informative.
- **Status.** [D-dossier, C2 §6] The structure is proved:
  - Theorem A, the sandwich max_M r(M)/(M + D) ≤ δ_k(D) ≤ r((k−1)D+1)/((k−1)D+1);
  - Corollary B (Θ-equivalence);
  - Proposition C (ratio-one transfer ⇔ slow variation);
  - Theorem D (the state space is exactly the AP-free family).

  δ₃ = 6/19 for 13 ≤ D ≤ 18. The earlier enclosure [8/27, 875/2774] at D = 19 rested on one implementation (90 U-08). If Neon is right, it is superseded.
- **Why it matters.**
  - δ_k(D) is the cleanest computable sequence tied to r_k by proved inequalities.
  - It shows that finite-range information approaches the asymptotic only slowly. Exact sparse step certificates need #S_D ≥ exp(c′(log D/log log D)^{1/6}) [COND: Raghavan] (X_codex §4.9).
- **Tractability** 5 for (a); 4 for (b)–(d) · **Impact** L–M · **Class** hole.
- **Prerequisites.** Neon's data and claim (`seats/neon-report.md` per X_codex X9). A transfer-matrix solver that is neither Rust nor HiGHS, for independence.
- **Attack ideas.**
  - Myhill–Nerode state merging (Codex R14) for (b) and (c).
  - An exchange argument on halves for (d).
  - Unorthodox: treat δ₃(D) as a regular-language entropy and estimate it by finite automata minimization.
- **Checkpoints.**
  1. 8/27 reproduced by a lane other than Neon.
  2. δ₃(27..30).
  3. Minimal-DFA state counts as a function of D.
  4. A proof of PoC ≤ Δ, or a counterexample at larger m or with unequal splits.
- **Best tool.** Exhaustive computation with SAT/ILP; a human proof for (d).
- **Dedup key.** `COMPUTE|δ_3(D), D≥19|verify 8/27, extend, minimal DFA, PoC≤Δ`.
- **Cross-refs.** C2 §4.7, §6; X_codex §4.3–§4.9 and X9; X_other O4 (row C079); 90 C1 and U-08.

### T4: months, with standard techniques

#### E142-SP-14 · Line-by-line verification of Raghavan (and of the Kıral claim)

- **Statement.** Check two upper-bound claims for k = 3.
  - Raghavan, arXiv:2603.27045 v3 (24 pp). The abstract gives r₃ ≤ N·exp(−c(log N)^{1/6}(log log N)^{−1}); Theorem 1.4 in v3 has (log log N)^{−1/6} (90 C-02). The domain must be pinned: Z/NZ with N odd in v1, {1..N} in v3.
  - Kıral's Zenodo manuscript (29 Nov 2026), which claims exp(−c(log N)^{1/6}) (90 R1 Q1).
- **Status.**
  - Raghavan is unrefereed. Its bookkeeping is in V_k3-upper V03: rank grows by O(L^4) per step to a final O(L^5), and the internal constant is c = 1/(2^13·100).
  - V04 found a harmless typo in the finite-field induction. A sibling audit found two printed errors in v3, both harmless (X_codex X1).
  - Kıral: nobody on this team has read it.
- **Why it matters.** Every [COND: Raghavan] item depends on it: the window 1/6 ≤ θ₃ ≤ 1/2, the threshold 65 and SP-05.
- **Tractability** 4 · **Impact** M · **Class** concern.
- **Prerequisites.** The arXiv HTML of v1–v3; the Bloom–Sisask sifting lemma (Lemma 4.6 credits them; V02); Schoen arXiv:2310.09584 for the radius saving (V03).
- **Attack ideas.**
  - Verify the F_q^n case first (Theorem 1.5, exponent 1/5), then the integer case.
  - Check lemma by lemma with AI assistance, then hand the result to a human specialist (00 pass P10).
- **Checkpoints.**
  1. An annotated proof map.
  2. A verdict on each lemma.
  3. A specialist's verdict (human).
- **Best tool.** Human proof with AI-assisted checking.
- **Dedup key.** `STATUS|Raghavan 2603.27045 (and Kıral)|line-by-line verification`.
- **Cross-refs.** V_k3-upper V01–V05; 90 C-02 and R1; X_codex X1, X2; trap T-03.

#### E142-SP-15 · Exact counts of optimized Behrend and EHPS sets: oscillation and the crossover

- **Statement.**
  - Compute exactly, by generating functions, the sizes B(N) of optimized Behrend-type and EHPS-type constructions for N up to e^{1000}.
  - Measure whether the normalized deficit log(N/B(N))/√log N oscillates, and with what period in √log N.
  - Reconcile the estimates of the crossover at which these sets first beat the base-3 set.
- **Status.**
  - The crossover conflict is OPEN (90 C-09). The estimates are:
    - GGK: the sphere method is best for 10^9 ≤ n ≤ 10^65;
    - C1 and V_computation: N* ≈ 1.741×10^14, for one base-(2m−1) family;
    - note 03: 10^13.5 to 10^17;
    - leading terms: 10^15.7 to 10^17.7.
  - X_other G26 and E8 note a sawtooth in optimized constructions, possibly an artifact.
- **Why it matters.** The question of the forum user jleng01 (inferred name redacted 2026-11-30), whether a full-sequence asymptotic is plausible at all, has a constructive shadow. If even optimized constructions oscillate in normalized deficit, a "formula" may need periodic factors (the dilemma X_other G18).
- **Tractability** 4 · **Impact** L–M · **Class** conflict.
- **Prerequisites.** One count convention for all families (90 R4 Q3), and big-integer arithmetic.
- **Attack ideas.**
  - Exact counts for one family table; plot λ along exponentially spaced N.
  - Unorthodox: Fourier-analyze the deficit against √log N to detect periods.
- **Checkpoints.**
  1. A reconciled crossover table, with conventions.
  2. Oscillation amplitude with error bars.
  3. Whether the amplitude decays.
- **Best tool.** Exhaustive computation.
- **Dedup key.** `COMPUTE|optimized Behrend/EHPS exact counts|oscillation + crossover reconciliation`.
- **Cross-refs.** 90 C-09, R4 Q3; X_other G18, G26; C1 §3; trap T-13.

#### E142-SP-16 · Certified upper bounds for r₃ at moderate N, and the window-LP dead end

- **Statement.**
  - Tabulate the best certified upper bounds U(N) for N ≤ 10^5, built from:
    - the exact values;
    - subadditivity;
    - the cyclic embedding r₃([N]) ≤ r₃(Z_{2N−1});
    - the chain r₃([N]) ≤ r₃(Z_{2N}) ≤ r₃([2N]) ≤ 2r₃([N]) (V_critique V30);
    - convex relaxations.
  - Compare U(N) with the best explicit constructions: the "uncanny valley" of C1 §4.
- **Status.** Partly done in C1 §4.
  - [D-here] *Window-LP lemma.* In Z/MZ, any convex relaxation invariant under translations (and under dilations by units) has a constant optimal solution, by averaging. Take the LP with constraints Σ_{i∈W} x_i ≤ r₃(ℓ) over all AP-windows W of length ℓ ≤ ℓ₀, steps coprime to M and M > 2ℓ₀. Its value is exactly M·min_{ℓ≤ℓ₀} r₃(ℓ)/ℓ. So it is no better than subadditivity: about 43/211 ≈ 0.2038 per element with ℓ₀ = 211.
  - The naive LP gives (k−1)/k (X_codex R27).
  - Only relaxations whose invariant optimum is constrained beyond linear window inequalities can help: Lasserre or theta-type SDPs, or SDPs on local pattern densities.
- **Why it matters.** It is the only way finite computation constrains the valley between constructions and proofs. The lemma saves a lane from a dead end (DE-03).
- **Tractability** 4 · **Impact** L · **Class** gap.
- **Prerequisites.** The exact values (SP-09) and an SDP solver.
- **Attack ideas.**
  - A level-2 Lasserre relaxation on Z/MZ with M around 10^3, block-diagonalized by the group Fourier transform.
  - Flag-algebra-style SDPs on pattern densities in windows of length ≤ 30.
- **Checkpoints.**
  1. A U(N) table with the provenance of every entry.
  2. A write-up of the window-LP lemma, checked by another family.
  3. The first N at which an SDP beats subadditivity, or a documented failure (then record it as a dead end).
- **Best tool.** Exhaustive computation with SDP.
- **Dedup key.** `COMPUTE|r_3 upper bounds N≤1e5|subadditivity + cyclic sandwich + SDP`.
- **Cross-refs.** C1 §4; X_codex R27; I-21; 90 C4; dead end DE-03.

#### E142-SP-17 · Close r₃(212) and replay the Ergezer campaign

- **Statement.** Decide r₃(212) ∈ {43, 44}. Replay Ergezer's artifacts: arXiv:2606.04016 and Zenodo 10.5281/zenodo.20463334, about 108 GB.
- **Status.** Open.
  - Ergezer has 45 top-level chunks (V_structure-variants V13, via 90 C-10):
    - 25 closed by MIP only, with no DRAT;
    - 18 closed by CDCL with DRAT;
    - 2 open (T1c).
  - The granularity does not match the "12.58M chunks" in note 05; unreconciled (C-10).
  - a(44) ∈ {212..215}.
  - The frontier has not moved since 2018 (05 line 41).
- **Why it matters.** A certified closure would show which encodings scale (SP-30). Every claim built on Ergezer is conditional on Cariboni's values (05 line 46).
- **Tractability** 4 · **Impact** L · **Class** hole.
- **Prerequisites.** The SP-09 encodings; storage; a sandbox for third-party artifacts.
- **Attack ideas.**
  - Re-close the 25 MIP-only chunks with DRAT.
  - Attack T1c by cube-and-conquer with AP-indexed window cardinalities.
  - Exploit plateau structure (r₃ = 40 on [174, 193]).
- **Checkpoints.**
  1. DRAT proofs for the 25 MIP-only chunks.
  2. T1c closed, or a 44-element set found.
  3. A certified r₃(212).
- **Best tool.** SAT/ILP.
- **Dedup key.** `COMPUTE|r_3(212)|close T1c + certify Ergezer chunks`.
- **Cross-refs.** 05; 90 C1, C7, C-10, R1 Q5; trap T-26.

#### E142-SP-18 · Beat 7/24: numerical optimization of the EHPS building block

- **Statement.** Find an admissible 2D (or 3D) block (T, f) satisfying f(x) + f(z) ≥ 2f(y) + ‖x−z‖² (90 R4 Q1) with measure above 7/24 in 2D. This would give r₃(N) ≥ N·exp(−(C′ + o(1))√ln N) with C′ < 2√(ln(24/7)) = 2.22004.
- **Status.**
  - No lane has attempted it (90 C3).
  - EHPS say 7/24 "could plausibly be improved" (12 line 484; 90 R4).
  - EHPS is "to appear" in Duke Mathematical Journal (V_k3-lower V9).
- **Why it matters.** It would be the first improvement of the r₃ constant since 2024, and r₄ inherits it (I-40).
- **Tractability** 4 · **Impact** M · **Class** gap.
- **Prerequisites.**
  - EHPS Propositions 2.1–2.2 and the hypotheses of Theorem 1.3 (V_k3-lower V8).
  - SP-19: does the proof accept a generic block?
- **Attack ideas.**
  - Discretize on m×m grids.
  - LLM-guided program search (FunSearch style) over parametrized (T, f); simulated annealing.
  - Certify every candidate in exact rational arithmetic.
  - Unorthodox: non-quadratic convexity moduli (I-45), quasicrystal windows (I-44), 3D blocks.
- **Checkpoints.**
  1. Reproduce 7/24 exactly.
  2. Grid search recovers at least 7/24 − ε.
  3. A certified block above 7/24 at some resolution.
  4. A continuum statement and a transfer proof.
- **Best tool.** AI-assisted search with exact verification.
- **Dedup key.** `CONSTRUCT|EHPS block measure > 7/24|search + exact certificate`.
- **Cross-refs.** I-06, I-44, I-45; X_other G22, G39; 90 C3, R4.

#### E142-SP-19 · The EHPS premises, and the torus-slice wall as a theorem for a precise class

- **Statement.**
  - (a) Does the proof of EHPS Theorems 1.1–1.3 accept a generic admissible block, and must θ = 2 hold?
  - (b) If so, prove that every construction in that class has natural-log constant C ≥ 1.1752 (base 2 ≈ 1.41), using lim J(p) = 0.84143 (I-07).
- **Status.**
  - A heuristic with two hidden premises: generic-block transfer, and θ = 2 for every block (V_blockbusting §"I-07", M28, M46; 90 A12, R4 Q2).
  - Ellenberg–Gijswijt cannot cap constructions that factor through coprime cyclic products (trap T-15), so the class must be defined with care.
- **Why it matters.** "Behrend-sharpness within a restricted class" is the realistic form of the lower-bound question. It also tells SP-18 where its ceiling is.
- **Tractability** 4 · **Impact** M · **Class** issue.
- **Prerequisites.** SP-08, and the EHPS text.
- **Attack ideas.**
  - Define the class as lifts of sets in F_p^n with p → ∞ (the diagonal model).
  - Prove the transfer lemma.
  - Compute the finite-p bound from J(p).
- **Checkpoints.**
  1. Answer (a) from the EHPS text.
  2. A precise class definition.
  3. A proof for that class.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|torus-slice wall for EHPS-type constructions|C_nat ≥ 1.1752 within a defined class`.
- **Cross-refs.** I-07; V_blockbusting M28, M46; 90 A12, R4.

#### E142-SP-20 · The convexity wall: a shape barrier for convex-potential slice constructions

- **Statement.** Prove that sets of digit vectors {x : Φ(x) ∈ window}, with Φ a strictly convex potential and transferred to Z by a digit embedding, cannot beat exp(−c√ln N) in shape. That is, such constructions cannot enter the valley θ₃ < 1/2.
- **Status.** A heuristic (variance/ANOVA argument; 12 B13; I-11). No proof.
- **Why it matters.** Together with SP-19 it is a method barrier on the construction side: any super-Behrend construction (SP-54) must be non-convex (I-13).
- **Tractability** 4 · **Impact** M · **Class** gap.
- **Prerequisites.** Lattice points in convex bodies (Andrews; Bárány–Larman), the sources 90 R4 suggests.
- **Attack ideas.** Concentration of Φ under product measures; a second-moment argument across the digit embedding.
- **Checkpoints.**
  1. A precise class.
  2. A proof for quadratic Φ.
  3. A proof for strictly convex Φ.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|convex-potential slice constructions|√log shape barrier`.
- **Cross-refs.** I-11, I-12, I-13; B13; 90 R4 Q4.

#### E142-SP-21 · Hunter's (1−η)·c_k improvement for k ≥ 4

- **Statement.** Prove the remark in Hunter (arXiv:2401.16106v3 §5.2) that an EHPS-type idea improves the Rankin/O'Bryant constant for k ≥ 4 by a factor (1 − η).
- **Status.**
  - The remark is unproven, and the announced paper was not found (04).
  - For k = 4 the best lower constant is EHPS's, inherited from k = 3 (I-40).
  - 90 R4 lists arXiv:2507.05231 as a Hunter source. Its content was not checked here.
- **Why it matters.** It is the only route on record to a constant improvement specific to k ≥ 4, and it feeds SP-22.
- **Tractability** 4 · **Impact** M · **Class** gap.
- **Prerequisites.** Rankin's iterated quadratic-form construction; the EHPS block lemma.
- **Attack ideas.** Put an EHPS block at the innermost level of Rankin's iteration.
- **Checkpoints.**
  1. Locate Hunter's later work.
  2. A proof sketch for k = 5.
  3. A proof for general k.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|k≥4 lower-bound constant (1−η)c_k|Hunter remark`.
- **Cross-refs.** 04; V_k3-lower V6; I-40; 90 R4.

#### E142-SP-22 · A 4-AP construction beating the inherited EHPS constant

- **Statement.** Find a 4-AP-free construction with r₄(N) ≥ N·exp(−C₄√ln N) and C₄ < 2.22004 (natural log).
- **Status.** None is known (X_other G22; 90 A8). Cubic-surface constructions were never searched (04).
- **Why it matters.** A strict separation of the k = 3 and k = 4 constructions is the only evidence for r₃ = o(r₄) (SP-55) that is available at the constant level.
- **Tractability** 3–4 · **Impact** M · **Class** gap.
- **Prerequisites.** The C1 product construction for k = 4 (90 R4 Q5); Z_m^n search tooling.
- **Attack ideas.**
  - Level sets of cubic forms.
  - Search Z_m^n for 4-AP-free sets denser than the best 3-AP-free sets, then transfer.
  - Unorthodox: start from extremal 3-AP-free sets and add points that complete only 3-APs, never 4-APs (Lemma G mechanics, SP-06).
- **Checkpoints.**
  1. A block in Z_m^n that beats the 3-AP block for 4-APs.
  2. A transfer to Z.
- **Best tool.** AI-assisted search with a human proof.
- **Dedup key.** `CONSTRUCT|4-AP-free sets|constant < EHPS's 2.22004`.
- **Cross-refs.** X_other G22; 90 A8, R3 Q3, R4 Q5; I-40.

#### E142-SP-23 · Explicit lower-order terms in EHPS, and an infinite-set version

- **Statement.**
  - Make EHPS's o(1) explicit: r₃(N) ≥ N·exp(−C√ln N − E(N)) with E explicit.
  - Build one infinite 3-AP-free A with |A ∩ [N]| ≥ N·exp(−C√ln N − E′(N)) for every N.
- **Status.** Not in the dossier as a computation. Elkin gains a Θ(√log n) factor over Behrend (V_critique V29).
- **Why it matters.** It is needed for every finite-N comparison (SP-15), for the infinite version (SP-46) and for the precision ladder (SP-04).
- **Tractability** 4 · **Impact** L · **Class** gap.
- **Prerequisites.** EHPS Theorem 1.3 with constants (V_k3-lower V8: (7/24)^{n/2}/(10^6 m² n³)·∏m_i).
- **Attack ideas.**
  - Do Behrend–Elkin first, then EHPS.
  - For the infinite set, glue optimized blocks at doubly exponential scales.
- **Checkpoints.**
  1. Explicit E for Behrend–Elkin.
  2. Explicit E for EHPS.
  3. The infinite set, with E′ explicit.
- **Best tool.** Human proof with computation.
- **Dedup key.** `PROOF|EHPS explicit error term + infinite set|effective lower bound`.
- **Cross-refs.** V_k3-lower; SP-15; SP-46.

#### E142-SP-24 · Structure of extremal sets: counts, uniqueness islands, the echo, commitment

- **Statement.** Extend A262347 beyond N = 140 and tabulate invariants of maximum 3-AP-free sets:
  - uniqueness: unique at N = 1, 2, 5, 14, 30, 41, 74, 84 and 104, plus 114 and 122 from OEIS (C1 §5.6);
  - single reflection orbits;
  - the "echo" of plateau counts after Szekeres points (09, conjectural);
  - non-nesting (X_other O5, row C082);
  - the price of commitment: in 9 of 50 cases no optimal left half extends (X_codex §4.1);
  - Gowers profiles (I-25);
  - doubling |A + A| (I-42).
- **Status.** Counts verified to N = 108 (C1 §5.6). Nothing beyond N = 140 has been computed.
- **Why it matters.** Any stability or inverse theorem (SP-51), and any recursive construction, must match these data. Uniqueness islands are where SAT certificates are cheapest.
- **Tractability** 4 · **Impact** L · **Class** gap.
- **Prerequisites.** SP-09 tooling; enumeration with symmetry reduction.
- **Attack ideas.** Count with #SAT or BDDs; Fourier and Gowers profiles of every extremal set.
- **Checkpoints.**
  1. Certified counts to N = 160.
  2. An invariant table.
  3. A test of the echo prediction at the next Szekeres point.
- **Best tool.** Exhaustive computation.
- **Dedup key.** `COMPUTE|extremal-set families N>140|counts + invariants`.
- **Cross-refs.** C1 §5.6; 09 lines 93, 419, 443; X_codex §4.1; C2 §4.4.

#### E142-SP-25 · The regime k ≫ ln N, and the threshold k_{1/2}(N)

- **Statement.**
  - Sharpen ⌊N/k⌋ ≤ N − r_k(N) ≤ (2+o(1))·N·ln N/k (12 line 313) to an asymptotic for N − r_k(N) when k/ln N → ∞.
  - Find the asymptotics of k_{1/2}(N) = min{k : r_k(N) ≥ N/2} (I-37).
- **Status.**
  - For k/ln N → ∞, r_k ~ N trivially (I-36). V_blockbusting calls I-36–I-38 "elementary and correct".
  - At k = √N the log factor disappears (Korsky; SP-26).
- **Why it matters.**
  - This is an analogue where asymptotics are provable: #142 is solved to first order here, and the second-order term is a genuine hitting-set problem.
  - It addresses uniformity in k (X_other G27; 90 A7).
- **Tractability** 4 · **Impact** L–M · **Class** gap.
- **Prerequisites.** Hitting-set duality; the exact values from the b-files.
- **Attack ideas.** A random hitting set plus alteration; fractional hitting via LP duality; algebraic hitting sets modulo primes.
- **Checkpoints.**
  1. Exact N − r_k(N) for small N and k.
  2. Removing ln N in the upper bound for k ≥ N^{1/2+ε}.
  3. k_{1/2}(N) up to constants.
- **Best tool.** Human proof with computation.
- **Dedup key.** `PROOF|N−r_k(N) for k≫ln N; k_{1/2}(N)|second-order asymptotic`.
- **Cross-refs.** I-36, I-37, I-38; 12 Q3; 90 A7; SP-26.

#### E142-SP-26 · The √N scale: is the hitting number f(n², n) ~ n, ~2n, or in between?

- **Statement.** Let f(N, k) = N − r_k(N). This reading follows V_blockbusting M37; confirm it from the paper. Korsky (arXiv:2606.01780) gives f(n², n) ≥ n + n^{1−o(1)} and f(p², p) ≤ 2p − (√2 − o(1))√(p/log p). Determine lim f(n², n)/n, if it exists.
- **Status.** Checked as stated (V_blockbusting M37: p + p^{1−o(1)} ≤ f ≤ 2p). The Codex corpus also points to Korsky (X_codex R28).
- **Why it matters.** An uncanny intermediate scale where both bounds are linear in n. It is a candidate for a genuinely provable asymptotic formula for an r_k-type function.
- **Tractability** 3–4 · **Impact** L–M · **Class** problem.
- **Prerequisites.** Korsky's paper; exact small cases.
- **Attack ideas.** Grid geometry (the n-APs in [n²] include the rows of the n×n grid); algebraic constructions over F_p; exact f(n², n) for n ≤ 12.
- **Checkpoints.**
  1. Exact values for small n.
  2. An improved lower bound f(n², n) ≥ (1 + c)·n.
  3. A matching constant.
- **Best tool.** Human proof with exhaustive computation.
- **Dedup key.** `PROOF|hitting number f(n²,n)|asymptotic constant in [1,2]`.
- **Cross-refs.** I-38; V_blockbusting M37; X_codex R28; SP-25.

#### E142-SP-27 · Exact formulas when N is linear in k

- **Statement.** Extend the range N ≤ c(k−1) in which r_k(N) is known exactly. Ahmed–Dybizbański–Snevily (EJC 20(4) (2013) #P29) prove r(k, n) ≤ n − ⌊m/2⌋ for n = m(k−1) + r with r < k−1. They also discuss a generalized Szekeres conjecture and a greedy algorithm that "appears to give an optimal k-AP free sequence infinitely often" (05 line 100).
- **Status.** Partial.
- **Why it matters.** Another provable-asymptotics corner, and exact ground truth for validating SAT tooling.
- **Tractability** 4 · **Impact** L · **Class** gap.
- **Prerequisites.** Exact values for N ≤ 4k and k ≤ 20 (computable).
- **Attack ideas.** Tabulate, conjecture the formula, then prove it for small m by case analysis on block structure.
- **Checkpoints.**
  1. The table.
  2. A conjectured formula.
  3. A proof for m ≤ 3.
- **Best tool.** Exhaustive computation with a human proof.
- **Dedup key.** `PROOF|r_k(N) for N ≤ c(k−1)|exact formula`.
- **Cross-refs.** 05; SP-25.

#### E142-SP-28 · Measure the per-step density-increment cost on Behrend-type sets

- **Statement.** Run a Kelley–Meka/Raghavan-style density-increment step numerically on explicit Behrend and EHPS sets, in Z_N and in the diagonal model. Measure the density gain against the Bohr rank and radius cost. Test the fixed-point heuristic: θ₃ = β would need a per-doubling cost growing like (ln 1/δ)^{1/β − 2} (12 §7; this is the I-05 falsifier).
- **Status.**
  - Not done.
  - 12 says its author did not read Raghavan's per-step costs (12 line 131).
  - V_k3-upper V03 gives the bookkeeping.
- **Why it matters.** It links "what proofs can do" to "what extremal sets look like". A measured cost profile is falsifiable evidence for or against Behrend-sharpness.
- **Tractability** 4 · **Impact** M · **Class** gap.
- **Prerequisites.** Bohr sets in Z_N for N around 10^6; SP-08.
- **Attack ideas.** Find the best large Fourier coefficient and Bohr set by exhaustive search on small N; extrapolate across N.
- **Checkpoints.**
  1. An implementation.
  2. The density gain on Behrend sets.
  3. A fitted cost exponent with stated uncertainty.
- **Best tool.** Exhaustive computation with human analysis.
- **Dedup key.** `COMPUTE|density-increment cost on Behrend sets|cost exponent vs δ`.
- **Cross-refs.** I-04, I-05; V_k3-upper V03; 12 §7.

#### E142-SP-29 · Fully explicit constants and thresholds for KM, BS and Raghavan

- **Statement.** Make the constant c and the threshold N₀ explicit in each upper bound, giving statements of the form "for all N ≥ N₀, r₃(N) ≤ …".
- **Status.**
  - Raghavan's internal constant is c = 1/(2^13·100) (V_k3-upper V03).
  - The KM and BS constants have not been tabulated: V_computation V52 marks them "NOT CHECKED".
- **Why it matters.** It is needed for SP-16 comparisons, for effective versions of SP-05 and SP-06, and for Lean (SP-45).
- **Tractability** 4 · **Impact** L · **Class** gap.
- **Prerequisites.** The papers' internal lemmas.
- **Attack ideas.** Bookkeep lemma by lemma with AI assistance, and cross-check against a symbolic computation.
- **Checkpoints.**
  1. KM explicit.
  2. Raghavan explicit.
  3. The crossover N at which each bound beats the trivial one.
- **Best tool.** Human proof with AI-assisted bookkeeping.
- **Dedup key.** `PROOF|KM/BS/Raghavan upper bounds|explicit c and N₀`.
- **Cross-refs.** V_k3-upper V03; V_computation V52.

#### E142-SP-30 · Proof complexity of exact values

- **Statement.** Measure the size of DRAT/LRAT certificates for "r₃(N) ≤ v" as a function of N (N ≤ 211), fit a growth law, and predict the cost at N = 212, 244 and 365.
- **Status.** Calling this "unexplored" overstates it, and nobody checked the literature (V_beliefs-games M27; 90 A10).
- **Why it matters.** It tells whether the exact-value programme can ever reach SP-10 or SP-11.
- **Tractability** 4 · **Impact** L · **Class** gap.
- **Prerequisites.** SP-09.
- **Attack ideas.** Compare encodings, symmetry breaking and cube-and-conquer splitting by certificate size; study the plateau starts separately.
- **Checkpoints.**
  1. A size table.
  2. A fitted growth law with uncertainty.
  3. A predicted cost for N = 244.
- **Best tool.** SAT.
- **Dedup key.** `COMPUTE|DRAT size for r_3(N)≤v|growth law`.
- **Cross-refs.** I-16; 90 A10.

#### E142-SP-31 · Lean: O'Bryant/Rankin lower bounds for all k

- **Statement.** Formalize r_k(N) ≥ N·exp(−C_k(log N)^{1/⌈log₂k⌉}) (O'Bryant, EJC 18 (2011) P59).
- **Status.** Not formalized. X_other H3 needs it, together with Raghavan, for r₃ = o(r₆₅).
- **Why it matters.** It is required for formal versions of SP-05 and of SP-07 for k ≥ 4.
- **Tractability** 4 · **Impact** L–M · **Class** gap.
- **Prerequisites.** Mathlib's Behrend construction as a template (name to be checked); SP-07.
- **Attack ideas.** Formalize Rankin's iteration generically, with the 3-AP-free inner set as a parameter.
- **Checkpoints.**
  1. k = 4.
  2. Generic k.
  3. The statement used in SP-05 (iii) and (iv).
- **Best tool.** Lean.
- **Dedup key.** `FORMAL|O'Bryant/Rankin lower bound|all k`.
- **Cross-refs.** X_other H3; SP-05; SP-07.

#### E142-SP-32 · [N] versus Z/MZ: an exact-constant transfer

- **Statement.** For odd M, does r₃(Z/MZ)/r₃([⌈M/2⌉]) converge? Does the answer depend on the arithmetic of M (prime versus smooth), and on even moduli and 2-torsion?
- **Status.**
  - Only the sandwich is known (V_critique V30). There is no exact-constant transfer (X_other G28; 90 A9).
  - Even-modulus conventions have not been audited (03).
  - Raghavan's Theorem 1.4 is stated on Z/NZ with N odd (V_k3-upper V02).
- **Why it matters.** An asymptotic for r₃ on [N] gives one on Z/MZ, or follows from one, only through such a transfer.
- **Tractability** 3–4 · **Impact** M · **Class** gap.
- **Prerequisites.** Exact r₃(Z/MZ) for M ≤ 80.
- **Attack ideas.** Compare cyclic and interval extremal sets; use the Fourier structure that is special to prime M.
- **Checkpoints.**
  1. A table of r₃(Z/MZ).
  2. Ratio statistics by factorization.
  3. Proved liminf and limsup bounds.
- **Best tool.** Exhaustive computation with a human proof.
- **Dedup key.** `PROOF|r_3(Z/MZ) vs r_3([M/2])|exact-constant transfer`.
- **Cross-refs.** X_other G28; 90 A9; V_critique V30.

### T3: research projects, each needing one new idea

#### E142-SP-33 · Bad doubling scales: from logarithmic to natural density

- **Statement.** Show that B_ε = {N : r_k(2N) ≤ (2 − ε)·r_k(N)} has natural density 0.
- **Status.**
  - Logarithmic density 0 has been proved three times, independently: 08a P4, X_other O1 (row C063) and C2 Prop G (90 A1). Natural density is open (X_other G32; 90 A3).
  - [D-here] Two remarks:
    - Log density 0 already gives *lower* natural density 0, because lower natural ≤ lower log ≤ upper log ≤ upper natural. Only the upper natural density is open.
    - D(N) = log(2r(N)/r(2N)) changes by O(1/r(N)) per unit step, because r is 1-Lipschitz. So bad N come in runs of length ≫ ε·r(N).
- **Why it matters.** A strictly stronger regularity result, and a step toward H1 (SP-48).
- **Tractability** 3 · **Impact** M · **Class** gap.
- **Prerequisites.** The O1 proof (X_other C062, C063); the window theorem of X_codex §4.7.
- **Attack ideas.**
  - The dyadic telescoping Σ_j D(2^j N) ≤ h(2^J N) controls only long orbits N·2^j. Short orbits are the obstacle, so supplement it with the run structure.
  - Use the window theorem uniformly in the window start.
  - Unorthodox: build a counter-model with positive upper density of bad scales, satisfying every proved property. This would refine the Codex countermodel and show which extra input is needed.
- **Checkpoints.**
  1. A write-up of the lower-density remark.
  2. Upper natural density ≤ c < 1.
  3. Natural density 0, or the counter-model.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|bad doubling scales|natural density 0`.
- **Cross-refs.** X_other O1, G32; 90 A1, A3, R2 Q4; X_codex §4.7, R10.

#### E142-SP-34 · Uniform doubling: is liminf_N r₃(2N)/r₃(N) > 1?

> **12 December 2026 · proof-checked.** The [uniform doubling proof](../../lab/interval_growth/README.md) gives the factor 160/137 for every positive length. The [two-prime comparison](../../lab/scale_growth/README.md) treats the sharp loss as the progression length grows. The historical discussion below predates these results. The lower Matuszewska index refers to growth over varying dilations and does not by itself decide the factor at two. The stronger limit in SP-48 remains open.

- **Statement.** Prove liminf_N r₃(2N)/r₃(N) > 1, a positive lower Matuszewska index for r₃. Each single ratio already exceeds 1, because r₃(2N) ≥ r₃(N) + 1.
- **Status.**
  - The elementary facts give only ratio ≥ 1: r₃(2N) ≥ r₃(N) + 1 and r₃(3m−1) ≥ 2r₃(m) (C1 §5.3).
  - [OBS, `sp91_checks.py` and `gap_lemma_check.py`] Doubling minima:
    - k = 3: 1.25 (m = 5); 1.4375 for m ≥ 20 (m = 41);
    - k = 4: 1.5; 1.647 for m ≥ 20;
    - k = 5: 1.636; 1.75 for m ≥ 20;
    - k = 6: 1.667; 1.727 for m ≥ 20.
  - The tripling ratio r₃(3m)/r₃(m) equals exactly 2.0 at m = 1 and m = 26.
  - [D-here] liminf > 1 follows if r₃(3M) ≥ (2 + ε)·r₃(M) for all large M. The chain is r(2N) ≥ 2r(⌊(2N+1)/3⌋) ≥ 2r(N) − 2r(≈N/3). The data say strict tripling fails at small M.
- **Why it matters.** It is the weakest form of the lower half of H1, and a prerequisite for most soft regularity arguments.
- **Tractability** 3 · **Impact** M · **Class** problem.
- **Prerequisites.** The product constructions r((2M−1)N) ≥ r(M)·r(N) and r(2MN) ≥ r(M)·r(N), from this dossier's notes.
- **Attack ideas.**
  - Multi-scale product constructions.
  - Perturb extremal sets near their ends.
  - Lemma G-style buffers (SP-06).
- **Checkpoints.**
  1. The liminf along a set of density 1.
  2. The liminf over all N.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|liminf r_3(2N)/r_3(N)|>1 (positive lower index)`.
- **Cross-refs.** C1 §5.3; SP-48; X_codex R10.

#### E142-SP-35 · The liminf of the additive gap

- **Statement.** Prove liminf_N (r_{k+1}(N) − r_k(N)) = ∞ for some k ≥ 3. SP-06 already gives divergence on a set of density 1.
- **Status.** Open [D-here]. The data contain zero gaps for k = 5 → 6 up to N = 94 (`sp91_checks.py`).
- **Why it matters.** It is the strongest additive form of the ratio question below r_k = o(r_{k+1}).
- **Tractability** 3 · **Impact** M · **Class** problem.
- **Prerequisites.** SP-06.
- **Attack ideas.**
  - A "no-burst" lemma: r_k(N) − r_k(N − 2L) ≤ r_{k+1}(L) − ω(1) uniformly in N.
  - Or a smarter buffer that tolerates A-points near B (SP-06 attack ideas).
- **Checkpoints.**
  1. A no-burst lemma for k = 3 in some regime.
  2. The liminf.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|liminf (r_{k+1}−r_k)|=∞`.
- **Cross-refs.** SP-06; 90 R3 Q1.

#### E142-SP-36 · The ratio question in F_p^n: where it is provable, and the case F₅^n [D-here, new]

- **Statement.**
  - **(a)** Take p large enough for Elsholtz–Klahn–Lipnik, which gives subsets of F_p^n of size ≫ (0.99p)^n with no 1000-term AP (Des. Codes Cryptogr. 91 (2023) 1443–1452, as cited in 03). Then:
    - Ellenberg–Gijswijt gives r₃(F_p^n) ≤ (J(p)·p)^n with J(p) ≤ 0.9184 < 0.99, so r₃/r₁₀₀₀ → 0 exponentially in n.
    - Each capacity lim_n r_j(F_p^n)^{1/n} exists: products of j-AP-free sets are j-AP-free for j ≤ p, and Fekete applies.
    - Hence some j ∈ [3, 999] has r_j(F_p^n)/r_{j+1}(F_p^n) → 0. This is a **full limit**, not a liminf.
  - **(b)** In F₅^n only k = 3, 4, 5 are meaningful.
    - Every 3-subset of a line is a 3-AP, and every 4-subset is a 4-AP. So r₃ is the largest set with no 3 points collinear in AG(n,5), and r₄ is the largest set with at most 3 points on any line.
    - r₃ ≤ 4.4616^n by Ellenberg–Gijswijt. So r₃(F₅^n)/r₄(F₅^n) → 0 as soon as one block S ⊂ F₅^m with at most 3 points per line has |S|^{1/m} > 4.4616. This holds in particular if Green's Problem 9(iii) has a negative answer.
    - Double counting over lines gives |S| ≤ 3·5^{m−1}, so a single block needs m ≥ 5.
- **Status.**
  - Derived here. The p-range of Elsholtz–Klahn–Lipnik is UNVERIFIED; it is cited only via EHPS and Hunter (03 line 511).
  - Data [single implementation, `f5_pure.py`]:
    - AG(2,5): the exact maximum with at most 3 points per line is 11 (11^{1/2} = 3.317);
    - AG(3,5): at least 39 by random greedy (39^{1/3} = 3.39).
  - The best 4-AP bound in F₅^n is about 5^n/n^c (Green–Tao; 06 line 84). Green's list still asks whether r₄(F₅^n) ≪ N^{1−c} (06 line 92).
- **Why it matters.** "Analogues where asymptotics are provable":
  - (a) is a model in which the ratio question has a full-limit answer for some j;
  - (b) reduces the first F₅^n case to one finite certificate, or to Green's problem.
- **Tractability** 5 for the write-ups of (a) and (b); 3 to decide the F₅^n case · **Impact** M · **Class** gap.
- **Prerequisites.** The Elsholtz–Klahn–Lipnik paper; an ILP or SAT solver for AG(m,5).
- **Attack ideas.**
  - Search AG(5,5) and AG(6,5) for sets with at most 3 points per line beating 4.4616^m. At m = 5 this needs ≥ 1768 of 3125 points, close to the counting limit of 1875, so expect failure; m ≥ 8 is more realistic.
  - Bracket cap₃(5) with known caps in AG(n,5).
- **Checkpoints.**
  1. A write-up of (a), with the hypotheses checked from the paper.
  2. An independent replication of AG(2,5) = 11.
  3. The best sets with at most 3 points per line for m = 4–6.
- **Best tool.** Human proof with SAT/ILP and AI-assisted search.
- **Dedup key.** `PROOF|ratio question in F_p^n (p large) and F_5^n|capacity separation`.
- **Cross-refs.** 06 lines 84, 92; 03 lines 152, 511; I-08; SP-37.

#### E142-SP-37 · The (p, n) twilight regime

- **Statement.** Find the shape of log(p^n/r₃(F_p^n)), or of the Z_p^n analogue, jointly in (p, n). It should interpolate between the power saving n·ln(1/J(p)) at fixed p and the diagonal regime ln p ≍ n (SP-08).
- **Status.** Not studied (12 B14; I-08).
- **Why it matters.** It locates where "integer-like" behaviour begins, and tests whether the constants are continuous across regimes (I-09).
- **Tractability** 3 · **Impact** M · **Class** gap.
- **Prerequisites.** SP-08.
- **Attack ideas.** Treat the regimes ln p ≫ n and ln p = o(n) separately; carries in Z_{p^k}^n (I-10).
- **Checkpoints.**
  1. The regime ln p ≫ n.
  2. The regime ln p = o(n).
  3. A uniform formula.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|r_3(F_p^n) jointly in (p,n)|shape interpolation`.
- **Cross-refs.** I-08, I-09, I-10; B14; SP-08.

#### E142-SP-38 · A density-increment barrier theorem for r₃

- **Statement.** Define a class of Bohr-set density-increment arguments, and prove that they cannot beat N·exp(−c(log N)^{β₀}) for an explicit β₀ < 1/2. Bloom–Sisask expect 1/3, perhaps 1/4 (V_k3-upper V12).
- **Status.**
  - No barrier exists for r₃ (90 A6).
  - The model to imitate is Green–Sawhney §9 (arXiv:2411.17448v2, Prop 9.1). There, density increment on long progressions cannot beat X·exp(−c(log X)^{3/4}) for square differences.
  - 90 C-07 resolved this from the primary source, against V_beliefs-games M22: √log is what they *achieve*.
- **Why it matters.** It decides whether θ₃ = 1/2 could come from increments at all, and it caps SP-47.
- **Tractability** 3 · **Impact** H · **Class** gap.
- **Prerequisites.** Green–Sawhney §9; SP-08 as a test case.
- **Attack ideas.** Transplant Green–Sawhney's obstruction, sets whose long progressions all have near-global density, to Bohr sets. Test the result in F_q^n first (SP-39).
- **Checkpoints.**
  1. An abstract framework.
  2. A barrier in F_q^n.
  3. A barrier in [N].
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|density-increment barrier for r_3|explicit β₀<1/2`.
- **Cross-refs.** 90 A6, C-07, R4 Q4; V_k3-upper V12; X_other G29, G41; trap T-08.

#### E142-SP-39 · Method test-bed: how far can analytic increments go in F_q^n?

- **Statement.** In F_q^n with q fixed, where the truth is a power saving, push a density-increment (non-polynomial) proof toward exponent 1/2 in log N.
- **Status.** Open.
  - Raghavan's Theorem 1.5 gives exp(−Ω((log N)^{1/5}))·N (V_k3-upper V02).
  - Bloom–Sisask call 1/7 "the natural limit of these methods" there (V12).
  - Kelley–Meka transplanted to F_p^n gives only 2^{−κ_p n^{1/9}}·p^n (06 line 58).
- **Why it matters.** If analytic methods cannot reach 1/2 even where the truth is far better, the barrier in SP-38 is likely real. If they can, the obstruction is specific to Z.
- **Tractability** 3 · **Impact** M · **Class** problem.
- **Prerequisites.** Raghavan §4 and the F_q^n bookkeeping (V03).
- **Attack ideas.** Spend the cheap codimension of F_q^n subspaces more aggressively; combine with almost-periodicity.
- **Checkpoints.**
  1. Exponent above 1/5 in F_q^n by increments.
  2. Exponent 1/3.
  3. Exponent 1/2.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|analytic density-increment exponent in F_q^n|reach 1/2?`.
- **Cross-refs.** V_k3-upper V02, V12; 06; SP-38.

#### E142-SP-40 · Protocol portal: number-on-forehead protocols as constructions

- **Statement.** Turn improved number-on-forehead protocols (Exactly-N type) into 3-AP-free or corner-free constructions that beat EHPS, or show that they cannot (B7: "protocols yield constructions").
- **Status.** An idea only (I-23; 07).
- **Why it matters.** A source of non-convex constructions (SP-20, SP-54).
- **Tractability** 3 · **Impact** M · **Class** gap.
- **Prerequisites.** The protocol–construction correspondence as presented in 07 and I-23.
- **Attack ideas.** AI-assisted search over protocol families; translate the protocol cost back to construction density.
- **Checkpoints.**
  1. The dictionary.
  2. Reproduce Behrend from a known protocol.
  3. Any improvement.
- **Best tool.** Human proof with AI-assisted search.
- **Dedup key.** `CONSTRUCT|NOF protocols → 3-AP-free sets|beat EHPS?`.
- **Cross-refs.** I-23; B7; 07.

#### E142-SP-41 · Supersaturation: the minimal 3-AP count at density α

- **Statement.** Narrow the window T(α) ∈ [exp(−C(ln 1/α)^{6+o(1)}), α^{c·ln(1/α)}] for the minimum normalized number of 3-APs in a subset of [N] of density α. The window is the one recorded in this dossier's notes.
- **Status.** Open; it "lives in the same valley" as r₃ (I-30).
- **Why it matters.** Supersaturation and r₃ move together, and gains usually transfer between them.
- **Tractability** 3 · **Impact** M · **Class** problem.
- **Prerequisites.** Varnavides-type averaging with explicit constants (SP-29).
- **Attack ideas.** Count 3-APs in Behrend sets exactly for the upper end; for the lower end, an increment argument with counting.
- **Checkpoints.**
  1. Explicit Varnavides constants.
  2. Improve either exponent.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|3-AP supersaturation T(α)|exponent of ln(1/α)`.
- **Cross-refs.** I-30; 09.

#### E142-SP-42 · Sharp transference to sparse random hosts

- **Statement.** For the random set [n]_p with p ≥ n^{−1/2+ε}, is the largest 3-AP-free subset asymptotically p·r₃(n)?
- **Status.** An idea (I-32). MOR has no counting version for m-subsets (90 A14), so the transfer in 09 is speculative.
- **Why it matters.** A random-host analogue might have an asymptotic relative to r₃ even if r₃ itself has none.
- **Tractability** 3 · **Impact** L–M · **Class** problem.
- **Prerequisites.** Container and transference methods.
- **Attack ideas.** Containers combined with a supersaturation estimate (SP-41).
- **Checkpoints.**
  1. A sharp threshold for p.
  2. The asymptotic ratio.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|r_3([n]_p) ~ p·r_3(n)?|sharp transference`.
- **Cross-refs.** I-32; 90 A14.

#### E142-SP-43 · Counting AP-free sets for k = 3, 4 at every n (MOR Q7.1)

- **Statement.** Show that the number of k-AP-free subsets of [n] is 2^{(1+o(1))·r_k(n)} for every n, for k = 3 and k = 4.
- **Status.**
  - MOR (arXiv:2607.17746, 20 Jul 2026) gives this for k ≥ 5 along an infinite sequence, and 2^{O(r_k)} for k ≥ 3 and every n. It needs γ < 1/2 (Lemma 4.2; Q7.1) (X_codex V5).
  - BLS (IMRN 2017; arXiv:1605.03172) gives "infinitely many n".
  - [D-dossier, 09 line 483; arithmetic re-derived here] The MOR-type smoothness condition h(n) − h(n·e^{−√log n}) → 0 holds for h ≍ (log n)^θ with θ < 1/2 and fails at θ = 1/2, where the difference tends to cθ ≠ 0. The method's boundary is exactly the Behrend exponent.
- **Why it matters.** If counting needs regularity of r_k, then a counting theorem for every n would itself prove regularity (SP-33, SP-48).
- **Tractability** 2–3 · **Impact** M · **Class** problem.
- **Prerequisites.** MOR §4.
- **Attack ideas.** Replace the smoothness condition by an averaged one, which O1-type results supply.
- **Checkpoints.**
  1. Counting along a set of density 1.
  2. Counting at every n.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|#k-AP-free subsets, k=3,4, all n|2^{(1+o(1))r_k}`.
- **Cross-refs.** 09; 90 A14, R2 Q2; X_other G44.

#### E142-SP-44 · Sister problems: #201, #1186 and #1178

- **Statement.** Analyze #142 jointly with three sister problems:
  - #201: G_k(N), the largest k-AP-free subset guaranteed in an arbitrary N-set, versus R_k = r_k. G₃(14) ≤ 7 < 8 = R₃(14), and R_k ≪_k G_k (KSS75).
  - #1186: δ_k, the minimum density of monochromatic k-APs in 2-colourings, where Erdős suggested "perhaps an asymptotic formula".
  - #1178 (ex₃ ≍ n·r_{k−3}, per 90 A11).
- **Status.**
  - No joint analysis exists (X_other G34; 90 A11). Sources: 01 lines 371–412; 09 lines 85 and 198–201.
  - In finite fields δ̃₃ = 1/8 exactly, and 7/192 ≤ δ̃₄ ≤ 17/300 per the site.
- **Why it matters.** #1186 is "a sister case of the asymptotic-formula genre" (01 line 411). An exact flag-algebra answer there would show what a provable formula looks like.
- **Tractability** 3 · **Impact** L–M · **Class** gap.
- **Prerequisites.** The site pages, which a human must fetch because of robots.txt.
- **Attack ideas.**
  - Flag-algebra SDP for δ₄ in [n].
  - Compute G₃(N) for small N.
- **Checkpoints.**
  1. A G₃ table.
  2. An SDP bound for δ₄.
  3. Any implication linking these problems to the r_k ratio question.
- **Best tool.** Human proof with SDP.
- **Dedup key.** `LIT|#201, #1186, #1178 versus #142|joint analysis`.
- **Cross-refs.** 01; 09; X_other G34; 90 A11, R3 Q6.

#### E142-SP-45 · LeanAPAP: Kelley–Meka, then Raghavan, in Lean

- **Statement.** Complete a Lean formalization of the Kelley–Meka bound, and later of Raghavan's.
- **Status.** The state of LeanAPAP was not checked (X_other G35).
- **Why it matters.**
  - It makes SP-05 and SP-07 unconditional as formal statements.
  - It would give the first formal quasi-polynomial-type r₃ bound that does not depend on OpenAI's L2.
- **Tractability** 3 · **Impact** M · **Class** gap.
- **Prerequisites.** The LeanAPAP repository's state; SP-29.
- **Attack ideas.** A blueprint-driven split into lemmas; AI-assisted proof search for routine lemmas.
- **Checkpoints.**
  1. A status audit.
  2. The almost-periodicity lemmas.
  3. The full KM bound.
- **Best tool.** Lean.
- **Dedup key.** `FORMAL|Kelley–Meka (then Raghavan) in Lean|LeanAPAP completion`.
- **Cross-refs.** X_other G35; SP-31.

#### E142-SP-46 · Infinite 3-AP-free sets: the best liminf |A ∩ [N]|/r₃(N)

- **Statement.** Find the supremum, over infinite 3-AP-free sets A, of liminf_N |A ∩ [N]|/r₃(N), and the limsup analogue.
- **Status.** Unknown; Moser gives only the Behrend order (09 lines 346, 430).
- **Why it matters.** It is the infinite version of #142. A positive liminf would be a "uniform extremal family".
- **Tractability** 3 · **Impact** M · **Class** problem.
- **Prerequisites.** SP-23.
- **Attack ideas.**
  - Glue optimized blocks (SP-23).
  - Unorthodox: a compactness argument on extremal sets, using the non-nesting data (X_other O5) as an obstruction.
- **Checkpoints.**
  1. liminf ≥ c > 0 along a set of density 1.
  2. A bound for every N, or an obstruction.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|infinite 3-AP-free A|best liminf A(N)/r_3(N)`.
- **Cross-refs.** 09; SP-23.

### T2: recognized open problems with partial routes

#### E142-SP-47 · Raise the k = 3 upper exponent above 1/6 (target 1/5)

- **Statement.** Prove r₃(N) ≤ N·exp(−c(log N)^{1/5}), or with any exponent above 1/6.
- **Status.**
  - Raghavan gives 1/6 − o(1) [P-pre], and 1/5 in F_q^n (Theorem 1.5).
  - Bloom–Sisask: "1/3 (perhaps 1/4) is the limit of any Bohr-set density increment", and Behrend's 1/2 is "far out of reach" (V_k3-upper V12).
  - 5/41 comes from a lengthy optimisation stated without proof (V12, V21). It is below 1/6 and now moot.
- **Why it matters.**
  - It shrinks the θ₃ window.
  - Any exponent above 1/6 lowers the separation threshold from 65 to 33 (SP-05).
- **Tractability** 2 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-14.
- **Attack ideas.**
  - Cut the integer rank growth per step: O(L^4) per step over O(L) steps (V03).
  - Schoen-type radius savings.
  - Physical-space unbalancing (Shkredov) (V12).
- **Checkpoints.**
  1. Locate exactly where the integer case loses relative to F_q^n.
  2. Exponent 1/6 without the log log loss (cf. Kıral).
  3. Exponent 1/5.
- **Best tool.** Human proof with AI-assisted bookkeeping.
- **Dedup key.** `PROOF|r_3 upper-bound exponent|>1/6`.
- **Cross-refs.** V_k3-upper V01–V05, V12; 02; 90 R1.

#### E142-SP-48 · Regular variation H1: r_k(2N) ~ 2·r_k(N)

- **Statement.** Prove regular variation for some k ≥ 3, or refute it by showing liminf_N r_k(2N)/r_k(N) < 2.
- **Status.** Open (X_other H1, O2, G17; 90 A1, R2).
  - Soft properties cannot decide it: the Codex countermodel Φ/U (X_codex R10), and the matching observation in this dossier's notes, satisfy every known elementary inequality and still have sporadic dyadic losses.
  - Every formula of the form N·exp(−f(log N)) with f′ → 0 implies H1. So H1 is necessary for every "natural" answer.
- **Why it matters.** It is the gate between "an asymptotic exists" and "it does not".
- **Tractability** 2 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-33, SP-34.
- **Attack ideas.**
  - Extremizer information: equidistribution on typical dyadic scales (X_codex §4.7).
  - Stability (SP-51).
  - MOR-type counting (SP-43).
- **Checkpoints.** SP-33, then SP-34, then H1 on a set of density 1, then full H1.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|r_k(2N)/r_k(N) → 2|regular variation`.
- **Cross-refs.** X_other H1, O1, O2, G17, G32; 90 A1, R2; SP-33; SP-34; dead end DE-08.

#### E142-SP-49 · OpenAI Theorem 1.1: human verification and an explicit ε_k

- **Statement.** Give a referee-level check of the 198-page "Quasipolynomial Bounds for Arithmetic Progressions" (OpenAI, 23 Sep 2026), and extract an explicit ε_k. Theorem 1.1 states r_k(N) ≤ C_k·N·exp(−c_k(log N)^{ε_k}) for each fixed k ≥ 3, with the exponent not optimized.
- **Status.**
  - No human has read it (90 D5), and §§3–10 are unformalized.
  - The Lean layer proves only the weaker (log log N)^{1+η} bound, with η ≤ about 0.0856 for the proof's witness (90 C-21).
  - Comparator certifies only #3 (L3).
  - Rankin forces ε_k ≤ 1/⌈log₂k⌉ (V_critique V30).
  - Because ε_k is not explicit, it cannot feed O3-type thresholds (X_other G16).
- **Why it matters.**
  - If L1 holds, every k has some j ≥ k with liminf r_j/r_{j+1} = 0 (SP-05 (iii)).
  - An explicit ε₄ > 1/n would give r₄ = o(r_K) for K ≥ 2^{n−1}+1.
- **Tractability** 2 · **Impact** H · **Class** concern.
- **Prerequisites.** SP-03; a human specialist.
- **Attack ideas.** Split the paper by layers and lemma dependencies; give different chapters to different model families; finish with a human pass.
- **Checkpoints.**
  1. A dependency map.
  2. A verdict on each chapter.
  3. Explicit ε₃ and ε₄.
- **Best tool.** Human proof with AI-assisted checking, plus Lean for selected lemmas.
- **Dedup key.** `STATUS|OpenAI family-159 Thm 1.1|human verification + explicit ε_k`.
- **Cross-refs.** 14; V_openai-2026-preprint; V_k4plus V10, V11; X_other F6, G07, G09, G16; 90 D5; trap T-02.

#### E142-SP-50 · A power-of-two transition: r₄ = o(r₅) from an exponent above 1/3

- **Statement.** Prove r₄(N) ≤ N·exp(−c(log N)^β) with β > 1/3. Then r₄ = o(r₅) follows by O'Bryant, since r₅ ≥ N·exp(−C(log N)^{1/3}).
- **Status.** The best upper bounds for r₄ are Green–Tao's (log N)^{−c} saving (Mathematika 63 (2017) 944–1040; V_k4plus V04) and L1's unspecified ε₄ [P-pre].
- **Why it matters.** It is the first adjacent pair where exponent comparison can work. If Rankin's constructions are sharp, the exponent jumps only at k = 2^n → 2^n + 1 (I-40).
- **Tractability** 2 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-49; quadratic Fourier analysis.
- **Attack ideas.** A Kelley–Meka-type argument for 4-APs via quadratic Bohr sets; first test it in F₅^n (SP-36).
- **Checkpoints.**
  1. An exponent-type bound for r₄ in F₅^n by these methods.
  2. Any exponent β > 0 for r₄ in [N] (explicit).
  3. β > 1/3.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|r_4 upper-bound exponent >1/3|⇒ r_4 = o(r_5)`.
- **Cross-refs.** I-40; V_k4plus V04; SP-49.

#### E142-SP-51 · Stability and inverse theorems for near-extremal 3-AP-free sets

- **Statement.** Describe the structure of 3-AP-free A ⊆ [N] with |A| ≥ (1 − ε)·r₃(N). Does A have Bohr-set structure, Behrend-like local profiles, controlled doubling |A + A|?
- **Status.** Open. The data are in SP-24.
- **Why it matters.** Extremizer information is exactly what soft arguments lack (X_codex G20), and SP-48 needs it.
- **Tractability** 2 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-24.
- **Attack ideas.**
  - Inverse theorems via almost-periodicity.
  - Read pattern statistics off the exact extremal sets (the H_{k,ℓ} observable of X_codex R36).
- **Checkpoints.**
  1. Empirical invariants that are stable across N.
  2. A conjecture with a falsification test.
  3. A partial stability theorem.
- **Best tool.** Human proof with exhaustive computation.
- **Dedup key.** `PROOF|near-extremal 3-AP-free sets|stability/inverse theorem`.
- **Cross-refs.** I-25, I-42; SP-24; X_codex R36.

### T1: moonshots

#### E142-SP-52 · Existence and value of θ₃

- **Statement.** Prove that lim_N log log(N/r₃(N))/log log N exists, and find it.
- **Status.**
  - The window is 1/6 ≤ liminf ≤ limsup ≤ 1/2 [COND: Raghavan]. Unconditionally the lower end is 1/9 (Bloom–Sisask, arXiv only), and 1/12 is refereed (Kelley–Meka).
  - No heuristic model predicts θ₃. "Behrend is sharp" is folklore (X_other G42).
- **Why it matters.** It is the exponent level, level 1 of the precision ladder, of #142.
- **Tractability** 1 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-47 or SP-54, or SP-56 for oscillation.
- **Attack ideas.**
  - Close the window from either side (SP-47, SP-53, SP-54).
  - Unorthodox: a renormalization or fixed-point view of the cost exponent (I-04, I-19).
- **Checkpoints.**
  1. The window narrowed to [1/5, 1/2].
  2. A matching heuristic model.
  3. Equality of liminf and limsup.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|θ_3|existence + value`.
- **Cross-refs.** X_other H2, G13, G14; X_codex R02.

#### E142-SP-53 · A Behrend-shape upper bound r₃(N) ≤ N·exp(−c√log N)

- **Statement.** As titled.
- **Status.** Nothing claims it (V_k3-upper V05). Consequences recorded in this dossier:
  - w(3,k) = k^{Θ(log k)} (Cao, arXiv:2609.31798);
  - W(3,r) = exp(Θ((log r)²)), against the present ln W(3;r) ∈ [c(ln r)², C(ln r)^{6+o(1)}].
- **Why it matters.** It would settle θ₃ = 1/2 and reduce #142 for k = 3 to constants.
- **Tractability** 1 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-38: is there a barrier for increments?
- **Attack ideas.** Methods other than density increment: entropy, SDPs over triples, combinatorial degenerations (I-20 to I-22). First prove Behrend shape in a model where such a method works (B1).
- **Checkpoints.**
  1. A non-increment proof of the shape in the diagonal model.
  2. Exponent 1/3 in [N].
  3. Exponent 1/2.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|r_3 ≤ N·exp(−c√log N)|Behrend-sharp upper bound`.
- **Cross-refs.** V_k3-upper V05; B1; I-20, I-21, I-22.

#### E142-SP-54 · A super-Behrend construction (θ₃ < 1/2)

- **Statement.** Prove r₃(N) ≥ N·exp(−(log N)^β) for some β < 1/2.
- **Status.** None is known.
  - Such a construction must avoid convex-potential slices (SP-20) and self-similar sets (I-12, I-13, B16).
  - No search has been run (90 C3), and finite-N evidence is weak (I-17).
- **Why it matters.** It would refute "Behrend is sharp" and change the form of every candidate formula.
- **Tractability** 1 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-18, SP-20.
- **Attack ideas.**
  - Non-convex, carry-exploiting mechanisms (I-10, I-13).
  - Quasicrystal windows (I-44).
  - NOF protocols (SP-40).
  - LLM-guided program search for block *families* with proved transfer.
- **Checkpoints.**
  1. A family beating the EHPS constant (SP-18).
  2. Growth across decades beating a fitted Behrend curve (weak evidence; I-12, I-17).
  3. A proof.
- **Best tool.** AI-assisted search for building blocks, then a human proof.
- **Dedup key.** `CONSTRUCT|3-AP-free sets with θ<1/2|super-Behrend`.
- **Cross-refs.** I-12, I-13, I-17, I-44; 90 C3, R4; SP-18; SP-20; SP-40.

#### E142-SP-55 · r₃ = o(r₄)

- **Statement.** Prove r₃(N)/r₄(N) → 0. This is the first case of the ratio remark in [Er80], attributed to Szemerédi.
- **Status.** Open.
  - Both functions have Behrend-shape lower bounds, so a proof needs input at the level of constants or structure (X_other G20).
  - Even liminf_N r₄(N)/r₃(N) > 1 appears to be open. Lemma G gives only r₄ ≥ r₃ + ω(1) on a set of density 1 (SP-06).
- **Why it matters.** It is the question Erdős singled out: "we do not even know whether r_k(n)/r_{k+1}(n) → 0" (V_k4plus V22).
- **Tractability** 1 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-22 and constant-level upper bounds.
- **Attack ideas.**
  - A strict separation of constructions (SP-22) plus upper bounds that match EHPS at the constant level.
  - Or a structural augmentation: show that every near-extremal 3-AP-free set extends by a positive proportion of points without creating a 4-AP (SP-06, SP-51).
- **Checkpoints.**
  1. r₄(N) ≥ (1 + c)·r₃(N) for all large N.
  2. limsup r₃/r₄ < 1.
  3. The limit is 0.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|r_3/r_4 → 0|ratio question, k=3`.
- **Cross-refs.** X_other G20, G21; V_k4plus V22; SP-06; SP-22; SP-35.

#### E142-SP-56 · A negative answer: no asymptotic formula in a fixed class (H5)

- **Statement.** For a fixed function class 𝓕 (for example exp-log functions, or a fixed Hardy field), prove that r₃ is not asymptotic to any f ∈ 𝓕. One route is to prove that λ₃ oscillates.
- **Status.** Open.
  - The possibility is "rarely considered" (X_other G19).
  - The erdosproblems forum asks whether an asymptotic should be expected at all, not only along a subsequence (I-01; X_codex V2). That post is from account jleng01; X_codex X8 notes that identifying it with a named researcher (inferred name redacted 2026-11-30) is unverified.
- **Why it matters.** It would answer #142 negatively and explain why no formula has been found.
- **Tractability** 1 · **Impact** H · **Class** blindspot.
- **Prerequisites.** SP-04 (e) to fix 𝓕; trap T-24.
- **Attack ideas.**
  - Find true constraints that the Codex countermodel violates. If none exists in a given class, that class cannot exclude oscillation.
  - Renormalization (I-19): extremal sets at scales T_n and 2T_n (SP-11) as a possible source of periodic behaviour.
- **Checkpoints.**
  1. A precise 𝓕.
  2. Two explicit subsequences with provably different λ₃ limits, which is very hard.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|negative #142 in class 𝓕|oscillation of λ_3`.
- **Cross-refs.** X_other G19, H5; I-01, I-19; X_codex V2, X8, R10.

#### E142-SP-57 · The asymptotic formula itself

- **Statement.** Find an explicit F_k with r_k(N) ~ F_k(N) for some, or all, k ≥ 3. This is Erdős #142: $10000 on the site, and [Er97c] offered $1000 (V_k4plus V22).
- **Status.** Open for every k ≥ 3. Even the order of magnitude is unknown (X_other G12).
- **Why it matters.** It is the problem.
- **Tractability** 1 · **Impact** H · **Class** problem.
- **Prerequisites.** SP-48, SP-52 and SP-53 (or SP-54), then constants and relative error (the precision ladder).
- **Attack ideas.** Climb the precision ladder rung by rung: exponent, constant, bounded factor, relative error. State each rung formally (SP-04) so that partial progress counts.
- **Checkpoints.** Each rung of the ladder.
- **Best tool.** Human proof.
- **Dedup key.** `PROOF|r_k ~ F_k|Erdős #142`.
- **Cross-refs.** X_other G01, G12; X_codex R03; SP-04.

---

## 2. Mapping to the other registers (corecursive deduplication)

Before you open a new item, check whether one of these registers already holds it. Items with no SP entry are listed in §3.

**Codex open-question register (X_codex §6.2)**

| Codex question | SP entries |
|---|---|
| Exponent limit | SP-52 (with SP-47, SP-54) |
| Finite-range slope for arbitrary D | SP-13 |
| Removing exceptional cutoffs | SP-33, SP-48 |
| Affordable recursion | SP-24; dead end DE-09 |
| Lower construction beating the known scale | SP-18, SP-22, SP-54 |
| An adjacent pair with ratio → 0 | SP-05, SP-36 (a), SP-50, SP-55 |
| Entropy route | SP-43 |
| Proof-assistant certification | SP-01 to SP-04, SP-07 |

**Research briefs in 90 §9**

| Brief | SP entries |
|---|---|
| R1 (frontier scan) | SP-12, SP-14, SP-17, and SP-05's literature check |
| R2 (asymptotic existence) | SP-33, SP-34, SP-43, SP-48 |
| R3 (ratio question) | SP-05, SP-06, SP-10, SP-22, SP-44, SP-55 |
| R4 (construction frontier) | SP-15, SP-16, SP-18, SP-19, SP-20, SP-38 |
| R5 (formal) | SP-01 to SP-04 |
| R6 (provenance) | §5 here |

**Gap register in 90 §4**

| Gap | SP entries |
|---|---|
| A1 | SP-33, SP-48 |
| A2 | SP-05 |
| A3 | SP-33 |
| A4 | SP-19, SP-20 |
| A5 | SP-52 |
| A6 | SP-38 |
| A7 | SP-25 |
| A8 | SP-22 |
| A9 | SP-32 |
| A10 | SP-30 |
| A11 | SP-44 |
| A12 | SP-08, SP-19 |
| A13 | SP-12 |
| A14 | SP-42, SP-43 |
| A15 | SP-10 |
| C1 | SP-09, SP-13, SP-17 |
| C2 | SP-09, SP-17 |
| C3 | SP-18, SP-54 |
| C4 | SP-15 |
| C7 | SP-17 |
| D1 | SP-03 |
| D2 | SP-02 |
| D3 | SP-01 |
| D4 | SP-04 |
| D5 | SP-49 |
| D8 | SP-03 |

**X_other: hypotheses, observations and gaps**

| Item | SP entries |
|---|---|
| H1 | SP-48 |
| H2 | SP-52 |
| H3 | SP-05, SP-31 |
| H4 | SP-02 |
| H5 | SP-56 |
| O1 | SP-33 |
| O3 | SP-05 |
| O4 | SP-13 |
| O5 | SP-24 |
| G06 | SP-01, SP-02 |
| G08 | SP-03 |
| G10 | SP-04 |
| G12 | SP-57 |
| G16 | SP-49 |
| G20, G21 | SP-55, SP-05 |
| G22 | SP-22 |
| G26 | SP-15 |
| G27 | SP-25 |
| G28 | SP-32 |
| G32 | SP-33 |
| G34 | SP-44 |
| G35 | SP-45 |
| G41 | SP-19, SP-20 |
| G42 | SP-52 |
| G46 | SP-04; trap T-01 |

**Ideas in note 12**

| Idea | Covered by |
|---|---|
| I-01 | SP-56 |
| I-02, I-03 | SP-04 |
| I-04, I-05 | SP-28 |
| I-06 | SP-18 |
| I-07 | SP-19 |
| I-08, I-09 | SP-08 |
| I-10 | SP-37 |
| I-11 to I-13 | SP-20, SP-54 |
| I-16 | SP-30 |
| I-17, I-18 | trap T-12; dead end DE-02 |
| I-21 | SP-16 |
| I-23 | SP-40 |
| I-25 | SP-24 |
| I-30 | SP-41 |
| I-32 | SP-42 |
| I-36 to I-38 | SP-25, SP-26 |
| I-40 | SP-50 |
| I-42 | SP-24 |
| I-44, I-45 | SP-18 |

---

## 3. Gaps, holes and blindspots of this catalogue

1. **[blindspot]** One model family chose, ranked and rated everything here. The tractability ratings are uncalibrated judgments, and no human has reviewed them. Treat the tiers as hypotheses. A wrong ranking can anchor the other lanes (**[concern]**).
2. **[hole]** I read the two files that appeared after midnight PT only in part (§0).
3. **[gap]** Nothing derived in this pass has been checked by another model family, and none of its novelty is checked. That covers:
   - SP-05 (ii) and (iii);
   - SP-06 (Lemma G and Theorem G);
   - the SP-11 pattern;
   - the window-LP lemma in SP-16;
   - the remarks in SP-33;
   - the reduction in SP-34;
   - SP-36 (a) and (b).

   None of them should be cited until a non-Claude lane has checked it.
4. **[gap]** Several inputs are used without verification:
   - the p-range of Elsholtz–Klahn–Lipnik;
   - my reading of Korsky's f as N − r_k(N), which follows V_blockbusting M37;
   - the names of Mathlib's Behrend and Roth theorems;
   - the contents of arXiv:2507.05231 (Hunter);
   - the Kıral manuscript;
   - Wroblewski's lower bounds, which come without witnesses.
5. **[issue]** The F₅ computations have weak support.
   - AG(2,5) = 11 comes from one pure-Python branch-and-bound implementation.
   - AG(3,5) ≥ 39 is a random-greedy lower bound only.
   - The scipy/HiGHS MILP route failed on this machine, with a MemoryError and OpenBLAS allocation errors.
6. **[gap]** I ran no fresh literature sweep in this pass beyond the dossier. The targeted searches earlier in this session added no frontier result that I could confirm. That is absence of evidence: any entry here may already be settled in an unread 2026 paper (90 R1, priority 1).
7. **[gap]** Many ideas in note 12 have no entry here:
   - I-14 (lattice-gas entropy), I-15 (online/greedy), I-19 (renormalization; used only inside SP-56);
   - I-20 and I-22 (inside SP-53), I-24 (popular differences), I-26 (a continuous #142), I-27 (adelic), I-28 (function fields), I-29 (near-Steiner systems);
   - I-31, I-33 to I-35, I-39, I-41 (inside SP-53), I-43, I-46 (inside SP-43), I-47 to I-52.

   They remain open leads in 12.
8. **[dilemma]** Breadth against depth. 57 entries spread the effort thin. If lanes are scarce, run SP-01 to SP-13 first, then SP-18, SP-33 and SP-38.
9. **[blindspot]** Ethics and process items need the user's decision, not more research (90 §0 item 5): personal identifiers in a public repository, crawler workarounds, internal absolute paths in some ledger headers. I flag them in §6 and act on none.
10. **[blindspot]** The descriptor-driven brief ("weird", "insane", "uncanny"…) invites framing as content. I kept only items with a falsifiable checkpoint; purely rhetorical angles were dropped on purpose.

---

## 4. Provenance of this pass's computations

- **Interpreter:** Python 3.12.10, run as `py -3.12 -I -B`.
- **Inputs:** the OEIS b-files b003002 to b003005 in `opus-dossier/data/`, read only.
- **Location:** the session scratchpad, folder `sp91/`, which is outside the project. The scripts were not copied into the project. A lane that replicates this should re-implement from the descriptions, which keeps the check independent.

| File | SHA-256 | Purpose and outcome |
|---|---|---|
| `sp91_checks.py` | 0ce278535eb60e2c944e8e08b1cf782130795039fceb1af663a1c98741f6a382 | Doubling ratios, additive gaps, J(p). Its MILP branch failed (MemoryError). |
| `sp91_out.json` | 180e18c3bb1cf903cd91c9cea095f2916c8bbb9003e3fb4a36e1b65489f2e61e | Output of the above |
| `f5_lines.py` | a0e6fc950443040392be82527fb16600af08de39c4b6329081d9a1f23e712bab | scipy MILP for AG(n,5). Failed (OpenBLAS allocation). |
| `f5_pure.py` | 12c24bd7e69d70a0a780aa5569ede1395634bfea18e53f3a6d53c61cf53594cf | Pure-Python branch and bound, and random greedy |
| `f5_pure_out.txt` | fe88a7eda69e3e822e5c36e928deb564d4e68e8fa5fc834a5d573282ad6c2344 | "AG(2,5) exact max (<=3 per line): (11, 30)"; AG(3,5) greedy (39, 775) for seeds 0–2 |
| `gap_lemma_check.py` | 0297d297995b79026e0d22bdd2fa6147aa3fbaeb86f1a6d5939160cb5ed8b10a | Lemma G on all admissible (N, L); tripling ratios; Szekeres-point doubling |
| `gap_lemma_out.json` | d3a2ecc6a48ab526e220f9e1e98293d6b00b97ea9d9e6ab0c25c37f9bc96ef84 | 0 violations in 5,041 + 3,306 + 3,306 pairs |

**Numbers quoted in the entries.**
- Doubling minima: k = 3, 1.25 (m = 5), and 1.4375 for m ≥ 20 (m = 41); k = 4, 1.5 (m = 2 and 10), and 1.647 for m ≥ 20 (m = 28); k = 5, 1.636 (m = 13), and 1.75 for m ≥ 20; k = 6, 1.667 (m = 3), and 1.727 for m ≥ 20 (m = 26).
- Tripling minima: k = 3, 2.0 (m = 1 and m = 26); k = 4, 2.2 (m = 6); k = 5, 2.375 (m = 9).
- Values read from the b-files:
  - r₃: r₃(4) = 3, r₃(5) = 4, r₃(10) = 5, r₃(14) = 8, r₃(28) = 11, r₃(41) = 16, r₃(82) = 23, r₃(122) = 32, r₃(211) = 43.
  - r₅ and r₆: r₅(94) = r₆(94) = 64; r₅(115) = 67; r₆(115) = 77.
- J(p)·p: 2.7551 (p = 3), 4.4616 (5), 6.1562 (7), 9.5337 (11).

---

## 5. Proposed division of labour across the models

**Principles.**
1. **The producer and the checker come from different families.** The families are Claude (Fable 5.2, Opus 5.5), GPT (Astra 6.2), Gemini (Neon 4) and the open-weight models in the OpenCode Go lane. Agreement between models is not confirmation (00). Agreement *within* a family counts as one vote.
2. **Vendor conflicts.** An OpenAI-model lane should not be the only verifier of OpenAI artifacts (SP-03, SP-49). A Claude lane should not be the only verifier of theorems derived by Claude (SP-05, SP-06, SP-16, SP-33, SP-34, SP-36).
3. **Registry by dedup key.** A claim carries a date and lapses after 7 days without an artifact. Results go in new files and never edit another lane's files (00). Run other lanes' code only on copies (X_codex X12).
4. **Certificates over verdicts.** A computation counts only with a checkable artifact: a witness, DRAT/LRAT, or Lean with `#print axioms`.
5. **Human-only tasks:**
   - approving sandboxed runs of untrusted code (SP-03, SP-17);
   - all outreach: FC pull requests, specialists, the erdosproblems forum;
   - fetching licensed or robots-restricted sources (Er97c, Va99, site pages);
   - the specialist pass P10 (SP-14, SP-49);
   - the privacy and policy decisions in §3 item 9.

**Lanes.** A reasonable split, by what each lane has shown in this folder:

| Lane | Shown in this folder | Primary items | Checks whose work |
|---|---|---|---|
| **Astra 6.2 (GPT / Codex)** | Exact finite-range certificates, the price-of-commitment experiment, sound literature hygiene (X_codex §0, §4); the scratch bridge (V_formal-ai V35) | SP-09, SP-15, SP-16, SP-17, SP-24, SP-30; witness searches for SP-10 and SP-11; publishing its SP-02 scratch | Claude-derived theorems: SP-05, SP-06, SP-16 lemma, SP-33, SP-34, SP-36 |
| **Fable 5.2 / Opus 5.5 (Claude)** | The dossier notes, the ledgers, the derivations, the Lean planning | Lean: SP-01, SP-02, SP-04, SP-07, SP-31. Write-ups: SP-05, SP-06, SP-08, SP-19, SP-20, SP-33 to SP-35. Maintaining this catalogue | Astra's and Neon's computations (as C2 did); SP-03 replay (a non-OpenAI lane) |
| **Neon 4 (Gemini)** | Exact δ₃(19..26) with a Rust solver and an independent verifier (X_codex X9) | The finite-field portal SP-36, SP-37, SP-39; cap-set replays SP-12; δ₃ beyond D = 26 (SP-13 (b)); sister problems SP-44 | A second SP-03 replay; Astra's SAT certificates |
| **OpenCode Go (open-weight models)** | GLM-authored `seats/` files are cited in X_codex §0; I did not verify which lane produced them | Independent replication with different solvers: SP-13 (a), the third solver for 8/27. Search sweeps: SP-10, SP-11, SP-18, SP-22. A second replay for SP-12. Literature not in English (Chinese, Russian, Japanese; 90 B5), for the novelty checks of SP-05 and SP-06 | Everyone's computations, re-implemented from the written description rather than the code |
| **Human (the user)** | — | The human-only tasks above; final verdicts on SP-14 and SP-49 | — |

**Pairings for the top items.**

| Item | Producer | Checker |
|---|---|---|
| SP-01 | Claude | Gemini |
| SP-02 | Claude, with Astra's scratch file | Gemini |
| SP-03 | Gemini or Claude | OpenCode |
| SP-04 | Claude | Gemini; human (FC maintainers via the user) |
| SP-05, SP-06 | Claude | Astra; OpenCode (literature) |
| SP-07 | Claude | Astra |
| SP-08 | Claude | Gemini |
| SP-09 | Astra | OpenCode |
| SP-10, SP-11 | OpenCode | Astra |
| SP-12 | Gemini | OpenCode |
| SP-13 | OpenCode for (a); Gemini for (b) | Astra |

**Incentives (game-theory notes).**
- **The prize and the race to post.** These reward speed over checking. The registry and the 7-day lapse keep claims from being parked.
- **Vendor self-interest.** It biases each lane toward finding its own vendor's artifacts sound; hence principle 2.
- **Benchmark incentives.** The vacuous `erdos_142` makes trivial "formal proofs" cheap (X_other G46). Score progress only on SP-04-style variants.
- **Correlated verifiers.** They inflate confidence (90 §8). Count families, not agents.

---

## 6. Traps and dead ends

Each item carries one of the ten classes from 00.

### Traps

- **T-01 [hole]** The headline statement is vacuous. `erdos_142` with `answer := sorry` closes with `answer := r` (I-03; V_blockbusting M36). Check every claimed "formal proof of #142" against this (X_other G46).
- **T-02 [conflict]** Do not conflate the three layers of OpenAI family 159:
  - L1, the paper: ε_k unspecified;
  - L2, the Lean bound: (log log N)^{1+η};
  - L3, the Comparator target: #3 only.

  Kernel-checked does not mean faithful (X_other F6, G07; 90 D1).
- **T-03 [conflict]** Version drift in the k = 3 upper bounds:
  - The Bloom–Sisask exposition (arXiv:2302.07211) gives 1/11 in v1 and v2, and 1/12 in v3 and in Ess. Number Th. 2 (2023) 15–44 (90 C-01).
  - 1/9 (arXiv:2309.02353) is arXiv-only (C-04).
  - Raghavan's abstract has (log log N)^{−1}, while Theorem 1.4 in v3 has (log log N)^{−1/6} (C-02).

  Cite the version and the location.
- **T-04 [error]** Stale frontiers. "1/9 is the frontier" is stale. "Raghavan's theorem" overstates an unrefereed preprint (X_codex X1).
- **T-05 [error]** Constant slips:
  - Green's printed 2.218 should be 2.22004 (natural log);
  - CLP's 1.848 is a typo (C-05);
  - never mix natural-log and base-2 constants (C₂ = C/√ln 2).
- **T-06 [error]** The Rankin/O'Bryant exponent is 1/⌈log₂k⌉, not 1/(k−1) (C-11; V_formal-ai V27).
- **T-07 [issue]** Conventions for r₀ and r₁. In FC, r₀ = r₁ = N; OpenAI's `extremalNumber` gives 0; r₂ = 1. Bridges must assume k ≥ 2 (X_other F4; C-08).
- **T-08 [conflict]** Green–Sawhney's barrier is (log X)^{3/4}, for density increment on long progressions; √log is what they achieve (C-07). It is not a √log barrier, and not a barrier for all methods.
- **T-09 [conflict]** The dyadic criterion for #3 is an equivalence, not "sufficient only" (C-06).
- **T-10 [error]** Submultiplicativity is false: r₃(9) = 5 > 4. The plateau-propagation lemma is vacuous, because r₃(2M) ≥ r₃(M) + 1 (C-23).
- **T-11 [error]** Do not propagate the doubling claim of 12 (V_blockbusting M12), "r₁ = 0" (M22), the I-19 "equivalence" (M04) or "extremal sets are not self-similar" (M06). Use the 1/11 data point (C05, M44) only with its arXiv version: per 90 C-01 it is correct for v1 and v2 (T-03).
- **T-12 [blindspot]** Small-N fits are pre-asymptotic. All candidate forms fit about equally well (R² ≈ 0.86; X_codex §6.3). Telling exponents apart needs N around e^{1000} (X_other G24; I-17).
- **T-13 [conflict]** The crossover estimates differ by orders of magnitude (C-09). A claim such as "10^16–10^18" means nothing without its construction family and count convention.
- **T-14 [concern]** Expert expectations are not theorems: "1/3 (perhaps 1/4) is the limit of Bohr-set increments" and "1/7 is the natural limit" in finite fields (V_k3-upper V12). "Behrend is sharp" is folklore without a model (X_other G42).
- **T-15 [error]** The torus-slice wall has two premises: generic-block transfer, and θ = 2. Ellenberg–Gijswijt cannot cap constructions that factor through coprime cyclic products (V_blockbusting M28, M46).
- **T-16 [concern]** Correlated derivations (the Woozle effect). The weak ratio theorem and the log-density O1 were each derived three times, by correlated models. That is not three confirmations (00; 90 §8).
- **T-17 [issue]** The robots.txt of erdosproblems.com disallows AI crawlers, and workarounds conflict with it (C-14). A human must fetch the pages.
- **T-18 [issue]** Tool coverage limits: Firecrawl credits, arXiv HTTP 429, doi.org DNS failures, paywalls. Record them per claim (90 §8).
- **T-19 [concern]** The shared folder changes underneath you. Scripts write outputs in place (X_codex X12), the folder became a git repository mid-work, and certificate sets changed during sessions (X_other G37). Run others' code on copies, and pin hashes.
- **T-20 [concern]** Untrusted code and data: the OpenAI repository, other lanes' scripts, Ergezer's ≈108 GB of artifacts. Use a sandbox, with the user's approval (00).
- **T-21 [concern]** Privacy. Personal identifiers appear in the other dossier's header and in a public repository (X_other; 90 §0). Never copy them, and never send them in external requests.
- **T-22 [issue]** Keyword and identifier collisions: "Sundai Hack 142", "GPT 6 Astra", Kıral's aiXiv/arXiv identifier collision (X_codex §4 item 12). arXiv:2611.03316 is a graphene paper (X_codex V6).
- **T-23 [error]** Attribution traps:
  - the r_k/r_{k+1} remark in [Er80] is Szemerédi's;
  - Er76g is the earliest request for an asymptotic (90 E2);
  - the Er80 off-by-one convention (X_codex §4 item 12);
  - "[name]" for the forum account jleng01 is plausible but unverified (X_codex X8; inferred name redacted 2026-11-30).
- **T-24 [error]** A Hardy field is not an o-minimal structure. H5 (SP-56) needs its class fixed first.
- **T-25 [error]** Logic strength. Over RCA₀, the finite and density forms of Szemerédi are equivalent (V_meaning-logic E-12). Keep the finite statement and the density statement apart when quoting proof-theoretic facts.
- **T-26 [hole]** Finite data without witnesses or certificates:
  - Wroblewski's lower bounds have no witnesses;
  - Cariboni's values for N = 187–211 have no certificates;
  - 25 of Ergezer's chunks were closed by MIP only (90 C1, C-10).
- **T-27 [issue]** Moving targets: cap-set records (C-18), FC files, OpenAI release counts (C-17). Cite them with dates.
- **T-28 [issue]** "Behrend shape" is used both for exponent exactly 1/2 and for "quasi-polynomial" in general (C-19). Say which.
- **T-29 [issue]** Notation collisions: α means four things in the Codex packet, and β_k(D) there is δ_k(D) here (X_codex X3).
- **T-30 [blindspot]** Numerology from four or fewer data points, including this file's SP-11 pattern. Plateau patterns such as the "echo" may be artifacts of the Cantor-like regime (09 line 443).

### Dead ends (do not spend lanes here without a new idea)

- **DE-01 [problem]** Bound comparison cannot give r₃ = o(r₄): both have Behrend-shape lower bounds. Exponent comparison works only across the power-of-two transitions of ⌈log₂k⌉ (X_other G20, G21).
- **DE-02 [problem]** Finite windows cannot certify o(N) (I-18).
- **DE-03 [problem]** LP relaxations. The naive LP gives (k−1)/k (X_codex R27), and AP-window LPs equal the averaging and subadditivity density (SP-16, derived here).
- **DE-04 [problem]** The polynomial method does not transfer to Z: a fixed-characteristic power saving would contradict Behrend (X_codex R24).
- **DE-05 [problem]** Fixed product blocks and fixed alphabets give exponent log_B m < 1 (X_codex R20). Periodic words leave an AP or lose density (R38).
- **DE-06 [problem]** Curve fitting to exact values cannot tell exponents apart (T-12).
- **DE-07 [problem]** Finite-range shortcuts. Bounded step families cannot certify decreasing densities. Exact step-family certificates for k = 3 need #S_D ≥ exp(c′(log D/log log D)^{1/6}) [COND: Raghavan] (X_codex R16–R18, §4.9).
- **DE-08 [problem]** Soft-property proofs of an asymptotic. Monotone, 1-Lipschitz, subadditive and almost multiplicative are not enough; the Codex countermodel Φ/U defeats them (X_codex R10).
- **DE-09 [problem]** Recursion that keeps only maximum states. In 9 of 50 cases no optimal half extends to a global optimum (X_codex §4.1), and extremizers do not nest (X_other O5).
- **DE-10 [problem]** DP or state compression without a proof: state counts grow exponentially in (k−1)D (X_codex G06).
- **DE-11 [problem]** Greedy saturation as a proxy for the maximum: it can be polynomially smaller (X_codex R34, R35).
- **DE-12 [problem]** Self-similar (Cantor or Stanley) constructions are polynomially sparse (12 B16).
- **DE-13 [problem]** Ergodic and compactness methods cannot produce the quantitative statements in this catalogue (X_other G29).

*End of 91. AI-assisted working document, not peer-reviewed.*
