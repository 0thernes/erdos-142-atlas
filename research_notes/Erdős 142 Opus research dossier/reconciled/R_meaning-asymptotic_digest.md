AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cluster reconciler "meaning-asymptotic"), 2026-11-30 PT.

# R · meaning-asymptotic: reconciled digest (cluster ML)

This digest also carries the banner and author line for the cluster's four CSV files, which cannot hold them: `reconciled/ML_claims.csv`, `reconciled/ML_gaps.csv`, `reconciled/ML_conflicts.csv` and `reconciled/ML_nulls.csv`. Paths are relative to `research_notes/Erdős 142 Opus research dossier/`.

## 0. Scope, inputs, method

**Scope.** What "prove an asymptotic formula for r_k(N)" means and whether it is well posed; the formal statements and conventions; logic, computability and the arithmetical hierarchy; and whether an asymptotic exists at all (regular variation, θ_k, subsequence-only behaviour).

**Read in full:** `00_user_playbook_standards.md` (§0, §(a)); `08a_meaning_wellposedness_logic.md`; `22_asymptotic_existence_regular_variation.md`; `V_meaning-logic.md` (114 rows: 85 correct, 19 corrected, 1 wrong, 5 mislabeled, 4 unverified); `V_extra-asymptotic-existence-regular-variation.md` (25 rows: 15 confirmed, 6 corrected, 1 refuted, 3 unverified). **Read by keyword plus the matching sections:** `90_completeness_critique.md` (§2, §3, §4 A/D/E/F/G/H, §5, §6, §7, §9 R2/R5) and `91_subproblems_attack_plans.md` (§0, SP-01 to SP-07, SP-29 to SP-34, SP-43, SP-48, SP-52, SP-56, SP-57, §2, §6). **Leads only** (other models' files, read-only): `FINDINGS.tsv` (GLM register), `X_codex_astra_top_level.md` row R10; notes 23 and `V_extra-ratio-question-and-erdos-sources.md` for one threshold conflict.

**Outputs.**

| File | Rows | SHA-256 (first 16 hex) |
|---|---|---|
| ML_claims.csv | 164 (107 confirmed, 31 corrected, 15 not-checked, 9 unverified, 2 refuted) | 80517921b5b9e764 |
| ML_gaps.csv | 115 (71 open, 42 fixed, 2 accepted) | 38e6fc357e2355ad |
| ML_conflicts.csv | 51 (37 resolved, 6 source-dependent, 5 open, 2 equivocation, 1 moving-target) | d1b475b23bbbbf8a |
| ML_nulls.csv | 27 | 37f9b4dbb244729c |

**Method.** Every one of the 139 ledger row IDs maps to a claim row (checked mechanically); merged rows list every origin in `where_in_dossier`. Ledger verdicts were applied as given; cross-cutting resolutions C1–C22 were applied, and where an input contradicted one, a conflict row was written. The corrected statement is canonical; refuted claims keep their original text.

**Spot checks against primary sources (2026-11-30 PT).**

| ID | What was re-read | Outcome | Rows |
|---|---|---|---|
| SC1 | arXiv abs pages 2302.07211 v1, v2, v3 | v1 (14 Feb 2023) and v2 (1 Apr 2025) say 1/11; v3 (13 May 2025) says 1/12; journal-ref "Ess. Number Th. 2 (2023) 15-44". The V_meaning-logic B-02 addendum ("v2 says 1/12") is wrong. | ML-C-041, ML-X-004 |
| SC2 | arXiv abs pages 2603.27045, 2309.02353, 2302.05537 | Raghavan v1 27 Mar, v2 1 May, v3 15 May 2026, abstract with (log log N)^{-1}, no journal-ref. Bloom–Sisask 1/9: single version, no journal-ref. Kelley–Meka v1 and v6 abstracts give no explicit exponent. | ML-C-040, -042, -043 |
| SC3 | formal-conjectures `142.lean` at main d0fda09 (gh api) | Unchanged since c55b4a316 (2026-11-23); main HEAD still d0fda09; no code hit for `rothNumberNat` or for `extremalNumber maxCard`; no open PR touches 142.lean. | ML-C-001, -017, -031 |
| SC4 | FC issues #8176, #7590 and `3.lean` | #8176 open, 0 comments; #7590 closed 2026-11-25; `erdos_3` still "research solved", so FC's inconsistency persists. | ML-C-011, -015, -024 |
| SC5 | teorth/erdosproblems `data/problems.yaml` @9ccd48d | #142: open, formal_status "unformalized", formalized "yes", forum posts 1, $10000. #3: "open (Lean)". | ML-C-038, -039, -143 |
| SC6 | Project Diderot record of Pollard–Codex; MOR abs page | Diderot v1 (27 Nov 2026), no certificates, "awaits independent mathematical review". MOR: only v1 (20 Jul 2026). | ML-C-154, -134 |

**Exact recomputations** (py 3.12, own code): the constants 2√(2 ln 2) = 2.354820, 2√ln(24/7) = 2.220039, 2√log₂(24/7) = 2.666539 and 2√ln(250/73) = 2.219010; the thresholds 4097, 2049, 513 and 65; the P1 entropy bits 46.2, 85.5, 119.3 and 155.9; the b-file doubling data (D ∈ [0.170, 0.288] on [50, 105], counts 94 and 101; local copy `opus-dossier/data/b003002.txt`, SHA-256 6EFD1E6A…); and the greedy base-3 oscillation (digit DP, N ≤ 3^12).

**Tool failures.** Firecrawl had run out of credits, so arXiv pages were fetched with curl instead. The AMS PDF of Galambos–Seneta returned HTTP 403, as it had for V_extra. erdosproblems.com was not fetched because its robots.txt disallows AI crawlers, so every site and forum fact is an earlier lane's read or a snapshot. There was no MathSciNet or zbMATH access.

**Labels (deviation recorded).** `claim_tag` uses the five tags of 00 §(a) plus **documentary**, for claims about what a source says, a date, or the state of a page or database. Mapping of `glm_label`:
- documentary from a primary source → verified; second-hand → reported;
- refereed paper proof → verified; preprint → paper-only; dossier derivation → derived;
- unreviewed work by another model → unverified;
- numerical → computer-assisted; heuristic → speculation.

`glm_label` names the evidence offered; `verify_status` gives the verdict.

## 1. Canonical corrected picture

Notation: h_k(N) = log(N/r_k(N)), λ_k = log h_k / log log N, θ_k = lim λ_k (if the limit exists), D(N) = log(2r(N)/r(2N)) ∈ [0, log 2].

### 1.1 The precision ladder (ML-C-051, -052)

| Level | Statement | k = 3 | k ≥ 4 |
|---|---|---|---|
| H0 | r_k = o(N) | proved (Roth) | proved (Szemerédi; Lean via #139, ML-C-025) |
| H1 | log r_k ~ log N | classical (Salem–Spencer 1942, Behrend 1946; ML-C-049) | via r_k ≥ r_3 |
| H1′ | r_k ≪ N/(log N)^A for every A | Kelley–Meka 2023 (not 2020; ML-C-048) | formally, via OpenAI Lean (log log N)^{1+η} (ML-C-021) |
| H2 | liminf λ_k > 0 | yes: ≥ 1/12 refereed | only in the OpenAI paper (unrefereed; ML-C-022); formally ≥ 0 |
| H3 | θ_k exists | **open** | **open** |
| H4 | h_k ~ c(log N)^θ | open | open |
| H5 | r_k ≍ f (order of magnitude) | open | open |
| H6 | r_k ~ f (#142 itself) | open | open |
| H7, H8 | second-order terms; fast exact evaluation | open | open |

**Implications, with premises restored.**
- H6 ⇒ H5, and H4 ⇒ H3.
- H3 ⇒ H1 only because Behrend forces θ ≤ 1/2 < 1.
- H5 with f in a Hardy field closed under log ⇒ H3, plus an H4-type asymptotic of f's own shape.

**Domain.** The domain (ℤ/Nℤ or [N]) first matters at H6 (ML-C-035); the two versions agree within a factor 2 (ML-C-034).

### 1.2 The θ₃ window, by evidence level (ML-C-050)

| Evidence admitted | Window | Basis |
|---|---|---|
| refereed only | [1/12, 1/2] | Kelley–Meka (FOCS 2023); Bloom–Sisask, ENT 2 (2023) = arXiv v3; Behrend and EHPS |
| + arXiv-only | [1/9, 1/2] | arXiv:2309.02353 (single version) |
| + Raghavan's preprint | [1/6, 1/2] | arXiv:2603.27045 (log log loss; per C3, Thm 1.4 in v3 has exponent −1/6) |

The exponent is unknown to within a factor of 6, 4.5 or 3 (by evidence level), while #142 needs h₃ to within an additive o(1). On the lower-bound side the EHPS constant is 2.220039 (natural logs) and 555tery's is 2.219010 (C5). At N ≤ 211 these exponents cannot be told apart, and r₃ behaves like N^0.67 (ML-C-113, -133).

### 1.3 Formal state (re-checked 2026-11-30)

- **Vacuity.** `erdos_142 : r k ~[atTop] answer k`, with `answer := sorry`, is closed by `answer := r` plus `IsEquivalent.refl`; so are `isTheta` and `three` (ML-C-002). FC's CONTRIBUTING.md puts meaningfulness out of scope (ML-C-004).
- **`variants.lower`.** `variants.lower (hk : 1 < k) : r k = o(N/log N)` is tagged *research open*. The dyadic criterion #3(k) ⇔ Σ_m r_k(2^m)/2^m < ∞ (V_meaning-logic P2 and V_critique V30; C7) shows that FC's own solved `erdos_3` implies it (ML-C-015, -016). It also follows from OpenAI's Lean bound through a bridge, which nobody has written (ML-C-014, -031).
- **Defect chronology** (ML-C-028, -010):
  1. false for k ≤ 1, until #1187 (2025-11-11);
  2. Θ, too weak, until #5810 (2026-09-12);
  3. false by arity, from #7327 to c55b4a316 (whose message says "Fixes #7977");
  4. the answer-slot loophole, which is permanent.
- **`variants.bloom_sisask`** was never on main. PRs #2834 and #3350 created it and self-certified it, with a `sorry` proof (ML-C-013).
- **Conventions.** FC gives r₀ = r₁ = N; OpenAI gives r₀ = r₁ = 0; both give r₂ = 1 (ML-C-033). AI-generated issue #8176, which asserts r₁ = 0, is still open (ML-C-011).
- **Databases.** The teorth database has #142 open, formal status "unformalized", statement formalized, one forum post; it lists #3 as "open (Lean)" (ML-C-038, -039).
- **Mathlib.** It has `rothNumberNat` (k = 3, on [0, N)), subadditivity, the product lemma and Behrend's bound N·exp(−4√log N). Its docstring is stale, and it has no general-k Roth number (ML-C-018, -019). The bridge `rothNumberNat = r 3` is a short lemma, not yet formalized (ML-C-020).

### 1.4 What counts as "a formula"

- **There is no canonical notion.** The candidates are syntactic or algorithmic (ML-C-059 to -068):
  - syntactic: Hardy's L-field, or a *fixed* o-minimal expansion such as ℝ_an,exp. These are not equivalent (ML-C-072).
  - algorithmic: Wilf's Count/List → 0 and "p-solved"; Pak's own additions (W3), poly(log n), and (W4), n^{o(1)}; Klazar's PIO.
- **Wilf's trivial formula Σ1 is the Lean `answer := r`** (ML-C-071).
- **π(x)** has a Wilf-effective algorithm and an asymptotic formula, but no known (W3), (W4) or PIO formula (ML-C-066). For r_k, (W2) means time o(r_k(N)), which is stronger than o(N) (ML-C-067).
- **Approximation view.** H1 is an N^{o(1)}-factor approximation, H5 a constant-factor one, H6 a (1+o(1))-factor one (ML-C-069).
- **A negative answer** fits as a negated variant, on the FC 765 `second_term` precedent, but never in the value slot (ML-C-030).

### 1.5 Logic and computability

| Topic | Canonical statement | ML |
|---|---|---|
| Hierarchy | Bounds are Π⁰₁; H5 is Σ⁰₂; H6 and "θ_k exists" are Π⁰₃; "∃ explicit e with r_k ~ f_e" is Σ⁰₄. r_k = o(N) collapses to Π⁰₂ by subadditivity. | C-085, -086 |
| Limits | θ_k, if it exists, is Δ⁰₂, and so is c_k under H4 (P5). Implicit parameters in general are not shown Δ⁰₂. Non-computable constants are consistent with everything known. | C-070, -100 |
| Exact algorithms | Testing subsets up to size r_k + 1 takes 2^{N·H₂((r+1)/N)} = 2^{o(N)} time (2^{N^{1−o(1)}} for k = 3; 155.9 bits at N = 211). 08a's "none known" is refuted. | C-082, -081 |
| Tally language | T_k is in NP and is tally. NP-complete ⇒ P = NP; E = NE ⇒ a poly(N) algorithm; no (W1) formula ⇒ E ≠ NE ⇒ P ≠ NP. In HIS85, Book is credited for NE ≠ E ⇒ a tally set in NP − P; the converse is HIS's own. | C-079, -078 |
| Reverse mathematics | The finite van der Waerden theorem is provable in RCA₀; the infinite colour-class form ⇔ BΣ⁰₂. Finite ⇔ density Szemerédi over RCA₀, so ACA₀ ⊢ density form ⇔ PA ⊢ finite form. Friedman's conjecture is about theorems, not proofs. | C-088, -096, -093 |
| Independence | Risk is low but not provably zero; only N₀(ε) in H6 could grow fast (speculation). | C-095 |

### 1.6 Does an asymptotic exist?

- **Status.** Regular variation of r_k (r_k(2N) ~ 2r_k(N)) is open. No proof, refutation, published conjecture or explicit remark was found, which is absence of evidence only (ML-C-111).
- **Free facts** (derived, unrefereed):
  - the elementary inequalities (P1) to (P3) (ML-C-101);
  - both Matuszewska indices equal 1, i.e. r_k is O-regularly varying (not ledger-checked; re-derived here) (ML-C-116);
  - doubling regularity ⇔ full regular variation (ML-C-117);
  - any Hardy-field asymptotic forces regular variation (ML-C-118);
  - along doubling chains the density is exactly non-increasing, so regular variation can fail only through downward "cliffs" (ML-C-120).
- **Bad doubling scales B′_ε = {N : D(N) > ε}.**
  - Logarithmic density 0, with rate (log X)^{α_k}/ε (ML-C-105; not ledger-checked).
  - D1 log-uniform continuity and the D2 window bound (ML-C-121, -122; spot-checked).
  - Upper natural density ≤ 1 − κ(ε), from D4 (ML-C-123; unchecked).
  - **D5:** regular variation ⇔ B′_η finite for every η ⇔ natural density 0 ⇔ finite log-measure (ML-C-124). So 91 SP-33's "natural density 0" *is* regular variation (C18).
- **No-go for soft proofs.**
  - 22's cliff model satisfies (P1) to (P3) and the block-gap inequality exactly up to 1.2·10⁷ (90.9M digit-product pairs, independently replicated), with natural fractions 0.56, 0.51 and 0.47 for B_{0.3} (ML-C-125).
  - X_other's N02 model violates r(3N) ≥ 2r(N) (ML-C-127).
  - The Codex Φ/U model was checked only as "almost multiplicative" (ML-X-025).
- **Why counting papers say "infinitely many n".**
  - MOR's condition (9) fails at θ = 1/2 even under perfect regularity (ML-C-129).
  - MOR Lemma 4.2 needs α < 1/2, which holds only for k ≥ 5; BLS Lemma 3.2 uses the same pigeonhole (ML-C-135, -139).
  - MOR's results: 2^{O(r_k)} subsets for all n when k ≥ 3, and 2^{(1+o(1))r_k} along infinitely many n when k ≥ 5 (ML-C-136).
  - Pollard–Codex (AI-written, unreviewed) claims the sharp count on a set of logarithmic density one (ML-C-154).
- **Sister problems.**
  - Arithmetic-dependent asymptotics are real elsewhere: #765's second-order term, the sum-free count by parity, maximal sum-free sets mod 4 (ML-C-148).
  - The existence of the C₆ limit is open (ML-C-149).
  - First-order residue-class constants are impossible for r_k (ML-C-131).
- **Opinions.**
  - Account jleng01 asked on 9 Aug 2026 why one should expect an asymptotic beyond a subsequence (ML-C-142, -143; the identity behind the account is unverified).
  - Bloom's post of 17 Jul 2026 was not found (ML-C-147).
  - MOR believe the sharp count holds at all n (ML-C-137).
  - Note 22's bet that regular variation is probably true is speculation (ML-C-162).

## 2. Corrections (note claim → corrected claim)

| Note claim | Corrected | Evidence | ML |
|---|---|---|---|
| 08a: no 2^{o(N)} algorithm for r₃ is known | An elementary 2^{o(N)} exact algorithm exists; open are 2^{N^{1−ε}} and poly(N) | V_meaning-logic D-09, P1 | C-081, C-082 |
| 08a: `erdos_3` is "in the same file" and "strictly harder" | They are in different files; #3 ⇒ `variants.lower` by the dyadic criterion | F-15, P2, V_critique V30 | C-015, C-016 |
| 08a: `variants.bloom_sisask` was "removed" | It never existed on main; the PRs created and self-certified it | F-13, W-05 | C-013 |
| 08a: #7590 was fixed by #7990 | c55b4a316's message says "Fixes #7977" | F-10 | C-010 |
| 08a: three-stage bug history | Four stages, beginning with the k ≤ 1 falsity | F-27 | C-028 |
| 08a: a negative answer "cannot be expressed" | Not in the value slot, but yes as a negated variant (FC 765) | F-29 | C-030 |
| 08a: k = 3 beats every log power "since 2020" | Since Kelley–Meka, 2023 | B-08 | C-048 |
| 08a: H4 ⇒ H3 ⇒ H1 and Hardy ⇒ H3 stated as plain implications | Premises needed: θ < 1; a Hardy field closed under log | B-12 | C-052 |
| 08a: (W1)–(W4) all attributed to Wilf | (W3) and (W4) are Pak's | C-02 | C-060 |
| 08a: π(x) "has both" | Only in Wilf's weak sense | C-08 | C-066 |
| 08a: "the constant in any formula" is Δ⁰₂ | True for θ_k, and for c_k via P5, but not in general | C-12, P5 | C-070 |
| 08a: Hardy field "equivalently" o-minimal | Not equivalent; a structure must be fixed | W-01 | C-072 |
| 08a: HIS85 credits Book for E = NE ⇒ sparse NP ⊆ P | The attribution is inverted | D-06 | C-078 |
| 08a: van der Waerden is provable in RCA₀ | Only the finite form; the infinite form ⇔ BΣ⁰₂ | E-04, P3 | C-088 |
| 08a: (a)–(d) "do not force" regular variation | "Not known to force"; models support the claim but do not prove it | S-08, V22-21 | C-110 |
| 08a: "Q6 shows" the bad set is log-sparse | The proof needs P4, or D1 to D3 | W-02 | C-106 |
| 08a, 22: the greedy base-3 ratio is 1 or 1.29 | Its range is [1, 1.548563]; 1.29152 is an interior limit point | exact recomputation (lead: GLM GR24) | C-109 |
| V_meaning-logic B-02: arXiv v2 says 1/12 | v1 and v2 say 1/11; v3 and the ENT version say 1/12 | SC1, C1, 90 C-01 | C-041 |
| Note 23: refereed threshold j ≤ 2048 | j ≤ 4096 (k ≥ 4097), because no refereed version uses 1/11 | C17, SC1 | C-053, X-005 |
| 91 SP-33: natural density 0 is "a step toward H1" | It is equivalent to regular variation | 22 D5, C18 | C-124, X-022 |
| 91 SP-34: asks for "a positive lower Matuszewska index" | Both indices already equal 1; the open question is uniform doubling | 22 Q1 | C-116, X-026 |
| 22: MOR Thm 1.9 extends BHMNW to all n | Only for sets with no positive or negative copies (Remark 1.10) | V22-05 | C-138 |
| 22: BLS's M(n) multiplies by log^{3k} n | It divides by log^{3k} n | V22-07 | C-140 |
| 22: with a = 0.5, U(12) = 7 | U(12) = 8 = 2U(4) | V22-22 | C-126 |
| 22: the independence example lies "within the window" | It dips below Raghavan's 1/6 for k = 3 | V22-24 | C-119 |
| 22: "no public record" of Pollard–Codex | A Diderot v1 record exists (re-checked) | V22-19, SC6 | C-154 |
| 22: cap-set capacity bounds 2.2292…–2.7551… | 2.2296 (unverified) to 2.756 | V22-23, C21 | C-155 |
| 22: sister problems are irregular "for a different reason" | They also use the same growth pigeonhole (Morris–Saxton) | V_extra omission 3 | C-157 |
| 22: forum claims tagged [PROVEN] | Second-hand and unverified | V_extra overclaim 1 | C-091, C-147 |

## 3. Falsifiers for the headline claims

1. **The Lean headline is vacuous** (ML-C-002). *Refuted by:* a pinned build in which `def erdos_142.answer k := fun N => (r k N : ℝ)` plus `IsEquivalent.refl` fails to close `erdos_142`, or a later commit that changes the statement's shape. *How to look:* watch `gh api …/commits?path=FormalConjectures/ErdosProblems/142.lean`; compile at the pinned commit.
2. **FC's solved `erdos_3` implies its open `variants.lower`** (ML-C-015, -016). *Refuted by:* a k-AP crossing two blocks of the gluing construction, or a mismatch between FC's `erdos_3` statement and the reciprocal-sum form. *How to look:* the Lean formalization in SP-01, reviewed by a different model family.
3. **The θ₃ window is [1/12, 1/2] refereed** (ML-C-050). *Refuted by:* a valid 3AP-free construction with h₃ = O((log N)^θ) for some θ < 1/12, which would contradict Kelley–Meka; or a proof that h₃ ≫ (log N)^θ for some θ > 1/2, which would contradict Behrend; or an erratum or withdrawal. *How to look:* arXiv versions and errata of 2302.07211, 2309.02353 and 2603.27045.
4. **Regular variation is equivalent to finiteness, and to natural density 0, of the bad doubling scales** (D5, ML-C-124). *Refuted by:* a sequence satisfying (P1) to (P3) for which B′_η is infinite but has natural density 0. *How to look:* formalize D1 and D5 (Mathlib already has the k = 3 subadditivity and the product lemma); get a check from another model family.
5. **Any Hardy-field asymptotic forces regular variation** (ML-C-118). *Refuted by:* an f in a log-closed Hardy field with r_k ~ f but r_k not regularly varying. *How to look:* re-derive the step g′(t) → ρ = 1 for g(t) = log f(e^t).
6. **A 2^{o(N)} exact algorithm exists, and a proof of no poly(N) algorithm would give E ≠ NE** (ML-C-082, -079). *Refuted by:* an error in Σ_{m ≤ r+1} C(N, m) ≤ 2^{N·H₂((r+1)/N)}, or a flaw in the padding step. *How to look:* recompute at N ≤ 211 (done: 155.9 bits at N = 211); write a formal check.
7. **Regular variation is open, with no source either way** (ML-C-111). *Refuted by:* any paper or expert note that proves, refutes or conjectures regular variation of r_k. *How to look:* zbMATH and MathSciNet searches for "regularly varying" with "arithmetic progression" or "Roth"; arXiv alerts; a human read of the erdosproblems forum.

## 4. Weird, opposite and distorted angles (kept, tagged)

- **The prize is for compression.** Wilf's Σ1 is `answer := r`, so every problem "has a formula", namely itself; the prize really pays for a much simpler f with ratio → 1 [derived].
- **A corrective answer the format cannot hold.** "No explicit asymptotic exists" answers a question with a false presupposition, and the value-question format cannot score it [derived].
- **The uncomputable-constant world.** The formula could be a theorem whose constant nobody can write down [speculation].
- **The tally barrier.** Proving that r_k is hard to compute would separate P from NP, while the general version of the problem is NP-complete; the canonical instance is protected by being too simple to describe [derived].
- **The data are blind.** At N ≤ 211 every exponent fits, and r₃ looks regularly varying with index 0.67, the wrong index [numerical].
- **The inverse problem.** By inversion, #142 is "how long must an interval be to hold k numbers with no average-triple?" (A065825) [derived].
- **Silly k.** The formal statement must still answer k = 0, 1, 2, with convention-dependent values; the variant named "lower" is an upper bound [documentary].
- **The benchmark loophole on this very problem.** An AI-generated PR self-certified a #142 variant [documentary].
- **Distorted formulas.** "log r_k ~ log N" and "N − r_k ~ N" are true and useless [derived].
- **Unequal quantifier depth.** Subadditivity makes o(N) Π⁰₂ but leaves ~ at Π⁰₃ [derived].
- **The dual #142.** An asymptotic formula for the set of bad scales [speculation].
- **Hardy fields as judge.** An o-minimal definition of "explicit" [proposal; the class must be fixed].
- **One-sided irregularity.** The maximum r_k cannot swing upward along doubling chains, while the greedy set oscillates in [1, 1.5486]: the maximum is smoother than near-extremal objects [derived].
- **The uncanny-valley ladder.** Every natural strengthening of "log density 0" is already the whole of regular variation; the only free intermediates are odd ones (upper density < 1 − κ with κ ~ 2^{−O(1/ε²)}) [derived].
- **Tangent cone at infinity.** Blow-up profiles g(λ) with regular variation ⇔ g(λ) = λ [heuristic].
- **Nevanlinna portal.** B_ε is a Borel-type exceptional set; whether it is finite is the whole problem [heuristic].
- **Invisible irregularity.** The constructions are smooth at every N, so any irregularity would have to come from the unknown extremizers [heuristic].
- **Opposite inequalities coexist.** Croot–Sisask force density drops between N and a polylog scale, while regular variation forbids drops between N and 2N [derived].
- **Distorted Fekete.** The "capacity of [N]" is 1; the cap-set ratio-regularity question sits one level up [speculation].
- **Discrete regular variation.** It is valid only because r_k is monotone (Galambos–Seneta) [citation unverified].
- **The Hardy-field kill shot.** Infinitely many cliffs would refute every Hardy-field answer at once [derived].
- **Residue-class formulas.** Impossible for r_k at first order, possible for the counts I_k [derived].
- **Counting as a detector.** Counting detects regularity in one direction only [heuristic].
- **Existence versus value.** Cap sets have existence without value; r_k has neither; #765 has both at first order [heuristic].
- **Where the barrier sits.** Regular variation is an existence-without-value statement, usually proved by an exact identity like Fekete; r_k has none [speculation].

## 5. Conflicts summary

**Counts.** 51 conflicts: 37 resolved, 6 source-dependent, 5 open, 2 equivocations, 1 moving target.

**Open:**
- ML-X-018: whether the elementary constraints force regular variation (supported by models, not proved);
- ML-X-025: the scope of the Codex countermodel against the exact digit product;
- ML-X-036: the sum-free constants (Sapozhenko review against Omel'yanov);
- ML-X-041: Bloom's 17 Jul 2026 post (unverifiable here);
- ML-X-050: whether Kelley–Meka's arXiv v1 said 1/11 (the abstract gives no exponent).

**Source-dependent:**
- the r₁ convention (X-001);
- the "current" k = 3 exponent (X-003);
- the independence example's window (X-030);
- the attribution of the ratio remark: Er75b, Er76g (Szemerédi), Er80, then the site (X-042);
- the status of #3 (X-044);
- the prize amounts (X-047).

**Moving target:** the forum comment count, 2 in September and 1 now (X-040).

**Equivocations:**
- van der Waerden finite versus infinite (X-012);
- "much more reasonably" (X-045).

**Key resolved ones:** the 1/11 versus 1/12 versions (X-004), the 2048 versus 4096 threshold (X-005), the SP-33 framing (X-022), "three derivations = one argument" (X-023), N02 violating (P3) (X-024), the SP-34 Matuszewska misnomer (X-026) and the greedy oscillation range (X-049).

## 6. Gaps

**By class (115 rows).** 43 gap, 32 error, 15 issue, 8 problem, 5 blindspot, 5 concern, 4 hole, 2 dilemma, 1 conflict. By status: 71 open, 42 fixed (mostly errors corrected in this register), 2 accepted.

**The ten most important:**
1. ML-G-001 [problem] Regular variation of r_k is open; it is the gate between "an asymptotic exists" and "it does not" (SP-48).
2. ML-G-002 [problem] Whether θ_k exists is open, and independent of regular variation (SP-52).
3. ML-G-008 [hole] The formula class ("explicit") is undefined, so vacuous "solutions" cannot be excluded mechanically (SP-04, SP-56).
4. ML-G-009 [hole] The Lean headline is trivially closable, and an AI PR already exploited the loophole pattern (T-01).
5. ML-G-011 [conflict] FC is internally inconsistent: `erdos_3` is solved, `variants.lower` is open (SP-01, SP-02).
6. ML-G-010 [gap] No non-vacuous formal variants exist: "θ_k exists", regular variation, a negated #142, the precision ladder (SP-04).
7. ML-G-003 [problem] No AP-specific near-lossless gluing inequality is known; soft properties provably cannot settle the question (DE-08).
8. ML-G-052 [hole] D1–D7 and P1–P5 are unrefereed and unformalized; D3, D4, the Matuszewska indices and P1 were never re-checked.
9. ML-G-056 [concern] Correlated derivations: the log-density result and the weak ratio theorem were each "derived" several times by related models.
10. ML-G-028 and ML-G-034 [problem, blindspot] erdosproblems.com is closed to AI fetchers, and there is no MathSciNet or zbMATH access, so every absence claim is weak.

## 7. Cross-links to other clusters

- **k = 3 upper bounds and the frontier:** the C1–C4 versions, Raghavan's Theorem 1.4 domain, Kıral's claim, explicit constants (ML-G-020), and Kelley–Meka v1 (ML-X-050).
- **k = 3 lower bounds and constructions:** EHPS and 555tery constants, the window's upper end; note 24's walls; C19.
- **k ≥ 4, the ratio question and sources:** the weak ratio theorem (ML-C-053, threshold 4096), Er75b/Er76g attribution (ML-X-042), prizes (C10), the Erdős wording gap (ML-G-040).
- **Formal and AI:** SP-01 to SP-04, the OpenAI layers L1–L3 (C13), the strict replay (ML-G-013), GLM register rows S02, S05, S14, S16, S21, S22, GR24, GR30, GR32, GR47, GR48, GR51, GR52, GR58 and GR60 (ML-G-063).
- **Exact values and computation:** b-file N ≤ 211 (C14), the pre-asymptotic data, Ergezer (C15).
- **Analogues and connections:** cap-set constants (C21), sister Turán problems, Pólya peaks, the Nevanlinna portal.
- **Counting:** MOR (C20) and Pollard–Codex, tied to SP-43.

## 8. What nobody checked

- D3 (the log-density rate), D4 (upper natural density < 1), D7, the Matuszewska indices, and one-sided irregularity. Only D1, D2 and D5, doubling ⇔ regular variation, and Hardy ⇒ regular variation were spot-checked, by V_extra.
- The verifier derivations P1, P4 and P5 (P2 was derived twice by correlated models). No Lean proof exists for any derived result.
- The asymptotic validity of the cliff model for all n; any version for k ≥ 4; whether the Codex Φ/U model satisfies the exact digit product.
- The text of Raghavan's Theorem 1.4 in v1–v3 (taken from C3); the body of Kelley–Meka's v1; OpenAI's §§3–10 and ε_k.
- The erdosproblems forum and Bloom's posts, read by a human; the site's Definitions page; /139 and /140.
- BGT §1.9–1.10 and Galambos–Seneta (403); Drasin–Shea; Book 1974 and Berman 1978 in full; Avigad–Towsner's ID₁ claim; PA-provability of finite Szemerédi.
- Novelty of the weak ratio theorem, of D4 and D5, and of the tally corollaries, in zbMATH or MathSciNet.
- The GLM rows GR30 (IsEquivalent already forces eventual nonvanishing) and GR58; X_other's N02 code itself.
- No human specialist, and no non-Claude model, has reviewed any item in this cluster.
