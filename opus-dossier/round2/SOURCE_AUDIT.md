# SOURCE_AUDIT — Round 2 (2026 preprints relevant to Erdős #142)

- **Auditor:** Opus-dossier round-2 subagent (AI). This is an AI single-reader audit, **not** peer review.
- **Access date:** 2026-11-30 (UTC; local 2026-11-29 PST). All files were downloaded on that date into `opus-dossier/round2/sources/`.
- **Evidence tags:** **[L]** verified from the primary source (quoted text or a file I downloaded). **[C]** claim made by a source and not independently checked. **[R]** recalled from memory, not re-fetched. **[D]** derived: my own line-by-line check or computation, which is reproducible from the quoted text.
- **Repo claim labels** (AGENTS.md) are used in the findings tables: verified, proof-checked, paper-only, computer-assisted, conjecture, speculation, reported, derived, unverified.
- PDF→text extraction used `pypdf`. The extracted text sits next to each PDF as `*.txt`. Math glyphs in quotes below were re-typeset from the PDF text, with **no change of content**. Exponents lost in extraction were restored by checking the arXiv HTML where one exists.

## 0. Saved sources and SHA-256

| file (in `round2/sources/`) | URL | bytes | SHA-256 |
|---|---|---:|---|
| kiral_zenodo_24643030.pdf | https://zenodo.org/api/records/24643030/files/Removing_a_Logarithmic_Loss_in_Roths_Theorem_Review_Draft.pdf/content | 464255 | 79ff82a899e22253415159978d0403b7bc501bf7935f60975ebe7fdc7a7b972a |
| kiral_zenodo_24643030_record.json | https://zenodo.org/api/records/24643030 | 4956 | 9bfc062b5ce312b5dbb6b39b9db1ec8f2b105d036609f751f87b6f5d8fd3c3e8 |
| raghavan_2603.27045v3.pdf | https://arxiv.org/pdf/2603.27045v3 | 433044 | 16831d9941682ed10e2f01ecb3b7448d213a32640e9a12fc2508ba6698337edc |
| raghavan_2603.27045v3.html | https://arxiv.org/html/2603.27045v3 | 725232 | 1ffc1cc5028d64fe2f87b8f8cf03203254185dd34d56325d73aa3fc97237c5b5 |
| raghavan_2603.27045v3_abs.html | https://arxiv.org/abs/2603.27045v3 | 37652 | e96be325ff5f399704d5d33e5d3771860917d1e6a5b4b34a8e59af1834b9282c |
| pollard_codex_diderot.html | https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d | 35696 | 361586df8eabe1831dbf44e962d0aeb52c2c04a63c7c4c9138c32c37e365e943 |
| pollard_codex_manuscript.pdf | https://open-author-production.up.railway.app/files/a4fba6ae-5124-488d-923f-8a196f86215b.pdf (linked from the Diderot page) | 208816 | c456b1affff8b8b682e03998a18ea4f0e33c5d7b1d8738c9badb219ff4051de0 |
| pollard_codex_progression-free-counting.tex | https://raw.githubusercontent.com/jpollard-cs/open-math-agents/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex (linked "Supplementary files") | 17879 | f93ae5c49575c373d90edcf50297627b52f51dfa6363dbbd9e5d67e81eb1618b |
| mor_2607.17746_abs.html | https://arxiv.org/abs/2607.17746 | 40365 | ec0ec5d5c19754f91f4cd10925bbea89df8542f461a650ac63b37066a832e0bf |
| mor_2607.17746v1.pdf | https://arxiv.org/pdf/2607.17746v1 | 485179 | 7f4f83283886b8bbf8863922499a02b3c8ff8f4a85881c43e6466301fb121411 |
| bls_1605.03172_abs.html | https://arxiv.org/abs/1605.03172 | 42241 | 1c1211c020bea14d71a662cc8cfa9208f166a3b3aed525ff898f62206f55d184 |
| bls_1605.03172.pdf | https://arxiv.org/pdf/1605.03172 | 310235 | dc7a8c002ca3dbfde1b8af22616f2e4339aad90485cfdf9f2c2bd311c0f46310 |
| apap_README.md | https://raw.githubusercontent.com/YaelDillies/apap/b401f6e22417e6dbe6f87d6620571ea6c513aed3/README.md | 5107 | 7db39afabee47ef0255003c29cdaec242f370a1fc40bb4e23d57e40fc7260be1 |
| apap_HEAD.tar.gz | https://codeload.github.com/YaelDillies/apap/tar.gz/b401f6e22417e6dbe6f87d6620571ea6c513aed3 | 107069 | e21ccb3a13d2b962db952c53b30699c4b4ef8d6d0f3699820d3f657aaf7709b5 |
| apap_blueprint_home.html | https://yaeldillies.github.io/apap/ | 10341 | e982ba0c9d391c66e442ddba86b3e258b04a661339defe3de22a02367959ecce |

The Kıral PDF's MD5 is `e5b77ae3acd2dee70b9712ed875c1517`. It **matches** the Zenodo API checksum `md5:e5b77ae3acd2dee70b9712ed875c1517` [L].

---

## 1. Kıral audit — Zenodo 10.5281/zenodo.24643030

### 1.1 Metadata [L] (Zenodo API JSON)
- Title: "Removing a Logarithmic Loss in a Bound for Roth's Theorem". Creator: "KIRAL, BERKE CAN", United Arab Emirates University, ORCID 0000-0002-9878-7520.
- Publication date: 2026-11-29. Record created 2026-11-29T05:31:25Z. Licence CC-BY-4.0. Resource type: Preprint.
- Version DOI 10.5281/zenodo.24643030, concept DOI 10.5281/zenodo.24643029. Both DOIs resolve via the doi.org handle API [L].
- One file: `Removing_a_Logarithmic_Loss_in_Roths_Theorem_Review_Draft.pdf` (464255 bytes, 16 pages).
- Front matter, verbatim [L]: "AI-generated and AI-reviewed mathematical manuscript / Compiled by Berke Can Kıral / MSc student in Mathematics, United Arab Emirates University / Preprint. This manuscript has not been peer reviewed."
- AI note, verbatim [L]: "Claude Code (Anthropic) developed the two-case argument, proved the local Chang lemma, and drafted the manuscript. ChatGPT (OpenAI) assisted with exploration, literature searches, and proof review. Codex (OpenAI) added the repaired Hölder lifting proof, checked the Schoen–Sisask application against the source, and edited and compiled the final files. Berke Can Kıral transferred outputs between the tools, requested checks, and assembled the files. He did not contribute to the mathematical argument, write the manuscript, or independently verify the proof. The AI checks are not independent human verification or peer review."

### 1.2 Exact claimed theorem [L] (p. 1, verbatim)
> **Theorem 1.2.** There are absolute constants C, c > 0 such that, for every N ≥ 1 and every A ⊆ {1,...,N} with no nontrivial three-term arithmetic progression,
> |A| ≤ C N exp(−c (log N)^{1/6}).

The paper also says: "Results explicitly taken as black boxes are not claimed to have had their internal proofs independently verified." It disclaims anything further: "We make no claim beyond Theorem 1.2. In particular the gap between upper bounds of the form exp(−c(log N)^{1/6})N and Behrend-type lower bounds exp(−C(log N)^{1/2})N remains." [L]

### 1.3 What it claims to improve [L]
It restates Raghavan as "Theorem 1.1 ([4, Theorem 1.4]) … |A| ≤ exp(−Ω((log N)^{1/6}(log log N)^{−1/6})) N". It then notes: "The abstract of [4] (version 3) states the weaker form with (log log N)^{−1}. Theorem 1.4 of [4] and its proof give (log log N)^{−1/6}, and we compare with the latter." The improvement claimed is to remove the factor (log log N)^{−1/6} from the exponent. The comparison table in §7 reads [L]:

| | [4, Thm 1.4] | Kıral |
|---|---|---|
| rank increment per step | O(L⁴) | O(L⁴/log L); O(L⁴) at a large step |
| number of steps | O(L) | O(L), of which O(L/log L) large |
| final rank | O(L⁵) | O(L⁵/log L) |
| log(1/radius) | O(L log L) | O(L log L) |
| log(1/density) of final Bohr sets | O(L⁶ log L) | O(L⁶) |

Here L = log(2/α).

### 1.4 The key new step (Prop. 5.1, Step 4) — what it is
Raghavan's last step in each round applies Chang's lemma to the almost-period set X. X has density ξ ≥ exp(−O(L⁴)), so each round costs rank O(L⁴), and there are O(L) rounds. Kıral defines Δ = Δ_{1/2}(X) and Q = Σ_{γ∈Δ} |µ̂_{A′}(γ)|², with K ≍ L²/log L. The step then splits in two:
- **Case (a), Q ≤ Kσ′/β₁.** Apply a *local Chang lemma at threshold η₀ = 2⁻¹⁷K^{−1/2}* to the **sifted set A₁**, which has density ζ with L(ζ) = O(L²), not to X. The rank cost is 8η₀⁻²L(ζ) = O(K L²) = O(L⁴/log L). The phase error on γ ∈ Δ with |µ̂_{A₁}(γ)| < η₀ is absorbed by Cauchy–Schwarz using Q ≤ Kσ′/β₁. The density gain is only σ ≥ 1 + 2⁻¹⁰.
- **Case (b), Q > Kσ′/β₁.** Apply Chang to T ⊆ B₇ at threshold 1/2 (rank O(L⁴)). An L²/Parseval increment then gives density gain σ ≥ K/8. Such steps can happen at most L/log(K/8) = O(L/log L) times.

The total rank becomes O(L·KL² + (L/log L)·L⁴) = O(L⁵/log L). The radius bookkeeping is unchanged at O(L log L). The final Bohr density is therefore exp(−O(L⁶)), which gives log N ≤ C L⁶.

### 1.5 Line-by-line checks I performed [D]
1. **Case (a) phase-error arithmetic (p. 12–13): correct as written.**
   - γ ∉ Δ: 2·2⁻²⁰·2⁸ = 2⁻¹¹.
   - γ ∈ Δ ∩ Δ_{η₀}(A₁): 2⁻¹⁹·2⁸ = 2⁻¹¹.
   - γ ∈ Δ \ Δ_{η₀}(A₁): 2(η₀²Q)^{1/2}T₂^{1/2} ≤ 2η₀(K·2⁸)^{1/2}σ′/β₁ = 2⁵η₀K^{1/2}σ′/β₁ = 2⁻¹²σ′/β₁.
   - Total: 5·2⁻¹² < 2⁻⁹.
2. **Case (b) increment: correct.** For symmetric B₈ with Re γ ≥ 1/2 on B₈ for γ ∈ Δ, we have µ̂_{B₈}(γ) ≥ 1/2. Since E(µ_{A′}∗µ_{B₈}) = 1, ‖·‖_∞ ≥ E(·)² = Σ|µ̂_{A′}|²|µ̂_{B₈}|² ≥ Q/4 > Kσ′/(4β₁). This is the standard L²-mass density increment.
3. **Lemma 3.2 (self-contained local Chang lemma): checked, no error found.** The proof is a measure M = µ_{B_{1+κ}} ∗ µ_D^{(k)} with D = B_{κ/k}, dissociativity relative to S = {|µ̂_D| ≥ 1/3}, and a Riesz-product bound.
   - E_Y P ≥ exp(ma²/4) and E M P ≤ 1 + 2⁻ᵏ ≤ 3/2 give m < 4a⁻² log(3/ζ) < k.
   - Phase control: |1−s(x)| ≤ 3‖τ_xµ_D − µ_D‖₁ ≤ 600dη, with η = c₁v/(d²κ) ≤ 800c₁v/d.
   - The constants close: (2 + 480000)·2⁻¹⁹ < 1.
   - Rank < 8a⁻²L(ζ) and radius ≥ 2⁻²³vra²/(d²L(ζ)) match the standard local Chang shape (Sanders/Bloom form [R]).
4. **Constants in Prop. 5.1: checked.**
   - (2a): Cₐ = 2³⁷C₂ and cₐ = 2⁻⁷⁶/C₂ follow from (C1)–(C2) with a = η₀ and v = 2⁻¹⁹.
   - (2b): C_b = 32C₃ and c_b = 2⁻²⁶/C₃ follow with a = v = 1/2.
5. **Iteration (§6): checked.**
   - (Y2): log(K/8) ≥ (1/6)log(2+L₀).
   - (Y3): KL₀³ ≤ 48L₀⁵/log(2+L₀). The K = 16 branch was checked at L₀ = log 2: 16·log(2.693) ≈ 15.85 < 48·0.480.
   - (Y4): log(1/ρ_J) = O(L₀ log L₀).
   - Volume: log 1/(µ(H₁)µ(H₂)) ≤ 2D·O(L₀ log L₀) = O(L₀⁶), using Lemma 2.3 with Bohr(Λ,2) = G.
   - The arithmetic is consistent.
6. **Remark 4.6, the counterexample to Raghavan Thm 4.9 as printed: correct.**
   - Take A = M = L = {0}, S = {s}, s ≠ 0, k = 1. Then g = µ_{0}∗µ_{0}∗1_{0} = 1_{0}. The only X ⊆ S is {s}, so ‖µ_X∗g − g‖_∞ = ‖τ_s g − g‖_∞ = 1.
   - Raghavan's printed statement ("X ⊆ S … ‖µ_X^{(k)}∗µ_A∗µ_M∗1_L − µ_A∗µ_M∗1_L‖_∞ ≤ ϵ") is literally false. Schoen–Sisask's form (T ⊆ S, almost periods in kT−kT) is the right one.
   - The fix (X := T − t₀) is harmless for Raghavan's argument: |µ̂_X| = |µ̂_T|, and Chang can be applied to T ⊆ B₇.
7. **Lemma 4.2 "repair": the diagnosis is correct.** Raghavan p. 12, verbatim [L]: "we apply Lemma 4.3 to f = µ(B)(µA − µB0 ∗ µB′) ∗ (µA − µB0 ∗ µB′)". Lemma 4.3 requires f̂ ≥ 0, and the Fourier transform of u∗u is û², which need not be ≥ 0. The correct function is u◦u, with transform |û|² ≥ 0, and Raghavan's next display already uses ◦. So this is a typo-level error in Raghavan v3. The repaired error budget (5500c < 1/32 with c = 1/(2¹³·100)) checks out: 5500/819200 = 0.00671 < 0.03125.
8. **References: all five exist and match.**
   - [2] Croot–Sisask, GAFA 20 (2010) 1367–1396, doi:10.1007/s00039-010-0101-8 [L, Crossref].
   - [3] Kelley–Meka, FOCS 2023, 933–973, doi:10.1109/FOCS57990.2023.00059 [L, Crossref].
   - [5] Schoen–Sisask, Forum Math. Sigma 4 (2016) e5, doi:10.1017/fms.2016.2 [L, Crossref].
   - [1] Bloom–Sisask arXiv:2309.02353: title and abstract confirmed [L, arXiv API]; the "v1 (5 September 2023)" date was not checked.
   - [4] Raghavan arXiv:2603.27045v3, 15 May 2026 [L].

### 1.6 Unproved / black-box / hand-waved steps
| # | step | status |
|---|---|---|
| K-u1 | Raghavan Lemma 4.5 (iterated weighted sifting, the heart of the 1/6 exponent) is used as a black box, including conclusion (2) density ≥ α^{p+O(L(α))} and (4) T_i ≤ 2⁸σ′/β₁ | not audited [C] |
| K-u2 | Raghavan Lemma 4.3 ← Bloom–Sisask Lemma 7 (unbalancing), Lemma A.7 (lifting, "exact loss 1/2"), Lemma A.8, Lemma A.3 (regularity), Prop. A.4 (volume) | black boxes [C] |
| K-u3 | Theorem 4.5 = Schoen–Sisask Thm 5.1. The normalisation check (Remark 4.7) says it was "checked against the published PDF supplied with this repository", but **no repository or source files accompany the Zenodo record** (single PDF only) | normalisation plausible [D]; source not in the record |
| K-u4 | Remark 4.4 reinterprets Raghavan's O(L(σ)) (L(x)=log(2/x) is defined only for x∈(0,1], so L(σ) for σ>1 is ill-typed) as O(1+log σ) = O(log σ) | reasonable reading [D]; relies on the internal proof of Raghavan Lemma 4.5 |
| K-u5 | Step 2 (ii) L(ζ) ≤ C₂L(α)² uses p = O(L(γ)) with γ ≥ (1−2⁻¹¹)α from Lemma 4.2 | follows if K-u1 holds [D] |
| K-u6 | Independent human check: none. The author states he did not verify the proof | — |

### 1.7 Plausibility / where it could fail
- The new idea is a standard-looking **spectral split**: either the L²-mass of µ̂_{A′} on Spec_{1/2}(X) is small, so a cheap Chang on the denser sifted set suffices, or it is large, which gives a big L² increment that can happen only rarely. It is the same accounting device as "large increments are rare". I found **no arithmetic or logical error** in Lemma 3.2, Prop. 5.1 Step 4 or §6 [D].
- If it fails, the most likely place is the interface with Raghavan's black boxes. In particular:
  - (i) whether Lemma 4.5's sets A₁, A₂ and the bound T_i ≤ 2⁸σ′/β₁ hold with the stated localisation (A₁ ⊆ B₅, A₂ ⊆ B₆+t);
  - (ii) whether the radius loss (c/2d)^{O(log σ′)} at B₅ is genuinely O(log σ′), not O(1+log σ′) with a large additive constant per round. For small σ′ this is absorbed because log σ′ ≥ 2⁻⁸, but only by inflating C₁ by about 2⁸ [D].
- Neither of these affects the *new* step, which reuses exactly Raghavan's inputs.
- The improvement is modest and structurally believable. It does **not** touch the 1/6 exponent.

### 1.8 Verdict
**`unverified`.** The theorem statement is quoted exactly. The new step (local Chang at threshold K^{−1/2} on the sifted set, plus the L²-mass split) and the iteration bookkeeping passed my single-reader line-by-line check with **no error found** [D]. However:
- (a) the manuscript is AI-generated, and the compiler disclaims any verification;
- (b) the argument relies on unaudited black boxes from Raghavan v3, which itself contains at least two printed errors (§2.4);
- (c) there is no expert or peer review and no formalisation.

It is **not** `likely-flawed` and **not** `refuted-in-part`. It must not be cited as an established bound. In repo terms it is `unverified` (stronger than `speculation`; it is a complete paper proof awaiting expert review).

### 1.9 Findings — Kıral
| id | class | finding | evidence | label | status |
|---|---|---|---|---|---|
| R2-K01 | concern | Kıral Theorem 1.2 claims r₃(N) ≤ CN exp(−c(log N)^{1/6}) via an AI-generated proof that no human has verified | Zenodo PDF p.1, p.16 [L] | unverified | open |
| R2-K02 | gap | New-step audit (Lemma 3.2, Prop 5.1 Step 4, §6) found no error; black-box inputs from Raghavan v3 (Lemma 4.5, A.7, A.8, BS Lemma 7) not audited | §1.5–1.6 [D] | derived | open |
| R2-K03 | issue | Remark 4.7 cites "the published PDF supplied with this repository", but no repository is attached to the Zenodo record | Zenodo JSON: single file [L] | verified | open |
| R2-K04 | blindspot | If correct, the k=3 window's lower end is unchanged (still 1/6 for log G₃/loglog N); only the loglog factor goes, so FRONTIER statements about exponents need no change, only the "up to loglog" wording | §1.3 [D] | derived | accepted |

---

## 2. Raghavan arXiv:2603.27045v3 — statement fidelity

### 2.1 Metadata [L] (abs page)
- "[Submitted on 27 Mar 2026 (v1), last revised 15 May 2026 (this version, v3)]".
- History: v1 Fri 27 Mar 2026 23:21:02 UTC; v2 Fri 1 May 2026 22:45:48 UTC; v3 Fri 15 May 2026 00:46:03 UTC.
- Comments: "24 pages. Comments welcome! Revised to fix a couple of typos". Author: Rushil Raghavan (UCLA). math.NT; math.CO.

### 2.2 Abstract (verbatim, abs page) [L]
> We prove that if $A\subset \{1,\dots,N\}$ has no nontrivial three-term arithmetic progressions, then $|A|\leq \exp(-c\log(N)^{1/6}\log\log(N)^{-1})N$ for some absolute constant $c>0$. To obtain this bound, we use an iterated variant of the sifting argument of Kelley and Meka, as well as an improved bootstrapping argument for Croot-Sisask almost-periodicity due to Bloom and Sisask.

### 2.3 Theorem 1.4 (verbatim; PDF p. 2, confirmed identical in arXiv HTML) [L]
> **Theorem 1.4.** Let A ⊆ {1,...,N} have no nontrivial three-term arithmetic progressions. Then |A| ≤ exp(−log(N)^{1/6−o(1)})N. More specifically, |A| ≤ exp(−Ω(log(N)^{1/6} log log(N)^{−1/6}))N.

- **Power of log log N:** the abstract has **(log log N)^{−1}**, while Theorem 1.4 and its proof have **(log log N)^{−1/6}** [L]. These are compatible: the abstract states a weaker (implied) bound. They are not contradictory.
- **Downstream propagation:** Morris–Ortega–Rué (arXiv:2607.17746v1, p. 3) cite the abstract form [L]: "r3(n) ≤ ng(n)^{−1} where g(n) := exp(c′(log n)^{1/6}(log log n)^{−1}) for some c′ > 0 [7, 15, 23]".
- **Final iteration inequality (p. 11, verbatim) [L]:** "By Lemma A.4, µ(B′)µ(B′′) = exp(−O(L(α)^6 log(L(α)))). … We thus have the inequality N ≤ 4α^{−2} exp(O(L(α)^6 log(L(α))) = exp(O(L(α)^6 log(L(α))), which rearranges to the desired upper bound on α."
  - Inverting log N ≤ C L⁶ log L gives L ≥ c(log N/log log N)^{1/6}, i.e. the (log log N)^{−1/6} form [D].
  - The chain bounds are J = O(L(α)), d_j ≤ O(L(α)⁵) and ρ_J ≥ exp(−O(L(α) log L(α))) [L, p. 10].
- **Explicit constant:** **no explicit value of the exponent constant c (or Ω-constant) is given** [L]. The only numerical constant is the Bohr-set technical constant: "c = 1/(2^13 · 100) suffices for all such assertions" (p. 10) [L]. This is distinct from the exponent constant, as Kıral also notes. The exponent constant is in principle extractable. However, it passes through several unquantified O(·) terms (Lemma 4.3 p′ = O_ϵ(p) from Bloom–Sisask; Theorem 4.9's O(k²ϵ⁻²L(η)log 2K); J = O(L(α)); Lemma 4.10's O(L(ξ))), so it is not extractable from v3 alone [D].
- **Finite-field companion:** "Theorem 1.5 … |A| ≤ exp(−Ω(log(N)^{1/5}))N" for F_q^n [L].

### 2.4 Printed errors / notational issues in Raghavan v3 [D]
- **Thm 4.9 as printed is literally false.** It requires X ⊆ S. See §1.5(6); the correct form has T ⊆ S with periods in kT−kT. Harmless to fix.
- **Lemma 4.4 applies Lemma 4.3 to f = u∗u.** The function should be u◦u, since Lemma 4.3 needs f̂ ≥ 0. Typo-level.
- **"J = O(L(σ))" and "(c/2d)^{O(L(σ′))}" use L(x) = log(2/x) at σ > 1.** There it is undefined or negative; the intended meaning is O(1+log σ).
- **Minor inconsistencies:** "ranks 0 = d0" vs "We can take d0 = 1" (p. 10). The parenthesis in the third bullet "ρj ≥ (c/2dL(α))C log(σj))ρj−1" is mismatched.

### 2.5 Findings — Raghavan
| id | class | finding | evidence | label | status |
|---|---|---|---|---|---|
| R2-R01 | issue | Abstract states (log log N)^{−1}; Thm 1.4 states (log log N)^{−1/6}. Abstract is weaker and implied; downstream (MOR 2607.17746) cites the weaker form | §2.2–2.3 [L] | verified | open |
| R2-R02 | bug | Thm 4.9 (citing Schoen–Sisask Thm 5.1) as printed ("X ⊆ S", µ_X^{(k)}) admits a trivial counterexample; correct form is T ⊆ S with almost periods kT−kT | §1.5(6) [D] | derived | open (harmless fix) |
| R2-R03 | error | Lemma 4.4 proof applies Lemma 4.3 (needs f̂ ≥ 0) to u∗u instead of u◦u | Raghavan p.12 verbatim [L]; §1.5(7) [D] | derived | open (typo-level) |
| R2-R04 | issue | Notation O(L(σ)) with σ > 1 is ill-typed under L(x)=log(2/x); intended O(1+log σ) | p.10, p.18, p.20 [L] | verified | open |
| R2-R05 | gap | No explicit exponent constant c; only the technical Bohr constant c = 1/(2¹³·100) is explicit | p.10 [L] | verified | accepted |

---

## 3. Pollard–Codex (Project Diderot, 2026-11-27) and Morris–Ortega–Rué

### 3.1 Metadata [L]
- Diderot page: "OA: 4d2b4f71 math.CO v 1 Submitted 27 November 2026 by Jordan Pollard". Title: "Counting progression-free subsets at almost every logarithmic scale". Authors: "Jordan Pollard · OpenAI Codex". Licence CC BY 4.0. "Certificates: No certificates attached to this paper."
- Disclosure (verbatim): "Jordan Pollard initiated and directed the project. OpenAI Codex and collaborating AI agents developed the proof and wrote the manuscript. The argument has received internal AI checks and awaits independent mathematical review."
- The PDF header reads "Jordan Pollard and OpenAI Codex, November 27, 2026". The linked .tex at commit 5ee1cc5 has `\author{OpenAI Codex with collaborating AI agents}` (minor metadata mismatch).

### 3.2 Abstract (verbatim, Diderot page) [L]
> Let r_k(n) be the largest size of a subset of {1, …, n} containing no nonconstant k-term arithmetic progression, and let I_k(n) count all such subsets. For every fixed k ≥ 3, we prove that log₂ I_k(n) = (1 + o(1))r_k(n) on a set of integers n of logarithmic density one. This includes k = 3 and k = 4 and addresses the infinite-subsequence part of Question 7.1 of Morris, Ortega and Rué. The proof refines hypergraph containers in two stages and controls the exceptional lengths by averaging changes in extremal density. The counting question at every length remains open.

### 3.3 Main theorem (verbatim, .tex lines 18–22; same in PDF p. 1) [L]
> **Theorem 1.** Write α = 1/⌈log₂ k⌉. As X → ∞,
> $$0\le \frac{1}{\log X}\sum_{n\le X}\frac{1}{n}\left(\frac{\log_2 I_k(n)}{r_k(n)}-1\right) \ll_k \frac{\log\log X}{(\log X)^{1-\alpha}}.$$
> For each fixed k, there is a set of integers G_k of logarithmic density one along which log₂ I_k(n)=(1+o(1))r_k(n). In particular, this holds for k=3 and k=4, in both cases with mean excess O(log log X/√log X).

The paper also says: "The all-length counting question and the extremal asymptotic in Erdős Problem #142 both remain open. … No priority or formal-verification claim is made." [L]

### 3.4 Mechanism producing the log-density-one set [L + D]
**Yes: the engine is a dyadic telescoping of the extremal defect.** Verbatim §4 [L]:
> Put f(s) = log(2^s/r_k(2^s)) for integers s ≥ 0. Splitting an interval into halves proves f is nondecreasing. Behrend–Rankin gives 0 ≤ f(s) ≪_k (1+s)^α. Let D_t = f(t+h) − f(t−h) ≥ 0. … In the sum of the D_t over T ≤ t < 2T, each nonnegative increment of f occurs at most 2h times. Therefore Σ_{T≤t<2T} D_t ≤ 2h f(2T+h) ≪_k T^α log T. … For an explicit density-one set, keep the shells in each block where D_t ≤ T^{α−1}(log T)^3. At most O_k(T/(log T)^2) shells in that block are omitted.

How it works:
- f(s) is exactly g(2^s) with g(N) = log(N/r_k(N)). Monotonicity is f(s+1)−f(s) = log(2r(2^s)/r(2^{s+1})) ≥ 0, from r(2N) ≤ 2r(N) [D: correct].
- The paper telescopes over **windows of 2h ≈ 40k·log₂T doublings**, not single doublings (h = ⌈20k log₂ T⌉, m = 2^{t−h}, K = 2^{t+h}). The total defect over a block is ≤ 2h·f(2T+h).
- That total is sublinear in T **only because of the Behrend–Rankin *lower* bound** f(s) ≪ s^α with α = 1/⌈log₂k⌉ < 1. So the ε-bad shells have relative logarithmic density O(1/(log T)²) → 0.
- This matches the parent's hypothesised engine (g(2N)−g(N) ≥ 0, defects summing to ≤ g, so bad scales have log density 0), with the h-window refinement [D].
- The counting side converts small D_t into E_k(n) ≪ D_t + T⁻¹. The tools are:
  - (i) two-stage containers (MOR Thm 5.4 proof to |V| ≤ 2Tr, then Campos–Samotij Theorem A on V with q = T⁻³);
  - (ii) a prime-step random grid J = b + p[m] showing |B| ≤ nρ(m)(1+O(1/T));
  - (iii) ρ(m) = e^{D_t}ρ(K) ≤ e^{D_t}(1+n/K)ρ(n).
- I checked (ii) and (iii) and the §4 summation [D: correct as written]:
  - Pr(x∈J) = m/(n+dm).
  - Pr(x,y∈J) ≤ u·log₂n/π(d).
  - The number of cover members is ≤ q^{1−k}|B| because Σq^{|S|} ≤ q|B| and |S| ≤ k.
- **No upper bound on r_k is used.** The set G_k is a union of whole dyadic shells, and the exceptional shells are exactly where the defect f jumps.
- Stated sufficient condition for **all** n (verbatim) [L]: "A sufficient condition for sharp counting at all lengths would be ρ(⌊n/(log n)^{20k}⌋)/ρ(n) → 1."

### 3.5 Morris–Ortega–Rué arXiv:2607.17746 [L]
- v1 "Mon, 20 Jul 2026 09:40:09 UTC (38 KB)", 30 pages. Title (abs page): "Counting subsets of integers free of arithmetic configurations". The PDF running head reads "COUNTING SETS FREE OF ADDITIVE CONFIGURATIONS". Authors: Patrick Morris, Miquel Ortega, Juanjo Rué.
- Abstract (verbatim): "Cameron and Erdős asked if the number of sets free of arithmetic progressions of length $k$ is $2^{r_k(n)(1+o(1))}$, where $r_k(n)$ is the maximum cardinality of a $k$-AP-free subset of $\{1, \dots, n\}$. Balogh, Liu and Sharifzadeh made significant progress on this question showing that it is $2^{O(r_k(n))}$ for an infinite sequence of $n$. We improve their result in two ways. On the one hand, we prove that, for $k\geq 5$, the number of $k$-AP-free sets in $[n]$ is $2^{r_k(n)(1+o(1))}$ for an infinite sequence of $n$, solving the question of Cameron and Erdős for infinitely many values. On the other hand, we also prove that for $k \geq 3$ and all $n$ the number of $k$-AP-free sets in $[n]$ is $2^{O(r_k(n))}$."
- Theorem 1.3 (verbatim): "For k ≥ 5, the number of k-AP-free subsets in [n] is 2^{r_k(n)(1+o(1))} for infinitely many values of n."
- Theorem 1.4 (verbatim): "For k ≥ 3, the number of k-AP-free subsets of [n] is at most 2^{O(r_k(n))}."
- Theorem 2.6 (verbatim): "… Suppose that r_A(n) ≥ n^d exp(−O(log(n)^α)) for some 0 < α < 1/2. Then the number of A-free sets in [n]^d is at most 2^{(1+o(1))r_A(n)} for infinite values of n."
- Question 7.1 (verbatim): "Does Theorem 2.6 hold for k = 3, 4? Does it hold for all n?"
- On the obstacle at k = 3 (verbatim, p. 21): "even if we assume the extremal threshold to have a specific form such as r3(n) = n exp(−√log n), the random sampling argument in the proof of supersaturation hits a natural obstacle, which is reflected in the fact that one cannot guarantee hypothesis (9) in Proposition 4.1 for such a growth rate of r3(n)."

### 3.6 Pollard–Codex verdict
**`unverified`**: an AI-generated proof under review, posted on Diderot (not arXiv), with no certificates. The engine (§4) and the grid estimate (§2) are correct on my reading [D]. Unchecked:
- (a) the exact form of Campos–Samotij Theorem A (fingerprint ≤ 8k²q|V|; cover weight Σ_{S∈D}q^{|S|} ≤ q|B|). The arXiv:2408.06617 title, authors and abstract are confirmed [L], but the theorem text was not checked;
- (b) the uniform-in-scale first stage taken from the MOR proof of Theorem 5.4 / eq. (22) [C], and the appendix's alternative.

### 3.7 Findings — Pollard–Codex / MOR
| id | class | finding | evidence | label | status |
|---|---|---|---|---|---|
| R2-P01 | concern | Pollard–Codex claims log₂I_k(n) = (1+o(1))r_k(n) on a log-density-one set for every k ≥ 3, via AI-generated proof without independent review | Diderot page; PDF p.1 [L] | unverified | open |
| R2-P02 | gap | Container input (Campos–Samotij Thm A "cheap cover" form) and the uniform first stage from MOR Thm 5.4 proof not checked against sources | §3.6 [C] | unverified | open |
| R2-P03 | concern | MOR §7 report a natural obstacle for k=3 at r₃ = n exp(−√log n) (α = 1/2). Pollard's route avoids MOR's supersaturation hypothesis (9) by needing only α < 1 (polylog n/m ratio + two-stage containers). Not a contradiction, but the precise point where Pollard escapes the obstacle needs expert confirmation | §3.4–3.5 [L,D] | derived | open |
| R2-P04 | gap | **Bridge to #142** [D]: if r_k(N) = N exp(−(c+o(1))(log N)^β) with β<1 (any #142-type asymptotic with regularly varying defect), then log ρ(n/(log n)^{20k}) − log ρ(n) → 0, so Pollard's stated sufficient condition holds and Cameron–Erdős would follow at **all** n. Conversely, the exceptional shells are exactly sparse jumps of the dyadic defect f(s) = G_k(2^s) | §3.4 sufficient condition [L] + derivation [D] | derived | open |
| R2-P05 | blindspot | The density-one result uses only the Behrend–Rankin lower bound and subadditivity r(2N) ≤ 2r(N). It carries no information on the size of r_k, so it is not evidence for or against any #142 formula | §3.4 [D] | derived | accepted |
| R2-P06 | issue | Author metadata mismatch: Diderot/PDF "Jordan Pollard and OpenAI Codex" vs linked .tex `\author{OpenAI Codex with collaborating AI agents}` | .tex line 11; PDF p.1 [L] | verified | open |
| R2-P07 | issue | MOR (July 2026) cite Raghavan's bound in the weaker abstract form (log log n)^{−1} | MOR p.3 [L] | verified | open |

---

## 4. Balogh–Liu–Sharifzadeh arXiv:1605.03172 — why "infinitely many n"

### 4.1 Metadata [L]
- Submitted 10 May 2016 (v1 only). Comments: "To appear in International Mathematics Research Notices. This is a longer version than the journal version …"
- Abstract (verbatim, first sentence): "Addressing a question of Cameron and Erdős, we show that, for infinitely many values of $n$, the number of subsets of $\{1,2,\ldots, n\}$ that do not contain a $k$-term arithmetic progression is at most $2^{O(r_k(n))}$ … For all values of $n$, we prove a weaker bound …"

### 4.2 Source of the restriction (verbatim, PDF pp. 11–13) [L]
The restriction comes from the **smoothness lemma** needed to feed supersaturation:
> For the proof of Theorem 1.6, we will apply Lemma 2.4 with M defined as in (12). To do so, it requires that the function r(n) is "smooth". This is proved in the following lemma.
> **Lemma 3.2.** Given k ≥ 3, there exists C := C(k) > 4 and an infinite sequence {n_i}, such that C r(n_i)/n_i ≥ r(M(n_i))/M(n_i) for all i ≥ 1, where M(n) is defined as in (12).

Here (12) is M(n) = n log^{3k} n (r(n)/n)^{k+2}. The proof is by contradiction: assume f(n) ≤ C⁻¹ f(M(n)) for all large n, iterate, and contradict Behrend's f(n) > 2^{−5√log n}.
- Theorem 1.6 (supersaturation) is stated only "for any n ∈ {n_i}".
- Theorem 1.2 (verbatim): "The number of k-AP-free subsets of [n] is 2^{O(r_k(n))} for infinitely many values of n."
- For all n they only get Theorem 1.4 (verbatim): "If r_k(n) ≤ n/h(n), where h(n) ≤ (log n)^c for some c > 0, then the number of k-AP-free subsets of [n] is at most 2^{O(n/h(n))}."
- Corollary 1.3 adds an upper-density statement: "lim sup_{n→∞} |A(b) ∩ [n]|/n ≥ 1 − ε".

This is the same structural phenomenon as #142's scale comparison: a dyadic or iterated defect argument yields good scales only along a sequence [D].

### 4.3 Did MOR remove it? [L, claim level C]
- **For the 2^{O(r_k(n))} bound: yes.** MOR Theorem 1.4 states it for all n and all k ≥ 3. MOR p. 3: "our bound gives a 2^{O(r_k(n))} upper bound no matter what the form of r_k(n)". Their proof follows Ferber–McKinley–Samotij-style iterated containers rather than the BLS supersaturation [L].
- **For the sharp 2^{(1+o(1))r_k(n)}: no.** It is still only an infinite sequence and only k ≥ 5 (α < 1/2 Rankin-type). The smoothness Lemma 4.2 again holds "for an infinite sequence (n_i)". Verbatim: "Crucially, the proof depends on a certain smoothness condition on r_A(n) … which we will only be able to guarantee for an infinite sequence of values of n."
- Pollard–Codex claims to upgrade the sharp count to a log-density-one set and to k = 3, 4 [C].
- MOR is arXiv v1 (2026-07-20). Refereeing status unknown [L: no journal ref on the abs page].

### 4.4 Findings — BLS
| id | class | finding | evidence | label | status |
|---|---|---|---|---|---|
| R2-B01 | hole | BLS's restriction to infinitely many n is caused by Lemma 3.2 (smoothness C·r(n)/n ≥ r(M(n))/M(n) along a sequence), proven by contradiction with Behrend | BLS pp.11–13 [L] | verified | accepted |
| R2-B02 | gap | MOR Thm 1.4 removes the restriction for 2^{O(r_k)} (all n, k ≥ 3); sharp exponent still sequence-only (k ≥ 5), and Pollard–Codex's density-one extension is unreviewed | MOR pp.2–3, p.20 [L]; §3 | paper-only | open |

---

## 5. LeanAPAP / Mathlib status

### 5.1 LeanAPAP repository [L] (GitHub API and repo snapshot at HEAD)
- `YaelDillies/LeanAPAP` redirects to **`YaelDillies/apap`**. Description: "Formalisation of the Kelley-Meka bound on Roth numbers". Created 2023-03-15. Last push 2026-11-23. Not archived. 32 stars. Homepage https://yaeldillies.github.io/apap/.
- HEAD audited: `b401f6e22417e6dbe6f87d6620571ea6c513aed3` (2026-11-23, "chore: bump mathlib to c47f9ad, fix breaking changes (#30)", toolchain v4.37.0-rc1 per the commit message).
- README (verbatim): "The definitions, theorems and proofs in this repository are taken from the exposition of Bloom and Sisask on the Kelley-Meka bound on Roth numbers 2302.07211." Also: "Once finished, this project will contain two main results … The **integer case**: A proof that `R(n) ≤ N/exp(c * (log n)^(1/9)))` …"
- **Integer theorem is `sorry`** (file `APAP/Integer.lean`, verbatim):
  ```lean
  theorem int :
      ∃ c > 0, ∃ C > 0, ∀ ⦃A : Finset ℕ⦄ ⦃N : ℕ⦄, A ⊆ range N → ThreeAPFree (α := ℕ) A →
        #A ≤ N / exp (c * log N ^ (12⁻¹ : ℝ)) := sorry
  ```
  The Lean target uses exponent **1/12** (Kelley–Meka), while the README's integer target says **1/9** (Bloom–Sisask). This is an internal inconsistency. The `∃ C > 0` is unused.
- **Finite-field theorem `ff`** (file `APAP/FiniteField.lean`, verbatim statement):
  ```lean
  public theorem ff (hq₃ : 3 ≤ q) (hq : q.Prime) (hA₀ : A.Nonempty) (hA : ThreeAPFree (α := G) A) :
      finrank (ZMod q) G ≤ 2 ^ 148 * 𝓛 A.dens ^ 9 := by
  ```
  The file contains no `sorry`. However, its transitive local imports include `APAP/Prereqs/DummyPositivity.lean`, which contains **14 `sorry`** "dummy" lemmas (e.g. `lemma dummy_pos : 0 < a := sorry`). Whether `ff` actually depends on `sorryAx` can only be settled by `#print axioms ff` after a build, which I did **not** run. Status: **unknown**.
- Repo-wide `sorry` count (comment-stripped regex) = 16: DummyPositivity 14, `Prereqs/Bohr/Regular.lean` 1 (`lemma regularity … := sorry`, Bohr-set regularity), `Integer.lean` 1 [D].

### 5.2 Mathlib [L] (master `8808f888cc3d9877214d47ddc9311e972e138a07`, 2026-11-30)
- `Mathlib/Combinatorics/Additive/AP/Three/` contains only `Behrend.lean` and `Defs.lean`. `Mathlib/Combinatorics/Additive/Corner/` contains `Defs.lean` and `Roth.lean` (authors Yaël Dillies, Bhavik Mehta).
- Qualitative Roth exists: `theorem roth_3ap_theorem_nat (ε : ℝ) (hε : 0 < ε) (hG : cornersTheoremBound (ε / 3) ≤ n) (A : Finset ℕ) (hAn : A ⊆ range n) (hAε : ε * n ≤ #A) : ¬ ThreeAPFree (A : Set ℕ)`. It goes via the corners theorem and triangle removal, so its bound is tower-type.
- Behrend lower bound: `theorem roth_lower_bound : (N : ℝ) * exp (-4 * √(log N)) ≤ rothNumberNat N`.
- **No Kelley–Meka, Bloom–Sisask or Raghavan quantitative upper bound was found in these Mathlib directories.** A full repository-wide search was not performed.
- The web search summary (no primary source) [C] says LeanAPAP infrastructure was partly upstreamed. I did not verify which pieces.

### 5.3 Findings — formalisation
| id | class | finding | evidence | label | status |
|---|---|---|---|---|---|
| R2-L01 | gap | No kernel-checked quasipolynomial upper bound on r₃(N) exists in LeanAPAP (integer `int` is `sorry`) or in the Mathlib dirs checked; Mathlib has only qualitative Roth and Behrend's N·exp(−4√log N) | §5.1–5.2 [L] | verified | open |
| R2-L02 | issue | LeanAPAP README promises exponent 1/9 for the integer case; the Lean statement targets 1/12 | README vs Integer.lean [L] | verified | open |
| R2-L03 | blindspot | `ff` (finrank ≤ 2¹⁴⁸·𝓛(dens A)⁹) has no local `sorry`, but imports a file with 14 `sorry` dummy positivity lemmas; axiom status unknown without `#print axioms ff` | §5.1 [L,D] | unverified | open |

---

## 6. Things I could not fetch or verify
- I did not check the theorem text of Campos–Samotij arXiv:2408.06617 Theorem A (abstract only), nor MOR's eq. (22) / Theorem 5.4 proof in detail. Both are inputs to Pollard–Codex.
- I did not check the internal proofs of Raghavan Lemma 4.5, A.7 or A.8, of Bloom–Sisask Lemma 7, or of Schoen–Sisask Thm 5.1 (black boxes for both Raghavan and Kıral).
- I did not build LeanAPAP, so there is no `#print axioms` output.
- I did not search the LeanAPAP blueprint PDF or the "Paper" link on the homepage.
- I did not check the arXiv date of Bloom–Sisask 2309.02353v1.
