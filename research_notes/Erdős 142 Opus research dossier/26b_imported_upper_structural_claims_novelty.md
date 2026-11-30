AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-opus-5-5 (workflow 2, IU: checker of imported upper-bound and structural claims and of the novelty of the dossier's derived results), 2026-11-30 PT.

# 26b · Imported upper-bound and structural claims (Kıral, Pollard–Codex, Dahia), the ratio threshold (C17), and the novelty of the dossier's derived results

**What this note does.** It checks three imported claims from outside the refereed literature (Kıral's Zenodo manuscript, the Pollard–Codex Diderot manuscript, Dahia's arXiv preprint), settles the ratio-threshold conflict C17, and runs logged novelty searches on six results that this dossier derived. It is also the digest for the four CSV files `research_notes/Erdős 142 Opus research dossier/reconciled/IU_claims.csv`, `IU_gaps.csv`, `IU_conflicts.csv` and `IU_nulls.csv`. The banner and author line above apply to those CSV files.

**Headline.**
- **Kıral (Zenodo 24643030): Partly verified; main claim plausible but unverified.**
  - All three of Kıral's Raghavan errata hold on today's reading of Raghavan v3.
    - E1: the printed Theorem 4.9 is literally false.
    - E2: Raghavan's regularity (constant 100, range 1/(100d)) is not the regularity of the cited source (Schoen–Sisask, constant 12, range 1/(12d)), and Kıral's Example 3.1 is a correct separating example.
    - E3: Raghavan's proof of Lemma 4.4 does not support its own error claims. Its B₀ = B_{1+1/(200d)} makes Lemma A.5 give 1 + 200c instead of O(c), and the unbalancing Lemma 4.3 (which needs a nonnegative Fourier transform) is applied to u∗u instead of u∘u.
  - I add a fourth, minor slip (E4): the radius exponent is written O(L(σ′)) with σ′ > 1.
  - Kıral's repaired Lemma 4.2, his self-contained local Chang lemma, his two-case final step and his rank and radius bookkeeping all check out on one reading by this lane. That reading is by a Claude-family model, and the manuscript's argument was written by Claude Code.
  - The result still rests on Raghavan's Lemmas 4.5–4.8, A.3, A.4, A.6–A.8, the Bloom–Sisask unbalancing lemma and Schoen–Sisask Theorem 5.1, all taken as black boxes. The manuscript is unrefereed and AI-generated.
- **Pollard–Codex (Diderot, v1 27 Nov 2026): Partly verified.**
  - It claims log₂ I_k(n) = (1+o(1))·r_k(n) on a set of logarithmic density one, for every k ≥ 3 (k = 3, 4 included).
  - Its sufficient condition for every length is polylog slow variation of the density, ρ(⌊n/(log n)^{20k}⌋)/ρ(n) → 1. That condition is strictly stronger than regular variation, and the manuscript does not prove it.
  - Against BLS Lemma 3.2 and MOR Lemma 4.2, the new ingredient is the window, which shrinks from e^{O(√log n)} to a power of log n. That is why k = 3, 4 enter. An averaged telescoping sum replaces the proofs by contradiction, which is why the conclusion is "log-density one" rather than "infinitely many n".
  - The elementary steps I re-derived are correct. The container steps were not checked.
- **Dahia (arXiv:2610.18859v1, 13 Oct 2026): identified and checked.**
  - The result: Szemerédi's theorem with random differences holds for p ≥ C·n^{−c/log log k}, via a Green–Ruzsa arithmetic-Kakeya construction "suggested … by GPT 6 Astra".
  - The short proof (the paper has 5 pages) is correct on my reading.
  - It changes no r_k(N) bound. Its bearing on #142 is as an adjacent sparse-random variant, as a naming collision with this project's "Astra 6.2", and as a k-dependence (1/log log k) that contrasts with Rankin's 1/⌈log₂k⌉.
- **C17 resolved: the refereed-only statement is "some j ≤ 4096", not "some j ≤ 2048".**
  - I read the published Essential Number Theory PDF today. Its abstract and its Theorem 1 both have exponent 1/12, and Kelley–Meka (FOCS 2023) also has 1/12. With O'Bryant, r₃ = o(r_k) for every k ≥ 4097.
  - The borderline band k ∈ [2049, 4096] would need an explicit Kelley–Meka constant c > K₁₂ ≈ 388.09 (natural logs). O'Bryant's +(1/(2n)) log log term makes c = K_n itself suffice. A log log loss of Raghavan's type kills the borderline for every c.
- **Novelty.** I logged 27 search actions in IU_nulls. None of the six items was found in print; folklore risk is high for the first three.
  - Lemma G is correct, and it holds under the slightly weaker hypothesis M + 2L ≤ N + 1.
  - It gives a new quantitative corollary [derived here]: r_{k+1}(N) − r_k(N) ≥ (N/r_k(N))^{1−o(1)} on a set of natural density one. For k = 3 this is ≥ exp(c(log N)^{1/12}) from refereed inputs, much stronger than note 23's Proposition D, exp(c(log N)^{1/36−o(1)}), which is conditional on Raghavan.
  - Exclusion theorems: for k ≥ 4, no refereed or human-preprint result excludes r_k ~ N/(log N)^A for large A. Only the OpenAI Lean development (kernel-checked, read by no human) does.
  - The diagonal model Z_p^n with ln p ≍ n is correct. Its lower half is used explicitly in EHPS's own proof of their Theorem 1.1. The two-sided Θ(√ln|G|) statement was not found anywhere.

---

## 0. Scope, method, evidence, deviations

**Inputs read (this workflow).**
- Note 21: all of it.
- Note 22: all of it.
- Note 23: all of it.
- Note 02: the ladder and methods rows.
- Note 04: Q5.
- Note 08a: the B-14 thresholds, the H-levels and Q6.
- Note 91: SP-05 to SP-08, SP-33 to SP-36.
- The ledgers `V_extra-frontier-scan-2026.md` (C03, C10, S22, omissions 3 and 7), `V_extra-asymptotic-existence-regular-variation.md` (V22-16 to V22-25) and `V_extra-ratio-question-and-erdos-sources.md` (headline and V23-01 to V23-11).
- `reconciled/KR_*.csv`, only to align dedup keys with the k ≥ 4 / ratio reconciler (KR-C-057, KR-C-061, KR-C-062, KR-C-141, KR-C-159).
- Standards `00_user_playbook_standards.md` §0 and §(a).

**Local captures used as reading aids.** These were made by another model's lane and are read-only data: `opus-dossier/round2/sources/`.
- The Kıral PDF and its text extraction. The PDF is 464,255 bytes, MD5 `e5b77ae3acd2dee70b9712ed875c1517` and SHA-256 `79ff82a899e22253415159978d0403b7bc501bf7935f60975ebe7fdc7a7b972a`. The MD5 matches the Zenodo record's checksum as recorded in note 21.
- The Raghavan v3 text extraction.
- The Pollard–Codex `.tex` and the Diderot HTML.

Every statement I rely on from Raghavan v3 was re-read from the live arXiv v3 through alphaXiv (paper id 2603.27045v3), not from the capture.

**Primary sources read on 2026-11-30 PT.** No downloaded code was executed.

| Object | How | Result |
|---|---|---|
| Raghavan arXiv:2603.27045v3 (Lemma 4.4 proof, Thm 4.9, Lemma 4.10, Def A.2, Lemma A.5, Prop 4.2 proof) | alphaXiv `answer_pdf_queries` | read; text as quoted in §1 |
| Schoen–Sisask arXiv:1408.2568v1 (Def 4.3, Thm 5.1, Prop 5.3) | alphaXiv | read (arXiv v1, not the Forum Math. Sigma version) |
| Bloom–Sisask ENT PDF `msp.org/ent/2023/2-1/ent-v2-n1-p02-s.pdf` | alphaXiv (PDF) | abstract and Theorem 1: exponent **1/12** |
| arXiv 2302.07211 v1, v2, v3 abstracts; 2309.02353; 2603.27045; 0811.3057; 2302.05537 v1/v6 | Parallel `web_fetch` (cached copies, acquired Sep–Nov 2026) | as tabled in §4; the cached copies of old versions are immutable pages |
| BLS arXiv:1605.03172v1 (Lemma 3.2, Fact 3.1, eq. (3), Cor. 1.3) | alphaXiv | read |
| MOR arXiv:2607.17746v1 (Prop 4.1, Lemma 4.2, Thms 2.6/2.7, Lemma 5.1, §7, refs) | alphaXiv | read |
| Diderot record `projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d` | WebFetch (live) | v1, 27 Nov 2026, CC BY 4.0, no certificates, no visible discussion; LaTeX source link at GitHub `jpollard-cs/open-math-agents` commit 5ee1cc5 |
| Dahia arXiv:2610.18859 (abs page; full text) | WebFetch (live abs); alphaXiv (text) | v1 only, 13 Oct 2026, 5 pp., math.CO, no journal-ref |
| EHPS arXiv:2406.12290v1 (Thm 1.3, proof of Thm 1.1) | alphaXiv | read |
| Elsholtz–Pach arXiv:1903.08266v1 (Thms 3.10, 3.11, Prop 3.8) | alphaXiv | read |
| Campos–Samotij arXiv:2408.06617; arXiv:2305.05304 | Parallel `web_fetch`; re-checked live through the arXiv export API | 2408.06617 is "Towards an optimal hypergraph container lemma" (v1 13 Aug 2024, v2 19 Sep 2024); 2305.05304 is Illingworth–Michel–Scott, "The structure and density of k-product-free sets in the free semigroup" |
| ENT article page `msp.org/ent/2023/2-1/p02.xhtml` | curl (live) | received 20 Feb 2023, revised 21 Nov 2023, accepted 26 Nov 2023, published 31 Dec 2023 |
| Crossref record doi:10.1090/S0002-9947-1987-0869411-2 | curl (live) | Rosenlicht, "Growth properties of functions in Hardy fields", Trans. AMS 299 (1987) 261–272; bibliographic data only, the text was not read |
| OEIS A003002–A003005 (JSON API) | curl to stdout | data, formula and comment fields read; difference sequences searched |
| zbMATH Open API | curl | single-field queries worked; AND queries returned empty bodies (tool failure, logged) |

**Tags.**
- *documentary*: what a source says, read by me today. This is an addition to 00 §(a), recorded as a deviation.
- *paper proof (preprint / this dossier, unreviewed)*.
- *numerical, exact over a stated domain*.
- *derived here*: a short argument written out in this note, unrefereed. It needs an independent check, preferably by a non-Claude family.
- *heuristic* and *speculation* as usual.

**Deviations.**
1. The `documentary` claim tag is used, as the task allows.
2. Where this lane re-derived an elementary step in full (a few lines of arithmetic or probability), the CSV marks `verify_status = confirmed` and says so in `correction_note`. Where a longer proof was read and no error found, it stays `unverified`. Per 00 §(d), a single same-family reading is not confirmation.
3. Parallel's `web_fetch` serves cached copies. I used it only for immutable pages (old arXiv versions, abstract pages). Every "live" status was taken from WebFetch or alphaXiv instead.

---

## 1. Task 1: Kıral, "Removing a Logarithmic Loss in a Bound for Roth's Theorem" (Zenodo 24643030)

### 1.1 Record and provenance [documentary, primary]
- Zenodo record 24643030 (DOI 10.5281/zenodo.24643030), created 2026-11-29 05:31 UTC, CC-BY-4.0, one PDF.
- The header calls it an "AI-generated and AI-reviewed mathematical manuscript". It is compiled by an MSc student and not peer reviewed.
- The AI statement says:
  - Claude Code developed the two-case argument, proved the local Chang lemma and drafted the text;
  - ChatGPT helped with exploration and review;
  - Codex added the repaired Hölder-lifting proof and checked the Schoen–Sisask application;
  - the compiler did not contribute mathematically and did not verify the proof.
- Theorem 1.2: absolute C, c > 0 such that every 3-AP-free A ⊆ [N] has |A| ≤ C·N·exp(−c(log N)^{1/6}). This removes Raghavan v3's factor (log log N)^{−1/6}.
- Kıral correctly separates Raghavan's abstract form, (log log N)^{−1}, from Theorem 1.4's form, (log log N)^{−1/6}; see cross-cutting C3.

### 1.2 The argument in one paragraph [documentary]
Write L = log(2/α).
- Raghavan's iteration has O(L) density-increment steps. Each costs rank O(L⁴), because Chang's lemma is applied to an almost-period set X of relative density exp(−O(L⁴)). So the final rank is O(L⁵). The cumulative radius is exp(−O(L log L)), so the final Bohr density is exp(−O(L⁶ log L)), which gives L ≫ (log N/log log N)^{1/6}.
- Kıral keeps the radius bound but lowers the total rank to O(L⁵/log L). In the last step of the density-increment proposition he splits on Q = Σ_{γ∈Δ} |μ̂_{A′}(γ)|², where Δ = Δ_{1/2}(X), with threshold Kσ′/β₁ and K ≍ L²/log L.
  - **Case (a), Q ≤ Kσ′/β₁.** Apply a local Chang lemma to the sifted set A₁ ⊆ B₅, whose relative density is ζ ≥ exp(−O(L²)), at threshold η₀ = 2^{−17}K^{−1/2}. The rank cost is O(K·L²) = O(L⁴/log L). Frequencies in Δ where μ̂_{A₁} is small are controlled by Cauchy–Schwarz against Q.
  - **Case (b), Q > Kσ′/β₁.** Apply Chang's lemma to the almost-period set T at threshold 1/2, at rank cost O(L⁴). On the resulting Bohr set every γ ∈ Δ has Re γ ≥ 1/2, so Parseval gives a density increment by a factor ≥ K/8. Since Σ log σ_j ≤ L, there are only O(L/log L) such steps.
- Total rank O(L⁵/log L) times log(1/radius) O(L log L) gives O(L⁶). So log N ≤ C·L⁶ and α ≤ 2·exp(−c(log N)^{1/6}).

### 1.3 Dependencies: which Raghavan results it uses [documentary, read in Kıral §§2–6 and checked against Raghavan v3]

| Kıral item | Raghavan v3 item | How used |
|---|---|---|
| Def 2.1 (regular Bohr set) | Def A.2 | definition |
| Lemma 2.2 (regularisation) | Lemma A.3 | black box |
| Lemma 2.3 (volume) | Prop A.4 | black box |
| Def 2.4 (⊆_r) | Def 4.1 | definition |
| constant c = 1/(2^13·100) | §4 | the *Bohr-set* parameter (Kıral §2 says explicitly that it is not the exponent constant) |
| Lemma 4.1 | Lemma A.8 (itself from Schoen 2023, Lemma 12) | black box |
| Lemma 4.2 | Lemma 4.4 | **re-proved** in the equal-rank form; uses Lemma A.7 (lifting) and Lemma 4.3 (= Bloom–Sisask exposition, Lemma 7, unbalancing) as black boxes |
| Lemma 4.3 | Lemma 4.5 (iterated sifting; with Lemmas 4.6–4.8 and A.6 inside its proof) | black box; the heart of Raghavan's improvement |
| Theorem 4.5 | replaces Thm 4.9 | Schoen–Sisask Thm 5.1 in its correct translation form |
| Lemma 3.2 | replaces Lemma 4.10 (= Schoen–Sisask Prop 5.3, itself Sanders 2008 Prop 4.2) | self-contained proof |
| Prop 5.1 | Prop 4.2 | follows Raghavan's proof through Step 3; new Step 4 |
| §6 | proof of Thm 1.4 | new bookkeeping |

So Kıral's theorem is at most as reliable as Raghavan's sifting machinery, which is unrefereed: Lemmas 4.5–4.8 plus A.3, A.4, A.6–A.8.

### 1.4 The three errata, plus one

**E1. Raghavan v3 Theorem 4.9 is false as printed** [documentary + elementary; confirmed; also note 21 and V_extra-frontier C03].
- As printed, it asserts a set X ⊆ S with ‖μ_X^{(k)} ∗ g − g‖_∞ ≤ ε, where g = μ_A ∗ μ_M ∗ 1_L.
- Counterexample: A = M = L = {0}, S = {s} with s ≠ 0, k = 1. Then K = η = 1, X must be {s}, g = 1_{0}, and μ_X ∗ g = τ_s g, so the error is 1.
- The source it cites, Schoen–Sisask Theorem 5.1 (arXiv:1408.2568v1, read today), gives a set T ⊆ S whose almost periods lie in kT − kT. Schoen and Sisask themselves pass to X = T − z in their proof of Theorem 5.4. This is exactly Kıral's repair (X = T − t₀, which need not lie in S).
- Impact on Raghavan's Theorem 1.4: none expected. The application only needs X inside a dilate of B₇.

**E2. Regularity mismatch** [documentary, primary; confirmed].
- Raghavan Def A.2: (1 − 100d|κ|)|B| ≤ |B_{1+κ}| ≤ (1 + 100d|κ|)|B| for |κ| ≤ 1/(100d).
- The source of his Lemma 4.10, Schoen–Sisask Prop 5.3, uses Schoen–Sisask Def 4.3: 1 − 12d|δ| ≤ |B_{1+δ}|/|B| ≤ 1 + 12d|δ| for |δ| ≤ 1/(12d).
- Kıral's Example 3.1 separates the two notions; I checked it.
  - Take G = Z/3Z and B = Bohr({γ}, √3/1.02). Then |1 − γ(x)| = √3 for x ≠ 0, so B = {0}.
  - B_{1+u} = {0} for |u| ≤ 0.01, so B is regular in Raghavan's sense.
  - B_{1.02} = G, because the radius is exactly √3 and Bohr sets use ≤. So |B_{1.02}| = 3 > (1 + 12·0.02)·1 = 1.24, and the Schoen–Sisask condition fails at u = 0.02 ≤ 1/12.
- This is a citation-hygiene issue, harmless in substance. Kıral avoids it by proving Lemma 3.2 directly from Def A.2 and Lemma A.3.
- Note also that Schoen–Sisask Prop 5.3 does not assert that the new Bohr set is regular, while Raghavan's Lemma 4.10 adds this; Lemma A.3 supplies it at the cost of halving the radius.

**E3. Raghavan v3 Lemma 4.4: the written proof does not support its error terms** [documentary, primary + elementary; confirmed]. The live v3 text says the following.
- **B₀ := B_{1+1/(200d)}.** The proof then claims, "by Lemma A.5", that ‖μ_{B₀} ∗ μ_C − μ_{B₀}‖₁ = O(c), and that |μ(B₀)^{−1} − μ(B)^{−1}| ≤ 2^{−7}μ(B)^{−1} "provided c is small".
  - Lemma A.5 bounds ‖μ_{B_{1+δ}} ∗ μ − μ_{B_{1+δ}}‖₁ ≤ 200(ρ+δ)d. Here δ = 1/(200d) and ρ = c/d, so the bound is 200c + 1 ≥ 1. It is not O(c).
  - Regularity of B allows |B₀|/|B| up to 1.5, independently of c. So the second claim fails as written, by up to 1/3.
  - B₀ itself is not known to be regular.
  - (The same B₀ = B_{1+1/(200d)} is harmless in the proof of Lemma 4.8, which only needs |B₀|/|B₁| ≤ 2 and B₁ + B₂ ⊆ B₀.)
- **The unbalancing Lemma 4.3** (Bloom–Sisask exposition, Lemma 7) needs f̂ ≥ 0. Raghavan applies it to f = μ(B)·(μ_A − μ_{B₀}∗μ_{B′}) ∗ (μ_A − μ_{B₀}∗μ_{B′}), whose Fourier transform is β·û², complex in general. Yet the displayed conclusion is about the ∘-form u∘u, whose transform is β|û|² ≥ 0. So this is a ∗/∘ slip.
- **The two mixed terms** of (μ_A − h)∘(μ_A − h) are a(−x) and a(x), with a = μ_A ∗ h. The text writes them as 2(a(x) − μ(B₀)^{−1}). This is cosmetic, because both are bounded pointwise on the symmetric support of ν.

Kıral's repair takes B₀ = B_{1+c/d} (not assumed regular), applies Lemma 4.3 to H = β(u∘u), and keeps the mixed terms separate. **This lane re-derived every inequality** [derived check; unverified per Deviation 2]:
- (3): 1 ≤ |B₀|/|B| ≤ 1 + 100c.
- (4): ‖τ_y μ_{B₀} − μ_{B₀}‖₁ ≤ 200(1+r)c for y ∈ B_{rc/d}, r ≤ 6, by the annulus B_{1+(1+r)c/d} ∖ B_{1−(1+r)c/d}.
- (5): |a(z) − m₀| ≤ 400(1+r)c·m.
- For z ∈ C: |a(z) − m| ≤ 900cm and |b(z) − m| ≤ 900cm.
- μ_A∗μ_A = u∗u + 2a − b.
- |⟨u∗u, μ_C⟩| ≥ (1/2 − 2700c)m ≥ 3m/8, since 2700c = 0.0033.
- Hölder with γ^{−1/p₀} ≤ 3/2.
- Lemma A.7 with outer set B′ and inner sets B″, B‴ ⊆ B′_{1/(400d)}, since c < 1/400.
- ‖u∘u‖_{p₁}(ν) ≥ m/8.
- Lemma 4.3 with ε = 1/8 gives ‖u∘u + m‖_p(ν) ≥ (1 + 1/16)m.
- On supp ν ⊆ 4B′ ⊆ B_{4c/d}: |a(±x) − m₀| ≤ 2000cm and |b(x) − m₀| ≤ 1400cm, plus 0 ≤ m − m₀ ≤ 100cm. The total is 5500c·m = 0.0067m < m/32.
- Hence ‖μ_A∘μ_A‖_p(ν) ≥ (1 + 1/32)m, which is conclusion (3) with the stated 1 + 2^{−5}.

I found no error. Lemma A.7 and Lemma 4.3 remain black boxes.

**E4 (new here, minor).** In the proof of Prop 4.2, Raghavan writes the radius factor as (c/2d)^{O(L(σ′))}, with L(x) := log(2/x) defined for x ∈ (0, 1]. But σ′ ≥ 1 + 2^{−7} > 1. Lemma 4.5(3) itself has (c/2d)^{O(log σ)}, so this is a notational slip. Kıral's Remark 4.4 reads it the same way.

### 1.5 Checks of Kıral's own new steps
- **Lemma 3.2, the local Chang lemma under Raghavan regularity.** I checked every step:
  - the parameter k = ⌊4a^{−2}log(3/ζ)⌋ + 1 ≤ 8a^{−2}L(ζ);
  - the smoothing measure M = μ_{B_{1+κ}} ∗ μ_D^{(k)}, constant on B, with E[M·1_Y] ≥ (4/5)ζ by regularity at κ ≤ 1/(400d);
  - the exponential-moment bound E_{x∈Y} P ≥ exp(ma²/4) via log(1+y) ≥ y − y² on y ≥ −1/2;
  - E[M·P] ≤ 1 + 3^{−k}(3/2)^k ≤ 3/2 for families dissociated relative to S = {|μ̂_D| ≥ 1/3};
  - the maximal-family representation γ = λ + s;
  - the phase bound |1 − γ(x)| ≤ (2 + 480000)·2^{−19}·v ≤ v;
  - the radius 2^{−23}vra²/(d²L(ζ)).

  No error found [unverified, single same-family reading].
- **Prop 5.1 Step 4.**
  - Case (a): the three-part split of the phase error E(x) gives 2^{−11} + 2^{−11} + 2^{−12} = 5·2^{−12} < 2^{−9} (times σ′/β₁). The third part is 2η₀(Q·T₂)^{1/2} ≤ 2^5·η₀K^{1/2} = 2^{−12}.
  - Case (b): ‖μ_{A′} ∗ μ_{B₈}‖_∞ ≥ E(μ_{A′}∗μ_{B₈})² ≥ Q/4. This uses E f = 1 and f ≥ 0, and μ̂_{B₈}(γ) = E_{B₈} Re γ ≥ 1/2 on Δ by the symmetry of B₈.

  Both are correct.
- **§6 bookkeeping.**
  - J ≤ 2^{13}L₀.
  - Large steps J_b ≤ L₀/log(K/8) ≤ 6L₀/log(2+L₀).
  - Rank d_J ≤ C_d·L₀⁵/log(2+L₀).
  - log(1/ρ_J) ≤ C_ρ·L₀·log(2+L₀).
  - log 1/(μ(H₁)μ(H₂)) ≤ C_V·L₀⁶.
  - The final counting step uses α̃_J ≥ α₀.

  All are consistent.

### 1.6 Grade of the main claim
**Partly verified** in 00 §(a)'s grading terms:
- the errata and the new step check out;
- the black-box dependencies are unverified;
- there is no human or non-Claude review;
- it is AI-generated, unrefereed, and its compiler disclaims verification.

Label: `unverified`. It is plausible as a bookkeeping refinement (note 21 said medium-high and I agree). A falsifier would be a gap in Raghavan's Lemma 4.5, or a step in Prop 5.1 that silently needs B₈ ⊆ B₇. Case (a) uses B₈ ⊆ B₅, which is fine, because the frequencies outside Δ are killed by |μ̂_X|^k alone.

### 1.7 Consequences and a correction
- **Ratio threshold** [derived; agrees with note 23, V23-07 and KR-C-061]. A clean 1/6 does not move the threshold k ≥ 65 unless the exponent constant exceeds K₆ = 6·2^{5/2}·(ln 2)^{5/6} = **25.008** in natural logs (33.94 in base 2). See §4.
- **Correction** [error in note 91 SP-05 "attack ideas", repeated in KR-C-061]. These cite "Raghavan's internal constant c = 1/(2^13·100)" in the threshold-33 discussion. That number is the Bohr-set regularity parameter of Raghavan §4. Kıral §2 explicitly distinguishes it from the existential exponent constant. The exponent constant is unspecified in Raghavan, Kelley–Meka, Bloom–Sisask and Kıral alike. The threshold conclusion ("33 not reachable") is unaffected.

---

## 2. Task 2: the Pollard–Codex manuscript (Diderot, 27 Nov 2026)

### 2.1 Record [documentary, live today]
- Diderot paper 4d2b4f71…, math.CO, **v1, submitted 27 Nov 2026**, "Jordan Pollard · OpenAI Codex", CC BY 4.0.
- No certificates. No discussion visible without signing in.
- The abstract states that Pollard initiated and directed the project, and that Codex and collaborating AI agents developed the proof and wrote the manuscript, which "awaits independent mathematical review".
- The PDF is hosted on a Railway file server. The LaTeX source is linked at GitHub `jpollard-cs/open-math-agents`, commit 5ee1cc5.
- The `.tex` author line reads "OpenAI Codex with collaborating AI agents" (X_other R2-P06).
- The search engines I tried do not index the manuscript's title (IU-N-008).

### 2.2 What it proves [paper proof, preprint (Diderot v1; AI-generated); unverified]
- **Theorem 1.** With α = 1/⌈log₂k⌉,

  0 ≤ (1/log X)·Σ_{n≤X} (1/n)·(log₂ I_k(n)/r_k(n) − 1) ≪_k log log X/(log X)^{1−α}.

  Hence log₂ I_k(n) = (1+o(1))·r_k(n) on a set G_k of logarithmic density one, for every k ≥ 3. For k = 3, 4 the mean excess is O(log log X/√log X). This answers, along a log-density-one set, the first clause of MOR Question 7.1.
- **"Uniform control on shorter ranges."** The harmonic mean excess tends to 0 on every range [2^T, 2^{T+H}) with H/(log T)² → ∞ (for k = 3, 4).
- **Consequence.** On G_k a uniform AP-free subset has (1/2 + o(1))·r_k(n) elements, with high probability.
- **Appendix (6).** For 1 ≤ j ≤ r_k(n) and every n:

  j·log(r/j) ≤ log I_{k,j}(n) ≤ j·log(r/j) + O_k(j·[log(er/j)]^α).

### 2.3 Its slow-variation condition [documentary]
"A sufficient condition for sharp counting at **all** lengths would be ρ(⌊n/(log n)^{20k}⌋)/ρ(n) → 1." The manuscript says its averaged estimate allows sparse upward jumps of f(s) = log(2^s/r_k(2^s)), that is, downward density cliffs, and so does not establish the condition.

This is condition (R2) of note 22, a polylog-window slow variation. It is **strictly stronger than regular variation** [derived; note 22 agrees]:
- RV requires D(N) → 0 at each doubling.
- (R2) requires the *sum* of D over about C·log₂log n consecutive doublings to tend to 0, i.e. a rate o(1/log log n) per doubling on average over windows.
- Within the elementary inequality class one can spread a defect η/(C log log n) per doubling over sparse windows. That keeps RV and breaks (R2).

### 2.4 Comparison with BLS Lemma 3.2 and MOR Lemma 4.2 (both read today in primary form)

| | BLS 2016/17, Lemma 3.2 (arXiv:1605.03172v1) | MOR 2026, Lemma 4.2 (arXiv:2607.17746v1) | Pollard–Codex §4 (Diderot v1) |
|---|---|---|---|
| Comparison scales | n vs M(n) = n·log^{−3k}n·(r(n)/n)^{k+2}, i.e. window e^{O(k√log n)} | n vs ℓ = n·e^{−√log n} | 2^{t−h} vs 2^{t+h} with h = ⌈20k·log₂T⌉, i.e. window (log n)^{O(k)} |
| Precision | constant factor C(k) > 4 | 1 − 1/log log n | D_t ≤ T^{α−1}(log T)³ → 0 |
| Conclusion | infinitely many n_i | infinitely many n_i | dyadic shells of logarithmic density one |
| Proof | contradiction: t ≈ √log n/(2(5k+11)) iterations against Behrend f(n) > 2^{−5√log n} | contradiction: t ≥ √log m/3 iterations from m to √m, against the hypothesis r_A ≥ n^d·e^{−O(log n)^α} | averaged telescoping Σ_{T≤t<2T} D_t ≤ 2h·f(2T+h) ≪ T^α·log T |
| Range of k | all k ≥ 3 (needs only Behrend) | needs α < 1/2, so k ≥ 5 via Rankin | all k ≥ 3 (any α < 1) |
| Used for | 2^{O(r_k)} counts at infinitely many n (Thm 1.2); upper density ≥ 1 − ε (Cor 1.3) | 2^{(1+o(1))r_k} at infinitely many n for k ≥ 5 (Thm 2.6) | 2^{(1+o(1))r_k} on log-density one, k ≥ 3 |

**What is new in Pollard–Codex, and why k = 3, 4 enter** [derived from reading the three texts].
1. **The window.**
   - MOR's supersaturation (Prop 4.1) samples a grid of side ℓ = n·e^{−√log n}. That needs density smoothness over a factor e^{√log n}.
   - For a Behrend-shaped r₃, h(n) − h(n·e^{−√log n}) ≈ c/2 does not tend to 0. This is MOR's own §7 remark, which says that even with r₃(n) = n·exp(−√log n) hypothesis (9) cannot be guaranteed.
   - Pollard–Codex instead refines the containers in two stages. The first stage stops at size ≤ 2T·r. The second applies Campos–Samotij Theorem A inside each first-stage set V, so the fingerprint cost is paid on |V| ≈ Tr rather than n, and q can be polynomially small (T^{−3}).
   - Its grid estimate (2), with base point range padded to {1 − dm, …, n}, then works at m = n/(log n)^{20k}.
   - At a polylog window, h(n) − h(n/(log n)^C) ≈ c·θ·C·log log n/(log n)^{1−θ} → 0 for every θ < 1. That is why θ = 1/2 (k = 3, 4) is no obstacle.
2. **Averaging instead of contradiction.** The same telescoping that drives the dossier's "bad doubling scales have log density 0" (08a P4, X_other O1, C2 Prop G; note 22 §Q4) gives log-density one. BLS and MOR use its contrapositive and get "infinitely many n".

**Checks performed** [this lane, same family]. The following are correct:
- the grid estimate (2): Pr(x ∈ J) = m/(n + dm) exactly; pair probability ≤ u·ω(|x−y|)/π(d) ≤ u·log₂n/π(d); at most q^{1−k}|B| cover members;
- the parameter arithmetic: θ ≪ T^{3(k−1)}·T·log T·T^{−10k} = o(1/T), giving |B| ≤ n·ρ(m)·(1 + O(1/T));
- ρ(m) = e^{D_t}·ρ(K) ≤ e^{D_t}(1 + n/K)·ρ(n);
- the multiplicity bound "each increment counted ≤ 2h times";
- the harmonic summation to O((log X)^α·log log X).

Not checked:
- the first-stage family (1), via MOR Thm 5.4 eq. (22) or via the appendix;
- the exact form of Campos–Samotij Theorem A;
- the appendix bound (6).

Grade: **Partly verified; unverified overall** (AI-written, unreviewed).

### 2.5 Side findings [documentary, primary]
- **MOR v1 reference [10] has the wrong arXiv ID.** It cites Campos–Samotij, "Towards an optimal hypergraph container lemma", as arXiv:2305.05304. That ID is Illingworth–Michel–Scott, "The structure and density of k-product-free sets in the free semigroup". The correct ID is **arXiv:2408.06617**, which Pollard–Codex cites correctly. It is a bibliographic error in a human paper, with no mathematical impact.
- **BLS v1 eq. (3)** states Rankin's lower bound as n/2^{c_k(log n)^{1/(k−1)}} for k ≥ 4, the same 1/(k−1) as the Er73 misprint (cross-cutting C9). O'Bryant has 1/⌈log₂k⌉. It is harmless in BLS, whose proofs use only Behrend. This confirms note 22's contradiction 4 from the primary source.
- **The Rankin exponent keeps drifting in 2024.** In a comment of 24 Jul 2024 on Kalai's blog post "Pushing Behrend Around II", M. Elkin is reported to have given Rankin's exponent as 1/(k(k−1)). Z. Hunter replied with 1/⌈log₂k⌉. (Secondary source; weak tier.) This is one more instance of C9's drift.

---

## 3. Task 3: Dahia, arXiv:2610.18859

### 3.1 Identification [documentary, primary]
- Gabriel Dahia (EPFL), "Szemerédi's theorem with random differences and arithmetic Kakeya", arXiv:2610.18859, **v1 only (13 Oct 2026)**, 5 pages, math.CO, no journal reference.
- **Theorem 1.1.** There is an absolute c > 0 such that, for every k ≥ 3, δ > 0 and p ≥ C(δ,k)·n^{−c/log log k}, with high probability every S ⊆ [n] with |S| ≥ δn contains a k-AP whose common difference lies in the p-random set D ⊆ [n].
- This improves the threshold n^{−2/k+o(1)} (Briët–Dvir–Gopi for even k; Briët–Castro-Silva, Electron. J. Combin. 31 (2024) for odd k) for all large k.
- **Method.** A small-cover Lemma 1.2 in the style of Alon–Pham, built from Green–Ruzsa (Period. Math. Hungar. 78 (2019), Thm 1.7): a set Y ⊆ [Cn] with |Y| ≤ n^{1−c/log log k} containing a k-AP of every difference d ∈ [n]. It is combined with Varnavides' supersaturation.
- The AI-use section says the author prompted "GPT 6 Astra Pro", which suggested the Green–Ruzsa construction.

### 3.2 Check [derived check, same family]
- Every k-AP P ⊆ S with difference d is t + P_d for a unique pair (t, d), with t ∈ [−Cn, n].
- Varnavides gives ≥ ε·n² pairs.
- Pigeonhole on t gives F = (t* + Y) ∩ S with |D_k(F)| ≥ ε·n/(2C+1).
- F is determined by t* and a subset of Y, so |𝓕| ≤ (2Cn+1)·2^{|Y|}.
- A union bound with (1−p)^{γn} finishes.

Correct on my reading. The paper notes that improving the Green–Ruzsa Y cannot help k ∈ {3, 4} polynomially: k = 2 already forces |Y| ≥ n^{1/2}, while Briët–Castro-Silva already give n^{−1/2+o(1)} there.

### 3.3 Bearing on #142 [derived / heuristic]
1. **No r_k(N) bound moves.** The statement is dense: δ is fixed, and the constants depend on δ through Varnavides' ε(δ, k), which is implicitly a quantitative Szemerédi bound. It never mentions r_k(N), Behrend or Rankin (checked in the text).
2. **An adjacent function.** The random-difference analogue r_k^{(D)}(n) := max{|S| : S ⊆ [n], no k-AP with difference in D} equals r_k(n) when D = [n]. Dahia shows r_k^{(D)}(n) = o(n) whp at p ≥ n^{−c/log log k}. An "asymptotic formula" question for r_k^{(D)} has not been posed anywhere I looked [blindspot].
3. **A k-flow contrast.** The k-dependence here, c/log log k, decays more slowly than Rankin's exponent 1/⌈log₂k⌉. In this problem long progressions are cheap in a different currency.
4. **Provenance.** It is a human-written, AI-suggested result, and a naming collision: Dahia's "GPT 6 Astra" is not this project's "Astra 6.2" (V_connections V35; 90 §G).
5. Note 90's question "Does Dahia 2610.18859 hold up?" is answered: yes on one reading, short and elementary given Green–Ruzsa and Varnavides. It is unrefereed.

---

## 4. Task 4: the ratio-threshold conflict C17

### 4.1 Inputs, re-verified today

| Input | Exponent a in r₃ ≤ N·exp(−c(log N)^a) | Status | Evidence |
|---|---|---|---|
| Kelley–Meka, FOCS 2023, pp. 933–973 | 1/12 | refereed (proceedings) | V23-02; arXiv v6 Thm 1.2. arXiv v1's *abstract* gives only "β"; per V23-02 the v1 full text has d^{11}, i.e. 1/11 |
| Bloom–Sisask exposition, **published** ENT 2 (2023) 15–44 | **1/12** (abstract and Theorem 1) | refereed (journal) | ENT PDF read today |
| Bloom–Sisask exposition, arXiv abstracts | v1 (14 Feb 2023) 1/11; **v2 (1 Apr 2025) 1/11**; v3 (13 May 2025) 1/12 | arXiv versions, not refereed | read today; v2 was unchecked in V23-03 |
| Bloom–Sisask 2309.02353 | 1/9 | preprint, v1 only, no journal-ref | read today (cached copy); note 21 live |
| Bloom–Sisask, announced | 5/41 | never written up | ENT "Improvements" paragraph read today |
| Raghavan v3 Thm 1.4 | 1/6 with (log log N)^{−1/6} (abstract: (log log N)^{−1}) | preprint | read today |
| Kıral Thm 1.2 | 1/6, clean | AI preprint | §1 |
| O'Bryant (EJC 18 (2011) P59) | r_k(N) > C·N·2^{−n·2^{(n−1)/2}(log₂N)^{1/n} + (1/(2n)) log₂log₂N}, n = ⌈log₂k⌉ | refereed | arXiv abstract and EJC text read today |

The ENT paper also states:
- 1/9 is reachable by a small modification, and 5/41 by a lengthy optimisation;
- the authors "believe" 1/7 is the natural limit of *these* methods;
- 1/3, "or perhaps even 1/4", seems the limit of any Bohr-set density-increment argument.

Raghavan's 1/6 already exceeds that 1/7 belief, through new ideas (iterated sifting and radius control). This is not a contradiction.

### 4.2 Derivation, with lower-order terms [derived here, unreviewed]
In natural logs, O'Bryant gives r_k(N) ≥ C_k·N·exp(−K_n(ln N)^{1/n} + (ln 2/(2n))·log₂log₂N), with

K_n = n·2^{(n−1)/2}·(ln 2)^{1−1/n}.

Values (computed with py 3.12): K₂ = 2.3548 (= 2√(2 ln 2), Behrend), K₆ = 25.0081, K₇ = 40.9028, K₉ = 103.9619, K₁₁ = 252.2543, K₁₂ = 388.0934, K₁₃ = 593.1889. Hence:

r₃(N)/r_k(N) ≤ C_k^{−1}·exp(−c(ln N)^a + K_n(ln N)^{1/n} − (ln 2/(2n))·log₂log₂N).

1. **Strict case 1/n < a.** The exponent tends to −∞ for every c > 0, whatever the lower-order terms. So r₃ = o(r_k) as a **full limit** over all N.
2. **Borderline a = 1/n.** The ratio is ≤ C′·exp(−(c − K_n)(ln N)^{1/n}) × (log₂N)^{−1/(2n)}.
   - If c > K_n, it tends to 0.
   - If c = K_n, it still tends to 0, like (log N)^{−1/(2n)}: O'Bryant's log log term is exactly what saves it.
   - If c < K_n, there is no conclusion.
   - The published constants c are inexplicit, and every proof gives a tiny c, so the borderline yields nothing in practice.
3. **A log log loss**, as in Raghavan, with a = 1/n: c(ln N)^{1/n}(ln ln N)^{−β} is o((ln N)^{1/n}), so no conclusion for any c. At the next n the strict case applies: (ln N)^{1/(n+1)} = o((ln N)^{1/n}/(ln ln N)^β).
4. **Telescoping.** If K is the first k with r₃ = o(r_K), then r₃/r_K = ∏_{j=3}^{K−1} r_j/r_{j+1}, with every factor ≤ 1. So some j ∈ [3, K−1] has liminf_N r_j(N)/r_{j+1}(N) = 0.

### 4.3 Threshold table

| Upper-bound input | a | First k (strict case) | j-range | Borderline band | Needs explicit c > |
|---|---|---|---|---|---|
| **KM FOCS 2023 / BS ENT 2023 (refereed)** | 1/12 | **4097** | **[3, 4096]** | [2049, 4096] | K₁₂ = 388.09 |
| BS arXiv v1/v2 abstracts (not refereed versions) | 1/11 | 2049 | [3, 2048] | [1025, 2048] | K₁₁ = 252.25 |
| BS 2309.02353 (preprint) | 1/9 | 513 | [3, 512] | [257, 512] | K₉ = 103.96 |
| BS announced 5/41 (unwritten) | 5/41 | 257 | [3, 256] | none (5/41 ≠ 1/n) | — |
| BS "natural limit" 1/7 (belief only) | 1/7 | 129 | [3, 128] | [65, 128] | K₇ = 40.90 |
| Raghavan v3 (any version; log log loss) | 1/6 − o(1) | 65 | [3, 64] | none usable | — |
| Kıral (clean 1/6; AI preprint) | 1/6 | 65 | [3, 64] | [33, 64] | K₆ = 25.008 |

### 4.4 Decision
**The refereed-only statement is "some j ≤ 4096".**
- Its two refereed inputs (KM FOCS 2023; BS ENT 2023, published PDF read today) both have exponent 1/12.
- The value 1/11 that produced note 23's "j ≤ 2048" comes from arXiv abstracts (v1 and v2 of the exposition), from KM's v1 full text, and from an MSP search snippet. It does not come from any refereed version.

So C17 is resolved, in agreement with V23-04 and KR-C-057/KR-C-159.

The refereed density form [derived]: for every large N,

min_{3≤j≤4096} r_j(N)/r_{j+1}(N) ≤ (r₃(N)/r₄₀₉₇(N))^{1/4094} → 0.

So lim_N min_j = 0 (the uniform-in-N form), and some fixed j* ∈ [3, 4096] has r_{j*}/r_{j*+1} → 0 along a set of upper density ≥ 1/4094. The covering by 4094 sets and the subadditivity of upper density are elementary.

---

## 5. Task 5: novelty (assume each item is known, then try to find it)

**Search log.** 27 logged search actions, one row each in IU_nulls.csv (IU-N-001 to IU-N-027). They cover:
- WebSearch ×11 (IU-N-001 to N-004, N-007 to N-011, N-024, N-025);
- Parallel web_search ×1, with 4 queries (IU-N-005);
- Tavily ×1 (IU-N-006);
- alphaXiv discover ×2 (IU-N-012, N-013);
- alphaXiv full-text reads ×4, of EHPS, Elsholtz–Pach, Dahia, and BLS with MOR, for relevant remarks (IU-N-020 to N-022, N-026);
- zbMATH Open API ×4 logged batches of 16 query strings in all (IU-N-014 to N-017). Only the `ti:progression-free` title search returned usable records; the rest were empty, failed, or noise. Single-word diagnostic probes are not tallied;
- OEIS ×2, of the entry fields and a difference-sequence search (IU-N-018, N-019);
- one live Diderot fetch (IU-N-023);
- one arXiv-identifier lookup, of cached abstract pages (IU-N-027).

MathSciNet and Google Scholar were not accessible; that is a blindspot. "Not found" means not found in these venues on 2026-11-30 PT, and "to our knowledge" applies throughout.

### 5.1 Lemma G and Theorem G (91 SP-06)
- **Statement.** For k ≥ 2, M ≥ 0, L ≥ 1 and M + 2L ≤ N: r_{k+1}(N) ≥ r_k(M) + r_{k+1}(L).
- **Proof check** [derived here; confirmed by re-derivation]. Take A ⊆ [1, M] extremal k-AP-free and B ⊆ [N−L+1, N] a translate of an extremal (k+1)-AP-free set. Let t₁ < … < t_{k+1} be a (k+1)-AP in A ∪ B.
  - With 0 terms in B, A would contain a k-AP.
  - With exactly 1 term in B, that term is t_{k+1}, and t₁…t_k is a k-AP in A.
  - With ≥ 2 terms in B and ≥ 1 in A, the difference d = t_{k+1} − t_k ≤ L − 1. The last A-term is then ≥ (N−L+1) − (L−1) = N − 2L + 2 > M, a contradiction.
  - With all terms in B, B would contain a (k+1)-AP.
- **Sharpening** [derived here]. The argument needs only M ≤ N − 2L + 1, i.e. **M + 2L ≤ N + 1**. At L = 1 this is exactly note 04's "append a top element" lemma, r_{k+1}(N) ≥ r_k(N−1) + 1.
- **Theorem G** [derived here]. For fixed L, the N with an increment of r_k in (N−2L+1, N] number ≤ 2L·r_k(X) = o(X) up to X. Diagonalising gives r_{k+1} − r_k → ∞ on a set of natural density 1.
- **New quantitative corollary** [derived here, unreviewed].
  - In each dyadic block [X, 2X), take L_X = ⌊X/(ω(X)·r_k(2X))⌋ with ω → ∞ slowly. The bad N in the block number ≤ 2L_X·r_k(2X) ≤ 2X/ω(X).
  - Every other N has r_{k+1}(N) − r_k(N) ≥ r_{k+1}(L_X) ≥ r₃(L_X) ≥ L_X·e^{−C√log L_X} = L_X^{1−o(1)}.
  - Hence **r_{k+1}(N) − r_k(N) ≥ (N/r_k(N))^{1−o(1)} on a set of N of natural density 1.**
  - For k = 3 with refereed Kelley–Meka this is ≥ exp(c(log N)^{1/12}); with Raghavan it is exp(c(log N)^{1/6−o(1)}).
  - This is far stronger than note 23's Proposition D, whose gain is exp(c(log N)^{1/36−o(1)}) and conditional on Raghavan, with a simpler, deterministic proof.
  - It is still N^{o(1)}, so it says nothing about the ratio.
- **Data recheck** [numerical, exact over the OEIS data sections, N ≤ 72/70/69]. A different code path from 91's `gap_lemma_check.py` gives 1296, 1225 and 1190 admissible (N, L) pairs for k = 3→4, 4→5 and 5→6, with **0 violations** and 2, 1 and 4 tight cases, the same tight counts as 91 over a longer range. Equalities r_{k+1}(N) = r_k(N) occur only at N ∈ {1, 2, 4, 5} for 3→4; at {1, 2, 3, 5, 6, 10} for 4→5; and for 5→6 at 19 values up to 69, including 43, 44 and 69.
- **Novelty verdict.** Not found.
  - OEIS has no entry for r₄ − r₃, r₅ − r₄ or r₆ − r₅ (searched with 20-term windows).
  - A003002–A003005 carry no such formula or comment.
  - No web, alphaXiv or zbMATH hit.
  - The mechanism (block plus buffer, or appending above a gap) is the obvious one, so it is probably folklore. Do not claim priority.
  - Note 23 (D4) and note 91 (SP-06) derived the same density-one theorem independently and both called it new. Merge them, with Lemma G as primary (IU-X-006).

### 5.2 The weak ratio theorem, its uniform form, and r₃ = o(r_k)
- **Content.** r₃ = o(r_k) for large k (k ≥ 4097 refereed; 65 conditional), plus the telescoping liminf and the uniform-in-N and upper-density forms (§4).
- **Searches.** WebSearch ×3 (one of them a MathOverflow site search), Parallel (4 queries), alphaXiv discover, and a zbMATH title search (IU-N-001, N-002, N-005, N-011, N-012, N-016).
  - Nothing found states the comparison.
  - O'Bryant's EJC text mentions only "the obvious r_k(N) ≤ r_{k+1}(N)".
  - Fox–Hunter 2606.02541 states both premises for van der Waerden numbers without drawing the corollary (note 23).
- **Prior history.**
  - V_extra-ratio found that Er75b p.307 prints a joint Erdős–Szemerédi conjecture that implies r_{k+1}/r_k → ∞ (a full limit). I did not re-read it.
  - The weak theorem remains, to our knowledge, unstated in print.
- **Folklore risk: high.** Any expert who knows Rankin's exponent sees it at once (note 23).

### 5.3 The regular-variation equivalences (note 22)
1. **Natural density 0 of B_ε for all ε ⇔ RV ⇔ finiteness ⇔ finite log-measure** (22 D5).
   - The general RV literature has the tools: BGT §1.9, Kendall's sequential theorem, Bingham–Ostaszewski "Sequential regular variation" (arXiv:1901.07060, 2019), and BGT §2.9 "Exceptional sets".
   - No application to r_k was found.
   - The equivalence depends on the r_k-specific uniform log-continuity D1, which comes from the digit product.
   - Verdict: not found; moderate folklore risk.
2. **Both Matuszewska indices equal 1.** The upper index ≤ 1 for subadditive functions is standard in spirit; the lower index ≥ 1 comes from supermultiplicativity (MOR Lemma 5.1, generalising Ruzsa). The combination was not found stated for r_k.
3. **Any Hardy-field asymptotic forces RV₁.** The underlying principle is classical: in a Hardy field, x·f′/f has a limit (cf. Rosenlicht, "Growth properties of functions in Hardy fields", Trans. AMS 299 (1987), surfaced by search and not read). The #142 corollary is a two-line consequence. No source discusses Hardy-field formalisations of #142 (08a, and confirmed here).
4. **RV fails only through downward cliffs.** This is immediate from ρ(2N) ≤ ρ(N). Not found stated.

### 5.4 Exclusion theorems ("no formula of type X"; 91 SP-07)
- **k = 3.**
  - r₃ ≁ cN^α (Behrend for α < 1; Roth for α = 1).
  - r₃ ≁ N/(log N)^A for any A (Kelley–Meka, refereed). This answers, for k = 3, Erdős–Graham's 1979 question whether r_k = o(n/(log n)^t) for every t (note 23 Q4).
  - r₃ ≁ N·exp(−c(log N)^β) for β ∉ [1/12, 1/2]. The endpoints are not excluded because the constants are inexplicit.
  - These are immediate corollaries of published bounds, folklore-level. The value is in the formal packaging (SP-04 and SP-07).
- **k ≥ 4: a sharp observation** [derived here].
  - The refereed upper bounds for k ≥ 4 are:
    - Green–Tao's N/(log N)^c for k = 4;
    - Leng–Sah–Sawhney's five-term bound N/exp((log log N)^c) for k = 5 (MPCPS 2024);
    - only Gowers-type bounds for k ≥ 6, because LSS's all-k paper (arXiv:2402.17995) is still a preprint (note 21, K1–K3).
  - Each of these is weaker than N/(log N)^A for large A, and every lower bound is far below N/(log N)^A. So **no refereed or human-preprint result excludes r_k ~ N/(log N)^A (A large) for any k ≥ 4.**
  - The only exclusion is the OpenAI family-159 Lean development, `QuantitativeDensityBound.logarithmic` (r_k ≪ N/(log N)^B for every B; cross-cutting C13). It is kernel-checked but humanly unread, and its paper-level statement is unrefereed.
  - Note 04 Q4 says the same in other words: no human result shows log(N/r_k) ≥ (log N)^c for k ≥ 4.
  - This is a formal-versus-human asymmetry worth keeping visible.
- **Novelty.** Searched once (IU-N-024); nothing beyond the bounds themselves.

### 5.5 The diagonal model Z_p^n with ln p ≍ n (91 SP-08)
- **Statement.** If ln p = α·n (p prime), then r₃(Z_p^n) = |G|·exp(−Θ_α(√ln|G|)).
- **Lower bound** [derived from primary sources]. EHPS Theorem 1.3 (read today) holds for all moduli 2 ≤ m_i ≤ m and every n: r₃ ≥ (7/24)^{n/2}·|G|/(10⁶·m²·n³). With m = p = e^{αn} this is |G|·exp(−n·(½ln(24/7) + 2α) − O(log n)). The Behrend sphere in [0, p/2)^n gives the same shape with ln 2 in place of ½ln(24/7) (Tao–Vu Ex. 10.1.3; Elsholtz–Pach Thms 3.10–3.11, effective for all m and n).
- **Upper bound.** Ellenberg–Gijswijt gives r₃(F_p^n) ≤ 3·(J(p)·p)^n with J(p) ≤ J(3) ≈ 0.918 for every p (J(p) → 0.841; EHPS eq. (1.1); a search snippet gives "between 0.84p and 0.92p").
- **Optimisation over α** [derived here, numerical].
  - The lower-side constant is minimised at α* = ln 2/2 ≈ 0.347 for the sphere, giving 2√(2 ln 2) = 2.354820 (Behrend's constant).
  - It is minimised at α* = ln(24/7)/4 ≈ 0.308 for EHPS blocks, giving 2√ln(24/7) = 2.220039 (EHPS's constant).
  - At α = 0.308 the Ellenberg–Gijswijt upper-side constant is ≥ 0.153 uniformly, and about 0.311 for large p.
  - So within the model, 0.31 ≲ ln(|G|/r₃)/√ln|G| ≲ 2.22.
- **Novelty.**
  - The lower half is *explicitly used* in EHPS's own proof of Theorem 1.1. They take n ≈ 2√(log₂N/log₂(24/7)) coprime moduli m_i ≈ N^{1/n}, so log m_i ≍ n: the diagonal regime.
  - Elsholtz–Pach remark that optimising m and n in the integer case makes Behrend superior.
  - No source states the two-sided Θ(√log|G|) result.
  - Verdict: partly anticipated (lower side explicit, upper side standard, combination unstated). Folklore.

---

## 6. Corrections this note makes to the dossier

All rows are in IU_claims, IU_gaps or IU_conflicts. Nothing is deleted.
1. Note 23 Q1 "Bloom–Sisask exposition: exponent 1/11, ENT 2 (2023)" → the published ENT version has **1/12** (IU-C-034, IU-C-035).
2. Note 23 D2/D3 "refereed-only j ≤ 2048, first k 2049, density ≥ 1/2046" → **j ≤ 4096, k ≥ 4097, density ≥ 1/4094** (IU-C-039 to IU-C-042; C17 resolved).
3. Note 91 SP-05 and KR-C-061 → "c = 1/(2^13·100)" is Raghavan's Bohr-set parameter, not the exponent constant (IU-C-016, IU-X-012).
4. Note 21 Gaps #9 ("only the Theorem 4.9 counterexample verified") → E2 and E3 are now verified as documentary, and Kıral's repairs re-derived (IU-C-005 to IU-C-013).
5. Note 02 §1 row 15 gives Raghavan as exp(−c(log N)^{1/6}/log log N), the abstract/v1 form. v3's Theorem 1.4 has (log log N)^{−1/6} (C3; IU-C-057). This is harmless in direction.
6. Note 23 D4, Proposition D, "new here" → superseded quantitatively by Lemma G's corollary. The two are one result with two proofs (IU-C-047, IU-X-006).
7. V23-03 left v2 unchecked → the v2 abstract says 1/11 (IU-C-035).

---

## Gaps, holes and blindspots

1. **gap.** Kıral's result rests on unverified black boxes: Raghavan Lemmas 4.5–4.8, A.3, A.4, A.6–A.8; Bloom–Sisask Lemma 7 (unbalancing); Schoen–Sisask Thm 5.1. No human or non-Claude has read the new argument. (IU-G-001)
2. **concern.** Correlated verification. This Claude-family lane checked a Claude-Code-generated argument (Kıral) and lemmas re-derived by Claude lanes (Lemma G, D5). Agreement is weak evidence (00 §(d)). (IU-G-002)
3. **error (in Raghavan v3; open there, repaired by Kıral).** Lemma 4.4's written proof does not support its O(c) claims (B₀ choice), and it applies Lemma 4.3 to u∗u. (IU-G-003)
4. **issue.** Raghavan cites Schoen–Sisask Prop 5.3 under a different regularity notion. Harmless. (IU-G-004)
5. **error (in Raghavan v3; accepted as harmless).** Theorem 4.9 is false as printed. (IU-G-005)
6. **issue.** Raghavan's O(L(σ′)) notational slip. (IU-G-006)
7. **gap.** Pollard–Codex's first-stage family (via MOR Thm 5.4 eq. (22) or the appendix), the exact Campos–Samotij Theorem A, and the appendix bound (6) were not checked. (IU-G-007)
8. **gap.** Pollard–Codex has had no independent review. Diderot shows no certificates or discussion. (IU-G-008)
9. **error (in MOR v1).** Wrong arXiv ID for Campos–Samotij. (IU-G-009)
10. **error, fixed.** Note 23's refereed threshold (2048 → 4096), fixed today. (IU-G-010)
11. **error, fixed.** Note 23's "ENT 1/11". (IU-G-011)
12. **error (minor).** Note 02 row 15 uses Raghavan's abstract form. (IU-G-012)
13. **gap.** No explicit exponent constant c exists for KM, BS, Raghavan or Kıral. The borderline bands (k ∈ [2049, 4096] refereed; [33, 64] for Kıral) are undecidable until someone extracts one. (IU-G-013)
14. **blindspot.** MathSciNet and Google Scholar were inaccessible; novelty verdicts are absence of evidence. (IU-G-014)
15. **problem.** The zbMATH Open API returned empty bodies for AND queries and HTTP 000 for `ab:` queries. Parallel serves cached copies. Search engines do not index Diderot or the Kıral title. (IU-G-015)
16. **issue.** Duplicate "new" derivations (23 Prop D; 91 Theorem G) need merging. (IU-G-016)
17. **gap.** liminf_N (r_{k+1}(N) − r_k(N)) = ∞ (SP-35) is still open. Lemma G cannot reach it: bursts of increments of r_k. (IU-G-017)
18. **concern.** For k ≥ 4, the exclusion of polylogarithmic formulas rests only on a humanly unread Lean development (OpenAI 159). (IU-G-018)
19. **gap.** The diagonal model's two-sided statement is unpublished, and its constants (≈ 0.31 vs 2.22) are far apart. (IU-G-019)
20. **blindspot.** The random-difference analogue r_k^{(D)}(n) (Dahia) has never been posed as an asymptotic-formula problem. (IU-G-020)
21. **concern.** Kıral posted a second AI manuscript the same day (Erdős #1181, Zenodo 24644402). The pattern was not assessed. (IU-G-021)
22. **gap.** I read Schoen–Sisask as arXiv v1 (2014), not the Forum Math. Sigma version that Kıral's Remark 4.7 checks against. Page and numbering agreement is assumed. (IU-G-022)
23. **gap.** Kıral's Remark 4.7 refers to "the published PDF supplied with this repository", but the Zenodo record holds one PDF and no repository is linked. A provenance gap. (IU-G-023)
24. **dilemma.** How the final report should present Kıral: as "claimed, plausible, partly checked" (informative) or as "unverified AI claim" (conservative). Both are defensible; the user's priority decides. (IU-G-024)
25. **blindspot.** Er75b p.307 (the joint Erdős–Szemerédi conjecture found by V_extra-ratio) was not re-read here. (IU-G-025)
26. **gap.** Green–Sawhney's barrier (C6: exponent 3/4 within the long-progression framework) versus Bloom–Sisask's "1/3 or 1/4" Bohr-set limit: different frameworks, not reconciled by this lane. (IU-G-026)
27. **gap.** The Hardy-field ⇒ RV principle was cited from a search hit (Rosenlicht 1987) without reading the source. (IU-G-027)
28. **hole.** No falsification run of Kıral's Prop 5.1 on a toy group (e.g. F_3^n with Bohr sets replaced by subspaces) was attempted. Such a run would catch sign or constant errors cheaply. (IU-G-028)

## Contradictions / disputed points

1. **C17: the refereed threshold.** Note 23 says j ≤ 2048, using ENT 1/11. The published ENT version has 1/12 → **j ≤ 4096**. *Resolved* (IU-X-001).
2. **C1: the exposition exponent.** arXiv v1/v2 abstracts say 1/11; ENT (published) and v3 say 1/12. *Source-dependent*, published = 1/12 (IU-X-002).
3. **Kıral versus Raghavan v3's printed text** (Thm 4.9; regularity; Lemma 4.4 proof). *Resolved* for Kıral on the printed statements; the impact on Raghavan's Theorem 1.4 is nil (IU-X-003).
4. **Raghavan Def A.2 (100, 1/(100d)) versus Schoen–Sisask Def 4.3 (12, 1/(12d)).** *Source-dependent*, harmless (IU-X-004).
5. **MOR v1 ref [10] (arXiv:2305.05304) versus the actual Campos–Samotij ID (2408.06617).** *Resolved* (IU-X-005).
6. **Note 23 Prop D versus note 91 Theorem G.** The same theorem, both "new", with different strength. *Resolved*: merge, Lemma G primary (IU-X-006).
7. **BLS v1 eq. (3), Rankin with 1/(k−1), versus O'Bryant's 1/⌈log₂k⌉.** *Resolved* for O'Bryant (IU-X-007).
8. **Elkin (blog comment, 2024), 1/(k(k−1)), versus Hunter's correction.** *Resolved* (IU-X-008).
9. **BS ENT 2023 "1/7 natural limit of these methods" versus Raghavan's 1/6 (2026).** Not a contradiction: new methods. *Resolved* (IU-X-009).
10. **Raghavan's abstract (−1) versus Theorem 1.4 v3 (−1/6), and note 02 row 15.** *Source-dependent* (C3) (IU-X-010, IU-X-011).
11. **91 SP-05 / KR-C-061 "Raghavan's internal constant c = 1/(2^13·100)" in the k = 33 discussion versus Raghavan §4 and Kıral §2** (a Bohr parameter, not the exponent constant). *Resolved* (IU-X-012).
12. **Novelty of Lemma G and the weak ratio theorem.** 91, 23 and 08a call them new or not found; folklore risk is high. *Open* (IU-X-013).
13. **Pollard–Codex authorship.** The Diderot record says "Jordan Pollard · OpenAI Codex"; the `.tex` says "OpenAI Codex with collaborating AI agents". *Resolved*: both are true; the Diderot page states the roles (IU-X-014).
14. **V23-03 "v2 not checked" versus today's read** (the v2 abstract says 1/11). *Resolved* (IU-X-015).
15. **Bloom–Sisask "1/3 or 1/4" versus Green–Sawhney's 3/4** (C6). Different frameworks and normalisations; not checked. *Open* (IU-X-016).

## Weird, opposite and distorted angles

- **An AI pipeline audits a human preprint and is right three times.** Kıral's manuscript (Claude Code, ChatGPT, Codex) found three genuine slips in the best k = 3 preprint. A human-written survey (Peluse, Bull. AMS 2026) still gives 1/9 as the record. The error-finding was AI, while the refereeing so far is human and slow.
- **The repaired lemma is easier to trust than the original.** Kıral's Lemma 4.2 has explicit constants (5500c < 1/32), where Raghavan wrote "provided c is chosen small enough". The original's B₀ cannot be fixed by shrinking c at all.
- **A wrong arXiv ID in the human paper, a right one in the AI paper.** MOR (human, v1) cites Campos–Samotij under an ID that belongs to another paper. Pollard–Codex (AI) gets it right. Citation hygiene has no species.
- **The threshold that refuses to move.** Removing a whole (log log N)^{1/6} (Kıral) leaves k = 65 unchanged. Moving it to 33 needs a constant more than 25, about 2·10⁷ times Raghavan's Bohr parameter (which is not even the right constant). The ratio question is quantised in powers of two, and lower-order wins do not cross the steps.
- **A borderline saved by a log log term.** At exactly equal exponents and equal constants, O'Bryant's +(1/(2n)) log log N term still sends the ratio to 0. A refinement from 2011 decides a case that the main terms leave open.
- **The additive gap is large and useless.** r₄(N) − r₃(N) ≥ exp(c(log N)^{1/12}) on almost all N. That number is astronomical, yet still N^{o(1)}, so it is invisible at the scale of r₃.
- **Formal ahead of human, but unread.** For k ≥ 4 the only exclusion of polylogarithmic formulas is a kernel-checked Lean file that no human has digested. The machine excludes; the community cannot yet say why.
- **Random differences flip the k-flow.** In Dahia's problem the price of long progressions decays like 1/log log k, much more slowly than Rankin's 1/log₂k. The same "k → ∞" axis behaves differently in a neighbouring problem.

## Leads not followed

- **A non-Claude replay of Kıral's §5–§6**, and a finite-field toy run of the two-case step. Out of scope for one lane; correlated-verification policy (91 §vendor conflicts) says a different family should do it.
- **Reading Raghavan Lemmas 4.5–4.8 in full** (the real dependency). Time; it is the main risk in both Raghavan and Kıral.
- **Extracting an explicit constant c from Kelley–Meka or Bloom–Sisask ENT** to test the borderline band [2049, 4096]. This is a long bookkeeping task; LeanAPAP's finite-field constant (2^148) suggests c is astronomically small, so the band stays out of reach.
- **Pollard–Codex's first stage and appendix.** These need MOR §5 and Campos–Samotij Theorem A side by side. Deferred.
- **The published Forum Math. Sigma version of Schoen–Sisask**, to confirm the numbering and normalisation used by Kıral's Remark 4.7. Paywall and time.
- **Rosenlicht 1987 and BGT §2.9** to pin the classical Hardy-field and exceptional-set statements. Only Rosenlicht's Crossref record was checked (Trans. AMS 299 (1987) 261–272); neither text was read.
- **Er75b p.307** (the joint conjecture) and Er77c. Left to the sources lane.
- **MathSciNet / Google Scholar "cited by" for O'Bryant, KM and Er80.** No access; needs a human with a subscription.
- **Posing the asymptotic question for r_k^{(D)}(n)** (Dahia's random-difference analogue) as a portal. Recorded as a blindspot only.
