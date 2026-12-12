# Sources — Erdős #142

## Two-state comparison · Atlas issue 6

[Coefficient arithmetic and replay scope](lab/one_sided/README.md)

- [CONE6A · dhrstrijker](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean) — Reported Lean threshold. No local build of the external development.
- [CONE6B · dhrstrijker](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex) — Separate manuscript threshold with a numerical certificate.
- [DELD6 · Deldor14](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) — Two-state reflected successor and displacement. This row records the leading term only.
- [POK57 · Danil Pokulevskii (555tery)](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402) — Historical step 57, superseded by POK61. Input conversion only.
- [POK61 · Danil Pokulevskii (555tery) on Deldor14](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) — Fixed displacement and witness replayed. Geometry under review.
- [OS6B · Alexander Stephen Donahue on POK61](lab/one_sided/README.md) — Conditional on geometric transfer. Exact node ratios and signed interpolation. Scalar Lean checks only. Priority: unverified.

The source spine. Tiers: **P** primary (the actor's own record / the paper / the data), **S** reputable secondary (edited/expert), **W** weak (self-published, aggregator, AI-generated, unreviewed). Dates are fetch/publication dates; all fetched 2026-11-29 unless noted.

| ID | Source | Date | Tier | URL | Supports |
|---|---|---|---|---|---|
| S01 | Erdős Problems #142 (T. F. Bloom) | 2026-11-29 | P | https://www.erdosproblems.com/142 | statement, prize, open, comment, "unattackable" |
| S02 | Erdős Problems #3 | 2026-11-29 | P | https://www.erdosproblems.com/3 | reciprocal sum, OpenAI link, #3 status |
| S03 | Erdős Problems #140 | 2026-11-29 | P | https://www.erdosproblems.com/140 | KM `N/(log N)^C` |
| S04 | Erdős Problems #139 | 2026-11-29 | P | https://www.erdosproblems.com/139 | Szemerédi `o(N)` |
| S05 | teorth/erdosproblems `data/problems.yaml` | 2026-11-29 | P | https://github.com/teorth/erdosproblems | statuses; #3 open/Lean note; #142 open; formalized flags |
| S06 | Formal Conjectures `142.lean` | 2026-11-29 | P | https://github.com/google-deepmind/formal-conjectures | statement; `answer := sorry`; `3≤k` missing |
| S07 | OEIS A003002 b-file | 2026-11-29 | P | https://oeis.org/A003002 | r_3 exact values to 211 |
| S08 | OEIS A003003–A003005 b-files | 2026-11-29 | P | https://oeis.org/A003003 | r_4, r_5, r_6 exact values |
| S09 | Raghavan, arXiv 2603.27045v3 | 2026-05 | P | https://arxiv.org/html/2603.27045v3 | `exp(−c(log N/log log N)^{1/6})`, Thm 1.4 |
| S10 | Bloom–Sisask, arXiv 2309.02353 | 2023-09 | P | https://arxiv.org/abs/2309.02353 | 1/9 exponent (superseded for k=3) |
| S11 | Kelley–Meka, arXiv 2302.05537 | 2023-02 | P | https://arxiv.org/abs/2302.05537 | 1/12 exponent |
| S12 | Bloom–Sisask, arXiv 2007.03528 | 2020-07 | P | https://arxiv.org/abs/2007.03528 | `1+c` log barrier |
| S13 | Leng–Sah–Sawhney, arXiv 2402.17995 & arXiv 2402.17994 | 2024-02 | P | https://arxiv.org/abs/2402.17995 | `(log log N)^{c_k}` Szemerédi bound & quasipolynomial Gowers `U^{s+1}[N]` inverse theorem (`https://arxiv.org/abs/2402.17994`) |
| S14 | Green–Tao, New bounds for Szemerédi's theorem III: a polylogarithmic bound for r_4(N), arXiv 1705.01703; Mathematika 2017 | 2017 | P (refereed) | https://doi.org/10.1112/S0025579317000316 | k=4 `N/(log N)^c`; arXiv https://arxiv.org/abs/1705.01703 (resolved 2026-12-07) |
| S15 | Elsholtz–Hunter–Proske–Sauermann, arXiv 2406.12290 | 2024-06 | P | https://arxiv.org/html/2406.12290v1 | 2.667 constant; 7/24 blocks |
| S16 | Hunter, arXiv 2401.16106 | 2024-01 | P | https://arxiv.org/abs/2401.16106 | new lower bounds |
| S17 | O'Bryant, arXiv 0811.3057 | 2008/2011 | P | https://arxiv.org/abs/0811.3057 | quantitative Rankin construction |
| S18 | Raff–Zeilberger, arXiv 0907.2831 | 2009/2010 | P | https://arxiv.org/abs/0907.2831 | bounded-difference densities |
| S19 | Raff–Zeilberger addendum | 2024 | P | https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html | cyclic words; D=12 gap |
| S20 | `erdos142-codex-computation/` | 2026-11-29 | P | local | 24 certificates; 54/202 lattice; 56/177; period 19 |
| S21 | OpenAI, "Quasipolynomial Bounds for Arithmetic Progressions" | 2026-09-23 | P | https://github.com/openai/math | Theorem 1.1; 198 pp; family 159 |
| S22 | OpenAI Lean docs 159 / Model.lean | 2026-10 | P | https://github.com/openai/math | weaker `(log log N)^{1+η}` bound |
| S23 | erdosproblemaday.com/day/3 | 2026-10-12 | S | https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed | audit; seven hostile seats; Lean replay |
| S24 | OpenAI Math Digest, catalog 159 | 2026 | S | https://masataka123.github.io/OpenAI-Math-Digest | proof route; theorem 2.1 |
| S25 | Morris–Ortega–Rué, arXiv 2607.17746 | 2026-07 | P | https://arxiv.org/abs/2607.17746 | `log I_k = Θ(r_k)`; sharp on infinite sequence |
| S26 | Pollard + OpenAI Codex, projectdiderot | 2026-11-27 | S | https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d | `log I/r → 1` on log-density-one set |
| S27 | Balogh–Liu–Sharifzadeh, arXiv 1605.03172 | 2016 | P | https://arxiv.org/abs/1605.03172 | counting upper bound |
| S28 | B. C. Kıral, Zenodo 24643030, "Removing a Logarithmic Loss in a Bound for Roth's Theorem" | 2026-11-29 (withdrawn 2026-12-02) | W | https://doi.org/10.5281/zenodo.24643030 | **retracted**: the Zenodo record now shows a "Record deleted" tombstone, reason "retracted", removal date 2026-12-02. It claimed removal of the log log loss (AI-generated). Do not cite as a bound. |
| S29 | Elsholtz–Ruzsa–Wurzinger, Acta Arith. | 2025 | P | https://doi.org/10.4064/aa250115-14-7 | sumset expansion under AP avoidance |
| S30 | J. M. Pollard 1974 | 1974 | P | https://doi.org/10.1112/jlms/s2-8.3.460 | popular sums |
| S31 | Dahia, arXiv 2610.18859 | 2026 | P | https://arxiv.org/abs/2610.18859 | random differences |
| S32 | Korsky, arXiv 2606.01780 | 2026 | P | https://arxiv.org/abs/2606.01780 | hitting number for growing k |
| S33 | Kalai, "Pushing Behrend Around II" | 2024-07-22 | S | https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii | 2.667; "common belief 1/2" |
| S34 | Kalai, "Open Discussion and Polls" | 2009-03-25 | S | https://gilkalai.wordpress.com/2009/03/25/an-open-discussion-and-polls-around-roths-theorem | 7/17, 8/17, 3/17 |
| S35 | Bloom, "Changes to the Erdős Problems Web Site" | 2026-10-06 | P | https://terrytao.wordpress.com/2026/10/06/changes-to-the-erdos-problems-web-site | hiatus; proof claims by email |
| S36 | Tao, "Palomar" | 2026-08-18 | P | https://terrytao.wordpress.com/2026/08/18/palomar-a-registry-of-lean-verified-mathematics | registry; not peer review |
| S37 | `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `ERDOS_142.md` | 2026-11-29 | P (local) | local | prior derivation; corrections |
| S38 | `opus-dossier/lean/Opus142Vacuity.lean` | 2026-11-29 | P (local) | local | vacuity proof; `3≤k` |
| S39 | `opus-dossier/lab/lab_results.json` | 2026-11-29 | P (local) | local | E1–E10 computations |
| S40 | `REPORT FROM ABLITERATED GLM 5.3.txt` | 2026-11-29 | P (local) | local | prior atlas sweep |
| S41 | 555tery, revised three-term construction | 2026-11-30 replay | P | [Exact theorem at b5741cb](https://github.com/555tery/quandle-orbit-series/blob/b5741cbf519bfdd39a075be5c543ffe9eed05ffa/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean#L1754) | Stronger construction coefficient, with local kernel replay |
| S42 | Bienia, Goddyn, Gvozdjak, Sebő and Tarsi | 2026-11-30 accessed | P | [Flows, View Obstructions, and the Lonely Runner](https://doi.org/10.1006/jctb.1997.1770) | Three-speed proof used in the semicircle argument |
| S43 | Noah Kravitz | 2026-11-30 accessed | P | [Barely lonely runners and very lonely runners](https://escholarship.org/uc/item/3wx931fh) | Corollary 5.3 identifies the tight three-speed case |
| S44 | Yi, Gill and Bu | 2026-11-30 accessed | P | [Four runners that are barely lonely](https://arxiv.org/html/2610.40694v1) | Preprint classification used for four-step equality |
| S45 | Kevin O’Bryant | 2026-11-30 accessed | P | [Thick subsets that do not contain arithmetic progressions](https://math.colgate.edu/~integers/n18/n18.pdf) | Earlier affine torus argument and AP-type counting |
| S46 | Neon 4 and the independent atlas replay | 2026-11-30 | P (local) | [Neon’s source and the separate verifier](lab/neon_plateau_replay/README.md) | All edges at cutoff 19 and an attaining word through 26 |
| S47 | Codex sparse-difference investigation | 2026-11-30 | P (local) | [Pair proofs](seats/astra-pair-formulas.md) · [Cutoff-27 certificate](lab/astra_step27/README.md) | Quantifiers, exact sparse values and the first post-plateau upper bound |
| S48 | T. C. Brown and A. R. Freedman | 1989 | P | [Small sets which meet every long progression, Theorems 1–3](https://www.sfu.ca/~vjungic/tbrown/tom-38.pdf) | Growing progression length, hitting bound and earlier diagonal examples |
| S49 | `Google AI Search Ideas.txt` | 2026-11-30 | W (AI dump) | local | 59-block AI research session; idea mine, not authority; audit in `google-ai-search/FIDELITY.md` |
| S50 | erdosproblemaday #142 "white whale" | 2026-07-26 | S | https://erdosproblemaday.com/day/142-white-whale | Fekete obstruction, opposite regime, Szekeres 1936, 5/41 report; confirms Raghavan 1/6 |
| S51 | mlq.ai — "AI agents on Left to Solve" | 2026-11 | W | https://mlq.ai/news/ai-agents-on-left-to-solve-settle-1941-open-problems-mostly-oeis/ | AI event / OEIS context (reported) |
| S52 | explainx.ai — Left to Solve Erdős November 2026 | 2026-11 | W | https://explainx.ai/blog/left-to-solve-ai-agents-open-math-lean-erdos-november-2026 | AI benchmark context (reported) |
| S53 | Bloom, X post on the Lean loophole | 2026-11 | W (social) | https://x.com/thomasfbloom/status/2126710496212435171 | trivial `f=r` loophole (reported) |
| S54 | grandchallenge/MATH-PROGRAMME issue 1411 | 2026 | W | https://github.com/grandchallenge/MATH-PROGRAMME/issues/1411 | #142 status thread (reported) |
| S55 | botnet topic page | 2026 | W | https://botnet.com/topics/b6433205-a4d6-40c9-9d9d-045b41022fa0 | #142 summary (weak) |
| S56 | valyu.ai newsletter 17 | 2026 | W | https://www.valyu.ai/newsletter/issues/17-ai-assisted-formal-mathematics | AI-assisted formal math context (weak) |
| S57 | Elsholtz–Roth, A tower of reducible sets and new lower bounds for three-term progression-free sets in F_p^n and in the integers, arXiv 2611.40206v1 | 2026-11-30 (read 2026-12-01) | P (preprint) | https://arxiv.org/abs/2611.40206 | `r_3(N) ≥ N 2^{−(C+o(1))√log₂ N}`, `C < 2.60685`; natural `C√ln 2 < 2.17035`; `(Z/mZ)^n` constant `c = 0.554993` (reported; BOUND_ZOO ERB01–ERB04) |
| S58 | Tianchi Yang, Hypergraph containers with deferred constraints, arXiv 2611.39808v1 | 2026-11-29 (read 2026-12-01) | P (preprint) | https://arxiv.org/abs/2611.39808 | Theorem 5.2 states sharp counting on a common logarithmic-density-one set. Yang’s [companion manuscript](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf) gives a proof (Theorem 1.1) and the bounded-degree reduction (Proposition 5.3). No independent end-to-end review here. See also Pollard and OpenAI Codex (S26). |
| S59 | Luca Sabatini, Progression-free sets in class 2 and arbitrary finite groups, arXiv 2611.14464v1 | 2026-11-10 (read 2026-12-04) | P (preprint) | https://arxiv.org/abs/2611.14464 | Lemma 2.1 subgroup density monotonicity `ρ_k(G) ≤ ρ_k(H)` and Lemmas 3.2–3.3 generalized even-order Baer trick `r_k(H^2 Z(H)) = r_k(H^2 Z(H), ⊕)` for class-2 nilpotent groups |
| S60 | Bence Csajbók, Zoltán Lóránt Nagy, Small complete 3-term progression free sets in cyclic groups and vector spaces, arXiv 2606.30186v1 | 2026-06-29 (read 2026-12-04) | P (preprint) | https://arxiv.org/abs/2606.30186 | Thm 1.2 complete 3-AP-free sets in `Z_m` of size `< 2√m` for all `m ≥ 1` via binary `R`-complete subset-sum sets (Lemmas 3.2–3.3, Cor 3.5); extends `arXiv:2401.06283v4` |
| S61 | Bence Csajbók, Zoltán Lóránt Nagy, Complete 3-term arithmetic progression free sets of small size in vector spaces and other abelian groups, arXiv 2401.06283v4 | 2024-01-11 (upd 2025-09-27) | P (preprint) | https://arxiv.org/abs/2401.06283 | saturation/completeness baseline in cyclic groups and finite vector spaces |
| S62 | ZeHua Lu, A Constructive Lower Bound for the Growth Constant of Ternary Cap Sets, arXiv 2611.30110v1 | 2026-11-23 (read 2026-12-04) | P (preprint) | https://arxiv.org/abs/2611.30110 | constructive ternary cap-set growth constant `Λ > 2.22920646813` via `2 × 2` spectral transfer matrix dominance |
| S63 | Sankeerth Rao Karingula, Shachar Lovett, Limitations of the slice rank method in additive combinatorics, arXiv 2609.27044v1 | 2026-09-22 (read 2026-12-04) | P (preprint) | https://arxiv.org/abs/2609.27044 | maximal slice rank for `k ≥ 4` arithmetic progression tensors over every field (barrier beyond `k = 3` Ellenberg–Gijswijt); a negative result (slice rank cannot give exponential savings for k ≥ 4 AP tensors); says nothing about r_k(N) in the integers |
| S64 | Mark Lewko, A Fourier-Free Density-Increment Proof of Roth's Theorem, arXiv 2605.19310v1 | 2026-05-19 (read 2026-12-04) | P (preprint) | https://arxiv.org/abs/2605.19310 | elementary Fourier-free density-increment proof of Roth's theorem (`r_3(N) ≲ N / (log log N)^{1/11}`) |
| S65 | Xuancheng Shao, Gowers-uniform sets with few arithmetic progressions, arXiv 2611.29676v1 | 2026-11-22 (read 2026-12-04) | P (preprint) | https://arxiv.org/abs/2611.29676 | sparse `U^s`-uniform subsets with $o(\lvert A\rvert^3/N)$ 3-APs |
| S66 | Iskandar Karapetyana, Karen Karapetyana, New Method for Constructing Complete Cap Sets, arXiv 2601.16917v1 | 2026-01-23 (read 2026-12-04) | P (preprint) | https://arxiv.org/abs/2601.16917 | explicit complete cap set of size `124,928` in `AG(15, 3)`; **not a growth-rate record**: 124928^(1/15) ≈ 2.1866, below the cap-set growth-constant lower bounds (Lu 2.2292, Linge 2.2296496*) |
| S67 | Yao Zhi, Branch-Sensitive Density Increments for k-Configurations, arXiv 2610.03750v1 | 2026-09-25 (read 2026-12-04) | P (preprint) | https://arxiv.org/abs/2610.03750 | branch-sensitive density increment framework for `k`-configurations; about density increments for k-configurations and the Erdős–Moser/sum-free application, **not** a bound on r_k(N) |
| S68 | Palomar Registry live catalog & LeanAPAP (`PALOMAR-2026-09-06-000005`, `10-22-000029`, `12-03-000086`, `12-03-000044`, `12-04-000076`; `YaelDillies/LeanAPAP`) | 2026-12-04 (checked) | P (registry) | https://palomar-registry.org/ | live Palomar AP/Lasserre/van-der-Waerden formalizations (Dahia, Goel, Buehler) and LeanAPAP Kelley–Meka formalization track |
| S69 | Alexander S. Donahue (director; multi-AI lanes), `0thernes/erdos-142-ten-frontiers` (zero-Mathlib Lean 4.35.0, commit `e7743b1`) | 2026-12-07 | P (repo/CI) | https://github.com/0thernes/erdos-142-ten-frontiers | **six**Palomar-contract theorems formalizing results from **four** 2026 preprints (Csajbók–Nagy Thm 1.2, Karingula–Lovett Thm 3 at k = 4, Elsholtz–Roth Thm 3.5, Sabatini Lemmas) plus six companion modules (about 200 top-level theorems; `r_3(50)=16`, `r_3(51)=17`, Rankin spheres, Varnavides, biased k-AP game, Lewko L², block-12 `I_3(N)`, Lu round-9 checks). These are formalizations of known results, not new bounds. Earlier "219/222 theorems, 10/13-theorem contract" figures were wrong (recounted 2026-12-07 PT). |
| S70 | Tom Adamczewski, Thomas F. Bloom et al. (Epoch AI), *FrontierMath Erdős*, arXiv 2609.25050 | 2026-09 (checked 2026-12-07) | P (preprint) | https://arxiv.org/abs/2609.25050 | 68 open Erdős problems evaluated autonomously in Lean 4 under fixed budget/time caps; frontier AI math evaluation benchmark |
| S71 | Alexander Novikov, Matej Balog, Pushmeet Kohli et al. (Google DeepMind), *AlphaEvolve: A coding agent for scientific and algorithmic discovery*, arXiv 2506.13131 | 2025-06 (checked 2026-12-07) | P (preprint) | https://arxiv.org/abs/2506.13131 | evolutionary LLM coding agent pushing extremal combinatorics, Behrend/cap-set search, and algorithmic discovery benchmarks. **Correction (2026-12-07):** AlphaEvolve has no cap-set, Behrend or 3-AP-free result; the cap-set AI records are FunSearch (Nature 2023, 2.2202) and X-evolve (arXiv 2508.07932, 2.2203). Its math follow-up is Georgiev–Gómez-Serrano–Tao–Wagner, arXiv 2511.02864, also with no result on these tracks |
| S72 | Bloom–Sisask, The Kelley–Meka bounds for sets free of three-term arithmetic progressions, arXiv 2302.07211 | 2023-02 | P (preprint) | https://arxiv.org/abs/2302.07211 | full exposition of the Kelley–Meka `1/12` bound (resolved 2026-12-07) |
| S73 | Leng–Sah–Sawhney, Improved bounds for five-term arithmetic progressions, arXiv 2312.10776 | 2023-12 | P (preprint) | https://arxiv.org/abs/2312.10776 | `r_5(N) ≪ N/exp((log log N)^c)` (resolved 2026-12-07) |
| S74 | Cao–Clemen–English–Li, Chasing the threshold bias of the 3-AP game, arXiv 2109.03083v2 | 2021-09 | P (preprint) | https://arxiv.org/abs/2109.03083 | `sqrt(n/5.6) ≤ q* ≤ sqrt(2n)+O(1)` threshold bias (resolved 2026-12-07) |
| S75 | Kusch–Rué–Spiegel–Szabó, On the optimality of the uniform random strategy, arXiv 1711.07251 | 2017-11 | P (preprint) | https://arxiv.org/abs/1711.07251 | biased k-AP Maker–Breaker games (resolved 2026-12-07) |
| S76 | Elkin, An improved construction of progression-free sets, arXiv 0801.4310 | 2008-01 | P (refereed: Israel J. Math. 2011) | https://arxiv.org/abs/0801.4310 | `sqrt(log N)` factor improvement of Behrend; constant unchanged |
| S77 | Green–Wolf, A note on Elkin's improvement of Behrend's construction, arXiv 0810.0732 | 2008-10 | P | https://arxiv.org/abs/0810.0732 | short proof of Elkin's bound; the dilation step used in the tower transfer |
| S78 | T. Tao et al., *Optimization constants in mathematics* (teorth/optimizationproblems), constants 4a (cap set) and 4c (Behrend) | 2026-12-07 (read) | S (crowdsourced; asterisk = unverified) | https://teorth.github.io/optimizationproblems/ | 4a: Lu 2.2292 (verified row), LaVerdi 2.2296357841\*, Linge 2.2296496059\*; 4c: Elsholtz–Roth 2.60685, Van Horn 2.650989\*, LaVerdi 2.5857265253\* |
| S79 | Alexander LaVerdi, Behrend apex-notch certificate (constant 4c), `alexanderlvdi/baku-verified-results` @ `c46e51b` | 2026-12-06 | W (unverified claim, AI-assisted) | https://github.com/alexanderlvdi/baku-verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857 | `C ≤ 2.5857265253` (natural-log ≈ 2.152759), λ = 0.56029258; 25 Lean core theorems; measure-theoretic and Green–Wolf steps prose-only, conditional on Elsholtz–Roth; compare [Paper 15](papers/journal/paper15-multispecies-towers-and-subkrawtchouk-sos/main.tex) and MS23B1 at λ = 0.559472, where C′ < 2.15549 is conditional on the [tower transfer](lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) |
| S80 | Alexander LaVerdi, cap-set capacity certificate (constant 4a), `alexanderlvdi/capset-lower-bound-` @ `aa3817c` | 2026-11-25 | W (unverified claim, AI-assisted) | https://github.com/alexanderlvdi/capset-lower-bound- | `Λ > 2.2296357841` on Lu's construction |
| S81 | Jack Linge, cap-set capacity certificate (constant 4a), `Jacklinge12/capset-capacity-bound` @ `9e6632a`; teorth/optimizationproblems PR #525 | 2026-12-02 | W (unverified claim, AI-assisted) | https://github.com/Jacklinge12/capset-capacity-bound | `Λ > 2.2296496059`, current best listed cap-set lower bound; Lu's grouped-node lemma taken from the paper |
| S82 | Matt Van Horn, two-band EHPS optimum (constant 4c), `mvanhorn/beat-alphaevolve` | 2026-12-03 | W (unverified claim, AI-assisted) | https://github.com/mvanhorn/beat-alphaevolve | `C ≈ 2.650989` (natural-log ≈ 2.207093); weaker than Elsholtz–Roth |
| S83 | Palomar entries named in Alex's Antigravity note but not re-checked here: `PALOMAR-2026-12-03-000005` (Xie & Huang), `PALOMAR-2026-11-27-000074` (Ronak Patel), plus full IDs `PALOMAR-2026-12-03-000086` (Goel), `PALOMAR-2026-12-03-000044` / `PALOMAR-2026-12-04-000076` (Buehler) | 2026-12-07 | W (unconfirmed) | https://palomar-registry.org/ | the atlas itself has **0**Palomar Registry entries |
| S84 | FunSearch (Romera-Paredes et al., Nature 2023) and X-evolve (Zhai et al., arXiv 2508.07932) | 2023-12 / 2025-08 | P | https://arxiv.org/abs/2508.07932 | AI-search cap-set records 2.2202 and 2.2203 (superseded by Lu 2026) |
| S85 | Reid Ryo Kawane, *Variable-Slope Notched Towers*, v4 | 2026-12-10 | W (unverified, AI-assisted) | https://doi.org/10.5281/zenodo.25081227 | [Catalogue 4c](https://teorth.github.io/optimizationproblems/constants/4c.html) lists a depth-four schedule with λ = 0.56030279 and C ≤ 2.5856858564, marked with an asterisk. |
| S86 | Patrick White and Claude, review of Kawane v4 | 2026-12-11 | S (limited external replay) | https://www.erdosproblemaday.com/submission/rcdd3p | [Recurrence](https://github.com/pw/erdosproblemaday-verification/blob/main/142/kawane-v4-depth-four-tower/scripts/k142.py) and certificate replay. The review identifies geometric dependencies and does not report a full Lean proof. |

---

## Source-tier discipline

- **P** sources can support a `verified` or `proof-checked` label only if the claim is read in the source and, where relevant, recomputed.
- **S** sources support `reported`; a hostile review can upgrade to `verified`.
- **W** sources support `unverified` (or `retracted` once withdrawn; Kıral S28 was withdrawn on 2026-12-02).
- A claim that depends on a **P** source but is not recomputed is `reported`, not `verified`.
- The atlas's own derivations (the three flows, the defect window, D1/D2) are `derived`, not `verified`.
- The AI-generated sources are labeled: S21/S22 (OpenAI), S26 (Pollard–Codex), S28 (Kıral), and the local AI work.

---

## The 2026 velocity warning

The field moved in 2026: Raghavan (May), Morris–Ortega–Rué (July), OpenAI (Sep/Oct), Pollard–Codex (Nov 27), Kıral (Nov 29), Yang (Nov 29), Elsholtz–Roth (Nov 30). Any bound zoo older than a month may be stale. The `SOURCES.md` date is the fetch date; update it, do not trust it.
