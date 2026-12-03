# Errata

This section lists every error we know of in the literature as used by the atlas, in the atlas's own files, and in the Grok seat's earlier output. "Open" means the text is still wrong in the file named; owner lanes fix their own files (the atlas's merge rule forbids overwriting another seat's files), and handoffs are recorded in `seats/grok-corrections-for-google-ai-lane.md` and `seats/MERGE_LOG.md`. Line numbers refer to commit `3649ea1`.

## Errors about the literature (made in AI-generated sources and corrected in the atlas)

| id | wrong claim | correct statement | evidence |
|---|---|---|---|
| L-1 | "#142 is solved" (AI transcript) | open; registry, 30 Nov 2026 | erdosproblems.com/142 |
| L-2 | "Kushal" Raghavan | Rushil Raghavan | arXiv 2603.27045 |
| L-3 | Rankin exponent for $k=4$ is $1/3$ | $1/\lceil\log_2 4\rceil=1/2$ | [@obryant2011] |
| L-4 | Behrend/EHPS crossover at $4.7\times10^{22}$ | mixes base-2 constants into natural-log formulas; exact integer crossover with Salem–Spencer is $27^{11}=5{,}559{,}060{,}566{,}555{,}523$ | Neon C14, BOUND_ZOO NTB11 |
| L-5 | $r_3(100)=30$; a "SAT wall" near 100–150 | $r_3(100)=27$; $r_3(150)=35$ known | A003002 |
| L-6 | EHPS use a Gaussian tilt and annuli | EHPS use a random torus embedding and a two-dimensional block of area $\to7/24$ | [@ehps2024] |
| L-7 | nonvanishing penalty from rounding the leading Behrend objective | false for that objective (Prop. 5.15) | GR97 |
| L-8 | Sanders' bound has $(\log\log N)^5$ | $(\log\log N)^6$ [@sanders2011] | GR04; fixed (B006R) |
| L-9 | "the order of magnitude is unknown" is a myth | it is true and is the open problem | E06 |
| L-10 | Grokipedia: MB 3-AP threshold 12 | Maker-first 5, Maker-second 10 (Prop. 5.22) | GM01 |

## Consolidated atlas errata E01–E15 (status re-checked for this edition)

| id | file(s) | error | status at this edition |
|---|---|---|---|
| E01 | D11, B043, MCB01–03, MC06, Neon C17 | priority claimed for $\beta_3(13\text{--}17)$, $\beta_4(7\text{--}8)$, $\beta_6(1\text{--}4)$, which are in RZ 2009 | **fixed** (GR119) |
| E02 | B045, Neon C20 | $I_3$ "extended to 52" lies inside A051013 (to 80) | **fixed** (GR120) |
| E03 | MCB05, MC02, GR106 | $\operatorname{cap}_3(\mathbb{Z}_n)$ values are in A304884 | **fixed** (GR121) |
| E04 | B047 | "counts extend A262347 to 108"; A262347 reaches 140 | **fixed** (GR122) |
| E05 | Neon C18 | Csajbók–Nagy's theorem labeled a new resolution | **fixed** (C18 relabelled (E), credited) |
| E06 | MYTHS M20 | "order of magnitude unknown" called a myth | **fixed** (M20 now TRUE) |
| E07 | nonvanishing nearest-integer penalty carried as a lead | excluded for the leading objective only | **partly fixed**: ATLAS.md:138 and FIDELITY.md rows fixed; `google-ai-search/IDEAS.md:135` still lists the ripple as an added lead; DIGEST.md:24 and `white-paper/ERDOS_142_ATLAS.md:1670` keep a ripple experiment (acceptable as a check if labeled) |
| E08 | IDEAS A5, DIGEST, white paper | Gaussian tilt/annuli attributed to EHPS | **partly fixed**: A5 is labeled speculation; white-paper:1672 still lists the search without the disclaimer |
| E09 | DIGEST, white paper | GA rows cited before they existed | **fixed** (0c0638d) |
| E10 | ATLAS:136, EXPERIMENTS:41, :75 | "EHPS 2.219010" | **partly fixed (Lean-proved)**: ATLAS:298 and EXPERIMENTS:41 correct; `grok-dossier/lean-ci/proofs/GrokConstants.lean` kernel-proves the strict separation $2.2190 < c_{\text{555tery}} < 2.2191 < 2.2200 < c_{\text{EHPS}} < 2.2201$ (`erratum_E10_separation`); `lab/EXPERIMENTS_2026-11-30.md:75` still says "below EHPS 2.219" |
| E11 | FIDELITY row 22 | Bloom's X post "not independently verified" | **partly fixed**: the verdict column says verified, but the same row still ends "Not independently verified here" |
| E12 | BOUND_ZOO NTB11 | wrong integer for $27^{11}$ | **fixed** (BOUND_ZOO.csv:88 now prints 5,559,060,566,555,523) |
| E13 | EXPERIMENTS E2 | twin sets allow $A=B$ | **fixed** (disjoint version now treated) |
| E14 | FIDELITY row 14 | 11 values for 17 $N$ | **fixed** (full list given) |
| E15 | ATLAS, HYPOTHESES | Salem–Spencer "two limits" | **fixed** (limit-point set $[1,2^{\log_3 2}]$ in ATLAS:352, :475, HYPOTHESES:31, :110) |

Net: 11 of 15 fixed, 4 partly fixed, none wholly open (E07, E08, E10, E11 have residual sentences).

## New errata found while preparing this edition

| id | file(s) | error | correction | status |
|---|---|---|---|---|
| E16 | Grok ledger GL05, formerly RV05 ("no source found for the coefficient triangle beyond small n"); GR173 (no A334187 citation) | top-coefficient log-concavity data treated as unpublished | OEIS A334187 has every row $n\le70$, so the failures at 58, 59, 63, 64, 65 can be read off it (Grok check of the b-file). Astra had already cited A334187 (`33f77fc`). The new data begin at 71 | fixed here; register row GR181 |
| E17 | `seats/grok-tsotchke-findings.tsv` at `3649ea1` | the Grok seat's last push changed its seat table without regenerating `FINDINGS.tsv`, so CI's "Register fixed point" step fails on main (GR171, GR173, GR174 differ) | regenerate tables and manifests | **fixed** in the v0.3.6 commits |
| E18 | `scripts/make_standard_docs.py:25` → `CLAIMS.md` | ledger header hard-codes "Version: 0.1.0" while `VERSION` is 0.3.5 | read `VERSION` | fixed in v0.3.6 (minimal edit, MERGE_LOG) |
| E19 | `lab/EXPERIMENTS_2026-11-30.md:9` (Codex lane), copied into Grok ledger OP01 | "$r_k(N)=N-1$ for all $k\ge\lceil(N+1)/2\rceil$" | false at $N=2k-1$, $k$ even: $r_4(7)=5$ (the 4-APs of $[7]$ have no common element); Prop. 5.16 | **partly fixed**: ATLAS.md:140 corrected 2026-12-01; EXPERIMENTS:9 still states it; Grok OP01 corrected in v0.3.6 |
| E20 | `seats/grok-state-of-atlas.md` E12 | the erratum text quotes the same integer twice and so does not show the error it reports | the original wrong value is not recoverable from the fixed row; E12 is fixed regardless | noted here |
| E21 | Neon C18 text | "$s_3(N)\le4\sqrt N$" | the Lean theorem proves $\lvert A\rvert^2\le4N$, i.e. $s_3(N)\le2\sqrt N$ (C18 understates; nothing false); kernel-proved in `GrokThm517.lean` and `GrokSaturation.lean` | **proved** (Lean) + handoff to Neon |
| E22 | MC25 reading | "nilpotent harder than abelian" | control-dependent at order 64: $(\mathbb{Z}/8)^2$ (28) is harder than $H_4$ (32), $(\mathbb{Z}/4)^3$ (36) easier | GR178; handoff to MCode |
| E23 | `grok-dossier/README.md` | "no existing file was edited, nothing was pushed" | stale since round 4 | fixed in v0.3.6 |
| E24 | GR171 at `cdf8835` | $109452849/230000000$ rounded *down* to 0.47588195 | round upward (AGRD1); current bound $0.47450945$ (v0.4.0) | fixed in Grok files; Astra's copy of the old decimal remains (handoff) |
| E25 | earlier drafts of this paper (Kelley–Meka) | a guessed FOCS DOI resolved to an unrelated paper during reference checking for this edition | correct DOI 10.1109/FOCS57990.2023.00059 (Crossref) | caught before publication; recorded as a near miss |
| E26 | ATLAS.md:17, FRONTIER.md:23, earlier drafts of Prop. 5.8 (this seat) | Bloom–Sisask's $1/9$ (arXiv 2309.02353) treated as refereed | the note is an arXiv preprint with no journal record (authors' pages; Crossref); the refereed frontier is Kelley–Meka $1/12$; Cor. 5.9 with refereed inputs only needs $m\ge4097$ | fixed here; handoff to atlas owners |
| E27 | ATLAS.md:136 | "5/41 … announced before the 1/9 paper … needs a primary source" | the primary source is the $1/9$ note itself: its remark after Lemma 6 says a more elaborate version gives $5/41$ | handoff |
| E28 | `AGENTS.md:128`, `README.md:173`, `INDEX.md:16`, `SECURITY.md:15`, register row C13, Neon paper | OEIS data called "CC-BY-NC 4.0" | the OEIS End-User License Agreement says CC BY-SA 4.0 (oeis.org wiki, fetched 30 Nov 2026) | handoff (GR199) |
| E29 | `scripts/update_wp_builder.py:31`, `white-paper/ERDOS_142_ATLAS.md` (SA hierarchy line) | "limiting density at most 0.480612": $22829073/47500000=0.48061206\ldots$ rounded *down* and stated as an upper bound | 0.480613 if rounded; superseded by $0.47478931$ | handoff (GR199) |
| E30 | `repo.yaml`, written from `scripts/audit_build_standard.py` | A02 "no badge ribbon", A21 "no ADR directory"; B02 n/a | both exist; B02 has pins and, since v0.3.7, a hash lockfile | fixed at v0.4.0 (OI02) |
| E31 | `scripts/redact_akia_literal.py` | redaction script: its old and new strings are identical and its root is `scripts/` | a no-op; the tree was already clean (A24 passes) | fixed at v0.4.0 (OI28) |
| E32 | register row WAVE7 | tail run said to cover $N=70\text{--}90$ | committed output covers $70\text{--}92$ | handoff (OI30) |
| E33 | `grok-dossier/lean-ci/proofs/GrokU.lean:51` | `GrokU.feasible` restricted pair-lifted `ap2Val` inequalities to intra-AP pairs $\{u,v\}\subseteq\{a,b,c\}$ rather than all pairs $u<v<N$, forcing `GrokU.U N ≥ 4N/7` for all $N$ (so `U(17)<17/2` fails for `GrokU.U`) | kernel-proved barrier (`grokU_four_sevenths_barrier`) and repaired full LP `GrokU.UFull` with sound dual verifier, live `UFull 10 ≤ 137/27 < 40/7 ≤ U 10`, Fekete limit, and block induction in `GrokThm513.lean` | **fixed** at v0.9.0 (OP34) |
| E34 | `lean/SA2DualSoundness.lean` (`SA2Feasible`) | `SA2Feasible` omitted degree-3 pair-lifted `ap2` inequalities, admitting `(D=7, y1=4, y2=2, y3=0)` for every $N$ so `CertifiedSA2Blocks SA2Upper → False` (zero-Mathlib analogue of E33) | 5-kernel proved and repaired via `SAHierarchyBlindness.SA2FullFeasible` (exact symmetric round-2 optimum `6/13`, zero `Classical.choice`) alongside `SheraliAdamsBarrier.lean` | **fixed** at v0.14.0 (`NW12F1`) |

## Errata to edition 2.0 of this paper

| id | where | error | correction in 2.1 |
|---|---|---|---|
| P-1 | claims ledger row 16 | tagged "C (three counters)" and "71–86 new", although rows 76–86 then had one implementation and no priority search beyond A334187 | two independent counters for 70–86 (Grok C, Neon OpenMP; 17 of 17 rows agree), one for 87–92; "priority unverified" |
| P-2 | Table 5, per-site column, $N=17,18,19,24,25$ | decimals of upper bounds rounded to nearest, so five printed values were slightly *below* the certified bound (same class as E24) | rounded upward; caption states the rule |
| P-3 | §9, box jobs | $N=85$ reported as not done | done; passes (Table 6) |

## Errata to edition 2.1 of this paper

| id | where | error | correction in 3.0 |
|---|---|---|---|
| P-4 | §12, data availability | license stated as MIT with a README disagreement (OI25) | the owner relicensed the repository to Apache-2.0 at v0.4.0 (`LICENSE`, `NOTICE`); OEIS data stay CC BY-SA 4.0 |
| P-5 | E16 | cited "Grok ledger RV05", an id that collides with Astra's FINDINGS row RV05 (OI16) | the Grok ledger ids are now GL01–GL06; E16 cites GL05 |
| P-6 | E30, E31 | listed as handoffs | fixed at v0.4.0 in the repository-wide tooling (`scripts/audit_build_standard.py`, `scripts/redact_akia_literal.py`); see [P5, §3] |
| P-7 | Thm 5.13, abstract, ledger row 11 | limit bound from $N=25$, $<0.47478931$, and "a direct $N=26$ certificate was still being computed" | not an error but an update: the $N=26$ certificate gives $\lim U(N)/N\le0.47450945$ |

## Updates in the audited printing of edition 3.2 (1 December 2026)

| id | where | before | after |
|---|---|---|---|
| U-1 | abstract; Table A; new Table B; §11 K3 | the lower-bound frontier ended at 555tery's $2.219010$ | adds the Elsholtz–Roth preprint (arXiv:2611.40206v1, 30 Nov 2026, label `reported`): base-2 constant $<2.60685$, natural-log constant $<2.17035$; the older constants are kept as history; the conversion $C_2\mapsto C_2\sqrt{\log 2}$ is checked by `papers/suite/tools/check_constants.py` |
| U-2 | Thm 5.13, proof | "$U(N)<N/2$ for $N=17,\dots,26$: $N=16$–$19$ by Neon" | Neon's certificates separate $N=17$–$19$; its $N=16$ certificate gives $U(16)\le8.000009$, consistent with $U(16)\ge8$ (error, fixed) |
| U-3 | Thm 5.5, proof | "Behrend–EHPS gives $r_3(D)/D\ge\exp(-C\sqrt{\log D})$" | names the hypothesis: Behrend gives it for large $D$ and every $C>2\sqrt{2\log2}$ |
| U-4 | Prop. 5.8 | The reciprocal threshold $\lceil\log_2m\rceil>1/\theta$ lacked the hypothesis $\theta>0$. | The comparison uses $1/\lceil\log_2m\rceil<\theta$ with $c>0$ and eventually positive $L$. For $\theta=-1$, $c=L=1$, $m=3$, the old threshold holds and $r_3(N)/r_3(N)=1$. Disjoint triples give $r_3(N)\le N-\lfloor N/3\rfloor\le3N/4$ for $N\ge8$, so the upper-bound hypothesis holds when $\log N\ge4$, since $e^{-1/\log N}\ge1-1/\log N\ge3/4$. |

## Updates in edition 3.3 (2 December 2026, atlas v0.9.0)

| id | where | before | after |
|---|---|---|---|
| U-5 | Prop. 5.8, Prop. 5.16 | Prop. 5.8 was statement-only and Prop. 5.16 was kernel-checked only for $k\le5$ | `GrokProp58.lean` proves general Prop. 5.8 (plus Raghavan $m\ge65$, Bloom–Sisask $m\ge513$, Kelley–Meka $m\ge4097$) and `GrokProp516.lean` unconditionally proves `Stmt_Prop5_16` against `FV142B.maxCard` for all $k\ge3$, $1\le N\le2k$ |
| U-6 | Thm 5.13, E33 | `GrokU.lean:51` restricted `ap2Val` to intra-AP pairs and no Lean dual verifier existed | `GrokThm513.lean` kernel-proves the $4N/7$ barrier on `GrokU.U`, defines `GrokU.UFull`, proves the general sound rational dual verifier (`UFull_le_of_dualCert`), kernel-checks `sa_N10.json` ($U_{\text{full}}(10)\le137/27<40/7\le U(10)$), and proves the Fekete limit and block-cover induction for all $N\ge17$ |
| U-7 | Prop. 5.21, Tab. 7, OI07 | $\mathbb{Z}_{64}$ unfinished (`≥ 24`, time limit); only 5 of 11 abelian order-64 groups listed | Complete 11/11 abelian order-64 census closes $\mathbb{Z}_{64}=24$ (`lab/z64_control/`, C++20 parity split + 78 $\mathrm{AGL}(1,\mathbb{Z}_{32})$ RUP proofs); `lean/Order64Abelian.lean` proves general $\mathbb{Z}_2$-doubling, 5 exact order-64 equalities, and all 12 witnesses |
| U-8 | Prop. 5.22, Tab. 8 | Maker–Breaker 3-AP thresholds were solver-only for $N\le13$ | `lean/MakerBreaker3AP.lean` kernel-proves `maker_first_iff` ($5\le N$), `breaker_first_iff` ($10\le N$), determinacy, monotonicity, and `encyclopedia_12_refuted` for all $N\in\mathbb{N}$ (`[propext, Quot.sound]`, zero `Classical.choice`) |
| U-9 | [P2, §4], `lab/sat/` | `lab/sat/` had a basic DPLL script without proof logging | Adds pure-stdlib CDCL+RUP solver (`lab/sat/cdcl_rup.py`), independent 147-line RUP/DRAT verifier (`lab/sat/verify_rup.py`), 23 certified Erdős #142 receipts (`receipts.jsonl`), and 20 positive/cross-solver/tamper tests (`test_rup_verifier.py`) |

## Updates in editions 3.4–3.5 (2 December 2026, atlas v0.10.0–v0.12.0)

| id | where | before | after |
|---|---|---|---|
| U-10 | Lem. 5.2, Thm 5.10, Thm 5.11, Prop. 5.16, finite $r_k$ | Lemma 5.2 open in `COVERAGE.md`; Thm 5.10/5.11 external only; finite Lean $r_k$ small | Zero-Mathlib Lean 4.35.0 (`leanchecker`-verified) closes the final `open` coverage row (`StrictPrefixReduction`, `SheraliAdams1Certs`, `PSDSeparation`, `OppositeRegime`, `SA2DualSoundness`), extends default-CI tables to $r_3(0\text{--}48)$ (`MaxCardBitFast48`, $\le 2.59$ GiB), $r_4(0\text{--}30)$, $r_5(0\text{--}28)$, $r_6(0\text{--}29)$ (`MaxCardHigherK`), and adds `LratSoundness` ($W(2;3)\le 9$), `RothEscape`, and 110 Verified-LRAT SAT proofs (`neon4-dossier/sat/`) |
| U-11 | Prop. 5.21, Tab. 7, `lean/LeanLRAT.lean` | 5 of 11 order-64 abelian optima kernel-checked in Lean; no $O(1)$-bitmask LRAT kernel verifier | `lean/LeanLRAT.lean` + `lean/Order64LRAT.lean` + `lab/sat/lrat_bridge.py` kernel-verify 22 interval equalities ($r_3(14,20)$, $r_4(10\text{--}20)$, $r_5(12\text{--}20)$) and upgrade order-64 abelian optima to **7 of 11 exact groups** (`exact_Z2xZ4xZ8`, `exact_Z2xZ32`) plus `upper_Z64_26` ($\mathbb{Z}_{64}\in[24,26]$) |
| U-12 | Prop. 5.14, `lean/Lasserre2Cert.lean` | `P5.14` marked `not formalizable now` in `COVERAGE.md` | `lean/Lasserre2Cert.lean` (zero Mathlib) derives $\lvert \mu(S)\rvert\le D$ unconditionally, proves `check.py` algebraic soundness, live kernel-checks $L_2(8)<60/13=\mathrm{SA}_1^+(8)$ and $L_2(10)<137/27=U(10)<\mathrm{SA}_1^+(10)$, and proves $L_2(N)<N/2$ for all $N\ge17$ from the $N=17,19,23$ certificates, upgrading `P5.14` to `partial` |
| U-13 | E10, Prop. 5.15, Thm 5.17, E21, Prop. 5.7 | `E10` marked `not formalizable now`; P5.15, T5.17/E21, and P5.7 incomplete in Lean | Mathlib Lean 4.33.1 wave suite expands to 33 files in 5 waves (`GrokConstants` closes `E10`, `BehrendRounding` & `GrokProp515` close `P5.15`, `GrokThm517` & `GrokSaturation` close `T5.17` & `E21`, `GrokProp57` proves cyclic `P5.7` transfer); independently in zero-Mathlib Lean 4.35.0, `StrictPrefixCertEngine`, `RothEscapeD13`, and `RothEscapeD12` close `P5.7` unconditionally (`proved`) and kernel-certify the full Raff–Zeilberger ladder $\beta_3(1\text{--}18)$, `Order64AbelianExt` provides a second independent kernel route for 7/11 order-64 groups, and `SaturationAsymptotics` provides zero-Mathlib `T5.17`/`E21`; coverage reaches **22 proved, 6 decide, 9 partial, 1 statement, 0 open, 1 not formalizable now (`E13`), 2 not formalizable** |
| U-14 | §2, [P2, §4], `lab/sat/`, `docs/TERMINOLOGY.md` | Sanders 2011 / Bloom 2016 exponent note abbreviated; no differential SAT cross-verifier | MiniMax/MCode audited Sanders 2011 / Bloom 2016 (`B006R`, `B051`, `MC40`) and added `docs/TERMINOLOGY.md`; `lab/sat/test_cross_verifier.py` differentially cross-checks `verify_rup.py` vs `drup.py` across all 23 receipts, 5 CaDiCaL proofs, and 4 tamper controls |

## Updates in edition 4.0 (2 December 2026, atlas v0.14.0)

| id | where | before | after |
|---|---|---|---|
| U-15 | Thm 5.6, Tab. 1–2, Q2–Q4 | $\beta_3$ exact through $D=51$ ($14/65\le\beta_3(52)\le11/48$), $\beta_4$ exact through $D=26$ ($2/5\le\beta_4(27\text{--}34)\le11/27$), $\beta_5(25\text{--}26)\in[5/9,5/8]$, $\beta_6$ tabulated through $D=4$ | Exact closures $\beta_3(52\text{--}64)=14/65$ (sharp intercept 466; `lab/cutoff52-64/`, `Cutoff52Plateau`), $\beta_4(27\text{--}34)=2/5$ (sharp intercept 32; `lab/cutoff27-34/`, `Cutoff27Plateau` + `ReplayBlocks27`), tightened $5/9\le\beta_5(25\text{--}26)\le 3/5$ (sharp intercept 38, zero checkpoints; `lab/cutoff5-25/`, `Cutoff5_25`), and exact $\beta_6(5\text{--}10)$ plus $13/20\le\beta_6(11)\le 15/23$ (five Roth escapes; `lab/zig_dflow_frontier/`, `GeneralCompression`, `HigherCutoffsFrontier`) — **98 additional exact entries** beyond Raff–Zeilberger 2009 |
| U-16 | Prop. 5.21, Tab. 7, Q13 | $42\le\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))\le44$ open; 7/11 order-64 abelian optima kernel-checked in Lean | Self-contained exact closure $\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$ (`HeisenbergH5` 155-plane $+606>0$ double counting + 128.98B-node Rust / dual Go exhaustion); universal exponent-4 bound $2\lvert S\rvert\le\lvert G\rvert+\lvert G[2]\rvert$ closes order-64 group **#8/11** $(\mathbb{Z}/4)^3=36$ in zero search (`Exponent4GroupBound`) and extends to the infinite-dimensional sharp phase transition $\alpha_4((\mathbb{Z}/4)^n)\le 2^{n-1}(2^n+1)$ with equality iff $n\in\{1,2,3\}$ (`Z4RankObstruction`, order-256 $120\le\alpha_4((\mathbb{Z}/4)^4)\le 135$) |
| U-17 | Thm 5.13, Tab. 4, Q6–Q7, E34 | Linear Sherali–Adams half of Q7 open; $\lim U(N)/N$ had upper bound $0.47450945$ only; zero-Mathlib `SA2Feasible` unaudited | 5-kernel `SheraliAdamsBarrier` proves $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$ for all $t\ge1$ and $U_{\text{full}}(N)\ge 6N/13$ (narrowing Q6 to $[6/13,\,123372457/260000000]$, settling the linear SA half of Q7 while Lasserre/SDP Q7 remains open); `SAHierarchyBlindness` proves erratum `E34` in `SA2DualSoundness.SA2Feasible`, repairs `SA2FullFeasible` (exact symmetric `6/13`), and gives an independent `kSubsets` hypergeometric Q7 proof |
| U-18 | Tab. 3, Q12, `lean/` | Default-CI exact $r_3$ table reached $N=48$; $r_3(212)$ had HiGHS MILP only | Default-CI zero-Mathlib Lean table extends to **$r_3(0\text{--}49)$** (`GrokMaxCardBitFast49.lean`, $r_3(49)=16$); `grok-dossier/lab/r3_212/cnc-20261202/` records the undecided 128-cube cube-and-conquer SAT attempt (0/128 cubes solved on target 44) |
| U-19 | Verification & Build Standard | Single-kernel `leanchecker` audit; Build Standard 69 items | Five-kernel / six-run Lean 4.35.0 audit (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) with live negative tamper controls (`docs/results/six_kernel_audit_v014.txt`, `lab/zig_dflow_frontier/six_kernel_chain_audit.txt`); Build Standard v1.2.0 at `70/70 (100%)` |

## Updates in editions 4.1–5.0 (2 December 2026, atlas v0.15.0–v0.16.0)

| id | where | before | after |
|---|---|---|---|
| U-20 | Thm 5.6, Tab. 1, Q2–Q3 | $\beta_3$ exact through $D=64$ ($98$ additional exact entries) | Tri-verified ASM/Rust/Zig + Lean closures $\beta_3(65\text{--}68)=14/69$ (intercept $530$, `Cutoff65Plateau`) and $\beta_3(69\text{--}84)=1/5$ (intercept $39$, `Cutoff69Plateau`), reaching **$D=84$** (**$118$ additional exact entries** beyond Raff–Zeilberger 2009; next open $D=85$) |
| U-21 | Thm 5.13, Tab. 4, Q6–Q7 | `T5.13` marked `partial`; Q6 upper $0.47450945$ ($N=26$) | Two independent unconditional zero-Mathlib Lean 4.35.0 proofs of Theorem 5.13 (`SA2CertsKernel` oct-trie + $N=40$ `0.471702065`, and `SA2FullCerts` binary-trie, upgrading `T5.13` to **`proved`**: `23 proved, 6 decide, 8 partial`); 5-kernel TI-dual $W=36$ record narrows Q6 to **$[6/13,\,1137/2423]$** ($\approx 0.469253$, width $0.007715$, `SheraliAdamsHierarchyBarrier`) |
| U-22 | Prop. 5.22, Tab. 8, Q14 | $k=3$ thresholds ($5/10$) only; $k=5$ partial $N\le 23$ | Complete all-$N$ Lean proof for $k=4$ (`13/17` + constructive Erdős–Selfridge 1973 in `MakerBreaker4AP`); **exact $k=5$ Maker-first threshold $M_{\mathrm{MF}}(5)=28$** (`MakerBreaker5APFinal` proves $\forall N\ge 28$ via 10,202 BST states + 52,285 inline forks; dual C++20/Rust proves $N\le 27$) and **$31\le M_{\mathrm{BF}}(5)\le 37$** (`lab/neon_frontier_chain/`) |
| U-23 | Tab. 2, Tab. 6, Q9, OI24, Q13 | `OI24` partly fixed ($N=87\text{--}92$ single implementation); $k=6$ cyclic ceiling at $D\ge 8$ open | Triple-verified $N=87\text{--}100$ (closing `OI24`) + quadruple-corroborated **new top-coefficient log-concavity failure at $N=104$** ($r_3(104)=28$, $268^2=71{,}824<76{,}618$, $\rho=0.937430$); constructive Lean all-period ceiling $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3$ (`RothEscapeCascade`, `[propext, Quot.sound]`), `K6RothEscape` ($5/7$ ceiling), `CutoffFrontierExt` (minimal period $\ge 412$), and sharper $+660>186$ `H5AffineCap` |
| U-24 | Verification & Build Standard | Build Standard `70/70` (`B29`–`B31` n/a) | Pre-registered 4-arm QRNG ablation (`lab/qrng_ablation/`, honest null $p_{\text{holm}}\ge 0.198$) closes `B29`–`B31`, lifting Build Standard v1.2.0 to **`73/73 (100.0%)`**; 6-kernel Lean audit verified across all new modules (`lab/neon_frontier_chain/results/six_kernel_audit.json`, `lab/sa_hierarchy/six_kernel_audit_receipt.txt`) |

## Updates in edition 5.1 (2 December 2026, atlas v0.17.0)

| id | where | before | after |
|---|---|---|---|
| U-25 | Thm 5.13, Tab. 4, Q6–Q7 | Q6 corridor stood at $[6/13, 1137/2423]$ (width $0.007715$); $\mathrm{SA}_1(H_k)$ exact limit proved at $k=3$ | Zero-Mathlib `lean/SA2ExactLimit.lean` closes Q6 to **exact zero gap** $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ via 2D multiplicative Følner averaging ($2^a 3^b$); `lean/SAHierarchyExact.lean` proves exact $\mathrm{SA}_1(H_k(N))/N\to (k-1)^2/(k^2-k+1)$ and sharp round-$r$ lower bounds for all $k\ge 3, r\ge 1$ (`NW15B1`/`NW15F1`) |
| U-26 | Thm 5.17, Q10 | Saturation $s_k(N)$ lacked a formal $k\ge 4$ energy-separation lower bound | Zero-Mathlib `lean/SaturationEnergyGap.lean` proves $(N-\lvert A\rvert)^2\le k^2\lvert A\rvert\max(E_{1,1}(A), E_{2,1}(A))$ for all inclusion-maximal $k$-AP-free sets, separating $k\ge 4$ structurally from $s_3(N)=\Theta(\sqrt{N})$ (`NW15B2`/`NW15F2`) |
| U-27 | Prop. 5.21, §6 | Order-16 non-abelian census and extraspecial 2-group escape unformalized in Lean | `lean/Extraspecial3APEscape.lean` proves $\alpha_3(E_d^\pm)\ge \lvert G\rvert/2$ for all $d\ge 1$ and the $k=3$ vs $k=4$ sign-flip; `lean/NonAbelianOrder16Atlas.lean` formalizes all 14 groups of order 16 (`NW15B3`/`NW15F3`) |
| U-28 | Prop. 5.22, Q14, `lean/` | Single Lean formalization of 4-AP Maker–Breaker; `fig_beta3` plotted to $D=38$ | Independent second Lean proof of general $k$-AP Erdős–Selfridge (`ErdosSelfridgeKAP`, `[propext, Quot.sound]`) and all-$N$ 4-AP Maker–Breaker (`MakerBreakerKAPMaster` + 6 shards, `NW15B4`/`NW15F4`); `fig_beta3` extended to exact $D\le 84$; `105` default Lean targets (`308` audited theorems, `0` forbidden axioms) |

## Updates in edition 5.2 (2 December 2026, atlas v0.17.1)

| id | where | before | after |
|---|---|---|---|
| U-29 | Tab. 4, §11 (`Q6`/`Q10`), P3, P5, `ATLAS_ABSTRACT.md`, `FRONTIER-ADDENDUM.md`, `site/` | Several tables, abstracts, and site cards still quoted the pre-`v0.17.0` `Q6` corridor $[6/13, 1137/2423]$ or `v0.15.0`/`v0.16.0` headers | Synchronized every paper, abstract, front door, and live site page to exact zero-gap `Q6 = 6/13` (`SA2ExactLimit`), exact all-$k$ `SA_1` (`SAHierarchyExact`), `Q10` `SaturationEnergyGap`, `Extraspecial3APEscape`/`NonAbelianOrder16Atlas`, and dual `ErdosSelfridgeKAP`/`MakerBreakerKAPMaster` |
| U-30 | `coverage.tsv`, `inventory.py`, `suite_data.py`, P1 §9, `INDEX.md`, `docs/index.md` | `T5.6` misstated $11/18$ as tighter than $3/5$ and omitted `RothEscapeCascade`/`GrokBeta3Upper`; `C5.4S` stopped at $r_3(48)$; `P5.21` omitted `H5AffineCap`; `inventory.py` stopped at 21 rows; `suite_data.py` `NS_HINT` omitted Wave 11–14 namespaces; P1 §9 listed `8 files compile`; `INDEX.md` listed `v0.1.0` | Fixed `T5.6` wording & added `RothEscapeCascade`/`GrokBeta3Upper` (compact P2 p. 8, 0 overflow); synced `C5.4S` to $r_3(0\text{--}49)$ (`GrokMaxCardBitFast49`) and `P5.21` to `H5AffineCap`; expanded `inventory.py` to **28 verified rows** (incl. `SA2_EXACT_6_13`); wired all Wave 11–15 Lean modules into P4 `fig_claim_evidence`; updated P1 §9 (`33 files across 5 dependency waves`), `INDEX.md`, `ROADMAP.md`, `PROGRAMS.md`, and `docs/index.md` |

## Updates in edition 5.3 (2 December 2026, atlas v0.17.2)

| id | where | before | after |
|---|---|---|---|
| U-31 | `README.md`, `AGENTS.md`, `ATLAS.md`, `white-paper/INDEX.md`, `INDEX.md:102`, `FRONTIER-ADDENDUM.md`, P1 abstract/ledger/Thm 5.13/Thm 5.17/Prop. 5.21–5.22/§7/§10, P2 §4/§6, `HARDENING_LOG.md` | Thirteen prominent front-door, P1, P2, and white-paper passages still quoted the superseded `[6/13, 1137/2423]` corridor or `INDEX.md` `0.15.0` and omitted `SA2ExactLimit`, `SAHierarchyExact`, `SaturationEnergyGap`, `Extraspecial3APEscape`, `NonAbelianOrder16Atlas`, `ErdosSelfridgeKAP`, and `MakerBreakerKAPMaster` | Eliminated every remaining pre-`v0.17.0` bracket and stale version string across all front doors, P1–P5 sources, P2 falsification/command tables, and the 10-format `white-paper/` pack (`scripts/build_white_paper.py`), and logged the live independent `leanchecker` + `#print axioms` audit of all 15 `v0.17` Lean modules in `HARDENING_LOG.md` (`H17`) |

## Updates in edition 6.0 (2 December 2026, atlas v0.18.0)

| id | where | before | after |
|---|---|---|---|
| U-32 | Thm 5.13, Tab. 4, Q6–Q7 | Single Lean proof of exact Q6 (`SA2ExactLimit`); $\mathrm{SA}_2(H_k)$ limits for $k=4,5$ and strict $\mathrm{SA}_3<\mathrm{SA}_2$ separation unproved | Independent 5-kernel `SA2ExactSixThirteenths.lean` ($2^a 9^b$ grid + `sa3_all_rounds_quadratic_ladder`, `lab/sa2_exact_limit/`) gives a second unconditional Lean proof of exact $\lim U_{\mathrm{full}}(N)/N=6/13$; `RookFolnerSA.lean` proves exact $\mathrm{SA}_2(H_4)/N\to 21/34$, exact $\mathrm{SA}_2(H_5)/N\to 52/73$, and strict $8/21\le\mathrm{SA}_3(H_3)/N\le 8/19<6/13$ (`NW18B1`/`NW18F1`) |
| U-33 | Prop. 5.14, Tab. 4, Tab. 8, Q7–Q8 | No Lean proof of strict $L_3^+<L_2^+$ separation, all-$N$ $L_2(H_3(N))$ lower bound, or cyclic prime gap | `Lasserre3CyclicSOS.lean` (6 modules, `lab/lasserre3_agl/`) kernel-proves $4\le L_3^+(\mathbb{Z}_{13})\le 40001/10000<40859/10000\le L_2^+(\mathbb{Z}_{13})$ (Safe Rust `i128` to $p=23,29$); standalone 18-module 5-kernel `lab/neon_spectral_sos/` proves all-$N$ $L_2(H_3(N))\ge N^{2/3}/2$ ($\forall N\ge1000$), cyclic $L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)$ ($p=5\text{--}37$), first prime gap at $p=41$, interval $L_2<0.400$, and 0-axiom 3-AP Avoider–Enforcer parity paradox (`NW18B2`, `NW18B5`) |
| U-34 | Thm 5.17, Q10 | Base-5 saturation only for $k=4$; no sub-$N^{4/5}$ saturation bound for $k=5$ | 5-kernel `PrimeBaseSaturation.lean` (`lab/prime_base_saturation/`) proves $s_k((k+1)^t)\le(k-1)^t$, constructive sub-$N^{4/5}$ $s_5(43^t)\le 20^t\approx N^{0.796483}$ ($20^5=3{,}200{,}000<3{,}418{,}801=43^4$, `[propext, Quot.sound]`), and negative control at base $6$ (`NW18B3`/`NW18F3`) |
| U-35 | Prop. 5.21, Tab. 7, Q13 | 8 of 11 order-64 abelian optima kernel-proved in Lean; no infinite $D_{2n}/Q_{4n}$ or order-32 non-abelian Lean atlas | `Order64AbelianComplete.lean` + 8 shards (`12/12` `leanchecker` DAG) + **345/345 CaDiCaL pure-RUP LRAT proofs** (`lab/order64_lrat/`, 464,086 adds / 0 RAT) close **all 11/11 order-64 abelian groups in Lean** ($\mathbb{Z}_{64}=24$, $(\mathbb{Z}/8)^2=28$, $\mathbb{Z}_4\times\mathbb{Z}_{16}=26$); `NonAbelianInfiniteAP4.lean` ($D_{2n}, Q_{4n}$) and `NonAbelianOrder32Splitting.lean` + Zig 0.17.0 (`lab/nonabelian_atlas/`) prove the complete 51-group order-32 non-abelian atlas ($Q_{32}=8<9$, $2.0\times$ quadruple split, Pauli $2_-^{1+4}=18<20$; `NW18B4`, `NW18B6`) |
| U-36 | `lakefile.toml`, `inventory.py`, `BOUND_ZOO.csv`, `FINDINGS.tsv`, `site/`, `HARDENING_LOG.md` | 105 default Lean targets, 28 cert inventory rows, 169 bounds, 652 findings | Upgraded to **116 default Lean 4.35.0 targets** (**274** `.lean` files across 4 Lake projects, **5,112** proved-tier theorems, 0 sorry/axiom/admit/`native_decide`), **33 verified cert inventory rows**, **175 bounds**, **658 findings**, logged `H18`, and synchronized all five papers (Edition 6.0), 10-format A24 academic pack, and live site |


## Updates in edition 7.0 (2 December 2026, atlas v0.19.0)

| # | Where | Before | After (edition 7.0, v0.19.0) |
|---|---|---|---|
| U-37 | Prop. 5.21, Tab. 7, `coverage.tsv` | $H_4 = 32$ upper bound listed as computer-assisted only; Order-64 Commutator Rigidity Staircase and $Q_8 \times Q_8$ decoupling control not unified on `origin/main` | Unified `Order64CommutatorStaircase.lean` (`36,36,36,34,32`) closing $H_4 = 32$ and $\mathrm{Twist}_2 = 34$ in zero-Mathlib Lean 4.35.0 via 112,319-step Binary-Totalizer Lean LRAT (5 kernels) + $\alpha_4(Q_8 \times Q_8) = 28 < 32$ (`O64B1`–`O64B2`, `O64F1`–`O64F3`). |
| U-38 | Prop. 5.22, Tab. 8, Thm 5.17, `Q10`/`Q14` | Avoider–Enforcer covered only $k=3$ parity paradox; 4-AP saturation lacked exact LeanLRAT census $s_4(1\text{--}22)$ and Zig $s_4(1\text{--}46)$ | Unified 5-kernel `AvoiderEnforcerOscillation.lean` (all-$N,k$ Step-2 parity monotonicity, all-$N$ $k=3$, quadruple $k=4$ oscillation `10..15` AF) and `SaturationK4Exact.lean` ($N\le\lvert S\rvert^2$ vs $2N\le 3\lvert S\rvert^2-\lvert S\rvert$, LeanLRAT $s_4(1\text{--}22)$, Zig $s_4(1\text{--}46)$ + 30/30 LRAT; `FPB1`–`FPB4`, `FPF1`–`FPF5`). |
| U-39 | `docs/TERMINOLOGY.md`, `docs/CHECKLIST_AUDIT.md`, `suite_data.py`, `README.md`, `repo.yaml` | `fig_beta3` title still printed `v0.17.0 Edition 5.1`; `inventory.py` had 33 rows; `A05` demo media was `partial`; Build Standard + Playbook dual audit and full symbol/constant/algorithm register were scattered | Dynamic `v{{version}}` title in `fig_beta3`; `36` verified inventory rows; `A05` upgraded to `done` with reproducible README figures + Playbook §8.4 5-second Lean axiom block (`411+43` axioms); unified `126` default Lean targets (`313` proved files, `5,619` thms, `0` sorries); `docs/TERMINOLOGY.md` & `docs/CHECKLIST_AUDIT.md` published. |

## Updates in edition 7.1 (2 December 2026, atlas v0.19.1)

| # | Where | Before | After (edition 7.1, v0.19.1) |
|---|---|---|---|
| U-40 | `docs/BUILD_STANDARD_*`, `repo-checklist/CHECKLIST.tsv`, `papers/suite/common/{notation.md,widths.lua}`, `papers/suite/p1/src/{05_thm,08_errata}.md`, `README.md`, `INDEX.md`, `LIMITATIONS.md`, `docs/NOTATION.md`, `docs/research/SCIENTIFIC_REVIEW.md`, `scripts/{make_standard_docs,make_social_preview}.py` | Build Standard reports frozen at `VERSION 0.15.0` (`audit_build_standard.py --check` failed); Tectonic `Overfull \hbox` warnings in P1/P2/P5; duplicate `U-36` update ID; stale `Q6` open wording in `SCIENTIFIC_REVIEW.md:86` and stale `(3,52),(4,22),(5,25)` wording in `README.md:157`; missing Edition 6.0–7.0 symbols in `notation.md`/`docs/NOTATION.md`; ASCII `Erdos`/`Csajbok`/`Kiral` titles | Refreshed Build Standard v1.2.0 compliance reports to `VERSION 0.19.1` (`--check` exit 0, including `A05` pass), eliminated all Tectonic `Overfull \hbox` warnings across P1–P5 (`0` overfull boxes), restored strict ID uniqueness (`U-37`–`U-40`), expanded canonical series notation & front doors, fixed all diacritics and social-preview typography, and rebuilt Edition 7.1 P1–P5 PDFs, A24 10-format academic pack, live site, and sealed SHA-256 manifests (`H19`). |
| U-41 | `docs/{CHECKLIST_AUDIT,PLAYBOOK_V13_COMPLIANCE,glossary,SYSTEM_DESIGN,index}.md`, P1 §§1,3,9,11, P2 §3, P3 §§1,3,4, P5 §§1,5 | Wrong register extensions (`BOUND_ZOO.tsv`/`ZONES.tsv`/`PORTALS.tsv`) in P3; corrupted tab escape in `CHECKLIST_AUDIT.md:40`; stale `69 items`/`50 unit tests`/`40 audited`/`8 quarantined`/`E01–E32`/`signed tags`/`blocking workflow` (R1 conflict), stale `G3`, `edition 6.0` & `116 targets` in P1 §9, Playbook §5.6 `"breakthroughs"` & `..` in P1 LaTeX math, and stale `glossary.md`/`SYSTEM_DESIGN.md` | Fixed all P3 register paths (`.csv`), fixed `CHECKLIST_AUDIT.md:40` `$\to$` and added 43-item `docs/PLAYBOOK_V13_COMPLIANCE.md`, aligned P1/P2/P3/P5 and `SYSTEM_DESIGN.md` to Build Standard R1/R3 & Edition 7.1 (`126` targets, `313` proved files, `5,619` thms, `U-1`–`U-41`), updated `docs/glossary.md`, replaced `"breakthroughs"` and `..` in P1 LaTeX math with AMS notation, and rebuilt Edition 7.1 P1–P5, 10-format pack, site, and manifests. |

## Updates in edition 7.2 (2 December 2026, atlas v0.19.2)

| # | Where | Before | After (edition 7.2, v0.19.2) |
|---|---|---|---|
| U-42 | `papers/suite/data/lc_table.json`, `papers/suite/p4/src/04_charts.md`, `papers/suite/tools/suite_data.py`, `site/{build_site,dossier,synthesis}.py`, `papers/suite/p1/src/{05_thm,06_records,07_novelty,08_errata,10_attr,12_statements}.md`, `llms.txt`, `docs/{index,verification,GROK_COMPLIANCE_REPORT,run-log,research/ATLAS_ABSTRACT}.md`, `REPLICATION.md`, `FORMALIZATION.md`, `PROGRAMS.md`, `repo.yaml` | P4 `lc_table.json` stopped at $N=92$ (single implementation) and captions froze at $D\le 38$ and $58\le N\le 92$; `site/` still reported `116` default targets (`5,112` theorems) and $E_{1,2}$; `p1/src/12_statements.md` still stated `edition 6.0`; `llms.txt` (`v0.1.0`) and `docs/verification.md` (`v0.4.0`) were stale; `docs/index.md` still linked `"Chained breakthroughs monograph"`; `REPLICATION.md` remained in `lint_baseline.json`; `repo.yaml` marked `B42` `partial` | Expanded `lc_table.json` to all **44 triple-verified rows** ($58\le N\le 100$ plus $N=104$ `FAIL_TOP`, $\rho=0.937430$) with live $D\le 84$ / $N\le 104$ P4 charts; updated `site/` to **`126` default targets (`313` proved files, `5,619` proved theorems, `411+43` audited axioms)** and $E_{2,1}$; updated P1 §5 (Thm 5.17, Prop. 5.21, Prop. 5.22) & §12, `llms.txt`, `docs/verification.md`, `docs/index.md`, and `REPLICATION.md` (removed from `lint_baseline.json`); upgraded `repo.yaml` `B42` to `done`; refreshed Build Standard (`audit_build_standard.py --check` exit `0`) and rebuilt Edition 7.2 P1–P5 (`0` Overfull `\hbox`), 10-format A24 pack, HTML site, and sealed SHA-256 manifests (`H20`). |

E25 is recorded because the playbook's red-team table lists hallucinated references as an error class; the only defense was mechanical resolution of every identifier (References).

## Updates in edition 7.3 (3 December 2026, atlas v0.19.3)

| # | Where | Before | After (edition 7.3, v0.19.3) |
|---|---|---|---|
| U-43 | `lab/affine_folner_suite/` (`lab/affine_folner_suite/certs/order64/manifest.json`, `lab/affine_folner_suite/verification_manifest.json`, `lab/affine_folner_suite/test_suite.py`, `lab/affine_folner_suite/rust_verifier/src/main.rs`) | After v0.19.0 compressed `z32_anti_ge12.lrat` (`8.67 MiB`) to `z32_anti_ge12.lrat.xz` (`1.95 MiB`), `test_order64_lrat_manifest` and Safe Rust verifier Track 4 failed looking for the uncompressed `.lrat` path | Updated both manifests (preserving compressed and uncompressed SHA-256 digests across all 60 files), updated `test_suite.py` (`6/6` tests passing), and added transparent `.lrat.xz` decompression in `lab/affine_folner_suite/rust_verifier/src/main.rs` (`5/5` tracks + `5/5` negative tamper controls passing across 76,090 LRAT steps) |
| U-44 | `README.md`, `site/build_site.py` | `README.md` summarized `#print axioms` counts without verbatim Lean 4.35.0 output lines (Playbook v1.3 §8 Item 4); `site/papers.html` linked only 3 of the 7 standalone AMS-LaTeX specialist monographs | Embedded verbatim Lean 4.35.0 `#print axioms` output for 15 Edition 7.0–7.3 headline theorems directly in `README.md` and linked all 7 standalone AMS-LaTeX monographs on `site/papers.html` |
| U-45 | `papers/suite/{common,p1..p5/src}/*.md`, `docs/TERMINOLOGY.md`, `FORMALIZATION.md`, `ATLAS.md`, `ROADMAP.md`, `INDEX.md`, `scripts/make_social_preview.py` | 129 unbraced `\mathbb X` tokens, 33 remaining UK spelling holdovers, and one Halmos bare-symbol sentence start (`$U(1)\le1$ follows`) remained in suite sources | Braced all 129 `\mathbb{X}` tokens, standardized all 33 UK spellings to US academic English, repaired the Halmos sentence start, expanded `docs/TERMINOLOGY.md` §5, and rebuilt Edition 7.3 P1–P5 PDFs (`0` overfull boxes), 10-format A24 pack, live site, social preview, Build Standard `73` of `73` (`100%`), and sealed SHA-256 manifests (`H21`) |
