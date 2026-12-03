# Open questions, problems, risks and gaps

Everything here is kept on purpose. The playbook asks for limitations to be stated before a reader finds them. Items are grouped by kind. Each has an identifier so that later editions can mark it closed.

## Open mathematical questions

| id | question | what is known | where |
|---|---|---|---|
| Q1 | Erdős #142 itself: an asymptotic formula for $r_k(N)$ for any fixed $k\ge3$ | open. For $k=3$, $(\log N/\log\log N)^{1/6}\ll G_3(N)\ll\sqrt{\log N}$ by Raghavan's preprint (Theorem 1.4) and the Behrend construction. Existence of a limiting exponent remains open. | §2 |
| Q2 | Is $\beta_3(D)=\max_{P>D}\operatorname{cap}_3(\mathbb Z_P)/P$ for every $D\ge13$? | confirmed through **$D=84$** (including $\beta_3(52\text{--}64)=14/65$, $\beta_3(65\text{--}68)=14/69$, $\beta_3(69\text{--}84)=1/5$; fails at $D=12$, Prop. 5.7); $D\ge85$ and general proof remain open | `lab/cutoff52-64/`, `lean/Cutoff65Plateau.lean`, `lean/Cutoff69Plateau.lean` |
| Q3 | $\beta_3(52\text{--}84)$ (formerly $[14/65,\,11/48]$ at $D=52$) | **closed through $D=84$:** $\beta_3(52\text{--}64)=14/65$ (intercept 466), $\beta_3(65\text{--}68)=14/69$ (intercept 530), $\beta_3(69\text{--}84)=1/5$ (intercept 39); next open cutoff is **$D=85$** | Table 1 |
| Q4 | What are $\beta_4(D)$ for $27\le D\le34$ and $\beta_5(25\text{--}26)$? | **Q4a closed:** $\beta_4(D)=2/5$ for $27\le D\le34$, sharp intercept 32 (`lab/cutoff27-34/`, `lean/Cutoff27Plateau.lean`); next open cutoff $D=35$ (lower witness $21/55$ through $D=54$). **Q4b tightened:** $5/9\le\beta_5(25\text{--}26)\le 3/5$, sharp intercept 38, zero checkpoints (`lab/cutoff5-25/`, `lean/Cutoff5_25.lean`). | Table 2 and [P2, §4] |
| Q5 | The decay rate of $\beta_3(D)$; is $\log(1/\beta_3(D))\asymp\sqrt{\log D}$? | Thm 5.3 ties it to $r_3$; no power law (Thm 5.5); fits on finite drop points cannot separate $\sqrt{\log D}$ from $\log D$ | §5 |
| Q6 | $\lim U(N)/N$ for second-round SA | **closed to exact zero gap (`proof-checked`):** `lean/SA2ExactLimit.lean` proves $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = \inf_N U_{\mathrm{full}}(N)/N = 6/13$ unconditionally via 2D multiplicative Følner averaging ($2^a 3^b$), collapsing the `W=36` TI-dual corridor $[6/13, 1137/2423]$; `lean/SAHierarchyExact.lean` proves exact $\lim \mathrm{SA}_1(H_k(N))/N=(k-1)^2/(k^2-k+1)$ | Thm 5.13 |
| Q7 | Does any fixed level of SA or Lasserre give $o(N)$ on $H_3(N)$? | **Sherali–Adams half settled (`proof-checked`):** `lean/SheraliAdamsBarrier.lean` proves $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$ for every $t\ge1$ (and $\mathrm{SA}_1(H_k(N))\ge\frac{(k-1)^2}{k^2-k+1}N$), while 5-kernel `lean/SheraliAdamsHierarchyBarrier.lean` and `lean/SAHierarchyBlindness.lean` prove $\mathrm{SA}_t^{\mathrm{full}}(H_k(N))\ge\frac{k-1}{t+k}N$ for all $k\ge3,t\ge1,N\ge1$; the **Lasserre/SDP** fixed-level question remains open | §5 |
| Q8 | $L_2(n)$ for $n\ge18$; a rational certificate for $L_2(17)=8$ | numerical equality $9\le n\le17$; memory limit at 18 | Prop. 5.14 |
| Q9 | Does top-coefficient log-concavity fail for infinitely many $N$? Is the whole sequence $T(N,\cdot)$ log-concave away from the top? | failures at 58, 59, 63, 64, 65, 74 and newly at the jump $N=104$ ($r_3(104)=28$, $\rho=0.9374$, dual Rust+Zig); passes across $75\le N\le100$ (triple-verified through 100, closing OI24) | Table 6 |
| Q10 | $\lim s_3(N)/\sqrt N$, if it exists; the order of $s_4(N)$ | $\Theta(\sqrt N)$ for $k=3$; base-5 sandwich for $k=4$; `lean/SaturationEnergyGap.lean` proves $(N-|A|)^2\le k^2|A|\max(E_{1,1}(A), E_{2,1}(A))$ separating $k\ge 4$ structurally from $\sqrt N$; exact limit and order remain open | Thm 5.17 |
| Q11 | $r_3(N)/r_4(N)\to0$? | Published estimates yield one unidentified $j\le4096$ with zero liminf on the strength of a quantitative upper-density bound. The index $j=3$ and convergence along all lengths remain open. | Prop. 5.8, Cor. 5.9 |
| Q12 | $r_3(212)\in\{43,44\}$ | Ergezer's hard pocket; the split bound $\min_a r_3(a)+r_3(212-a)=44$ cannot decide it; a 43-site model is verified (`model-replay.json`), while the earlier 4 h SAT run and the Dec 2 128-cube cube-and-conquer run (0/128 cubes solved on target 44, `grok-dossier/lab/r3_212/cnc-20261202/`) remain undecided | [@ergezer2026] |
| Q13 | 4-AP-free sets in $H_m$ for $m>4$ and higher exponent-4 abelian powers; whether nilpotency helps | order 64 complete (8/11 abelian optima in Lean incl. zero-search $(\mathbb Z/4)^3=36$, infinite sharp dichotomy $\alpha_4((\mathbb Z/4)^n)\le 2^{n-1}(2^n+1)$ iff $n\le3$, order-256 $120\le\alpha_4((\mathbb Z/4)^4)\le135$); **$m=5$ closed self-contained:** $\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$ (`lean/HeisenbergH5.lean` + `lab/heisenberg_h5/`); $m\ge7$ and exact $\alpha_4((\mathbb Z/4)^4)$ open | Prop. 5.21 |
| Q14 | Maker–Breaker thresholds for $k\ge5$ | $k=3$ and $k=4$ exact in Lean (`5/10`, `13/17`); **$k=5$ Maker-first closed:** $M_{\mathrm{MF}}(5)=28$ exact (`MakerBreaker5APFinal.lean` proves $N\ge28$; dual C++20/Rust proves $N\le27$); **$k=5$ Breaker-first bracketed:** $31\le M_{\mathrm{BF}}(5)\le37$ (dual C++20/Rust); $k\ge6$ open | Prop. 5.22, Table 8 |
| Q15 | A non-vacuous formal statement of #142 accepted upstream | patch drafted (`neon4-dossier/upstream-proposal/`), not merged; it still uses `sorry` | Prop. 5.19–5.20 |

## Problems with the methods

* **P1. Finite data cannot touch the asymptotics.** Every exact value here concerns bounded $N$, bounded $D$ or a relaxation. Thm 5.5 shows why curve fitting cannot decide the asymptotic form. The paper's results are context for #142, not progress on it.
* **P2. Relaxations are weak by design.** First-round SA stops at $4N/7$, the PSD lift at $N/2$, and second-round SA at **exactly $6N/13$** (`SA2ExactLimit.lean`), while $r_3(N)/N\to0$. Gaps of this size are expected (Q7).
* **P3. The strict-prefix method's state count grows quickly.** Compressed-checkpoint induction closed $\beta_3(52\text{--}84)$ ($14/65, 14/69, 1/5$), $\beta_4(27\text{--}34)=2/5$, and $\beta_6(7\text{--}10)$; the next cutoffs ($D=85$ for $k=3$, $D=35$ for $k=4$, narrowing $[5/9,3/5]$ for $k=5$, and $D=11$ for $k=6$) remain open because of search cost, not a known obstruction.
* **P4. Memory.** $L_2(18)$ needed more than 11.4 GB and failed on the shared box.

## Errors, bugs and holes (open at this edition)

* **B1.** Residual errata handed off to external/archived seat files (`grok-dossier/errata_status.tsv`: 28 fixed including E33 and E34, 5 handed off, 1 not fixable); every correction is recorded in §8 and [P5, §3].
* **B2.** The source audit at this volume's build revision counts {{lean_fence.fenced_sorries}} explicit `sorry` sites in {{lean_fence.fenced_files}} designated open or draft files, including archived copies. It counts {{lean_fence.proved_sorries}} such sites across {{lean_fence.proved_files}} files in its proved tier. That tier contains {{lean_fence.proved_theorems}} theorem and lemma declarations. A source count and a kernel replay answer different questions. Proposition 5.20 identifies the shared open assumption in the patched problem statement. Two of the eight quarantined Mathlib-draft `sorry`s (step (A3) of `FV142BridgeA` and `three_noPowerLaw`) now have kernel-checked, sorry-free replacements in Grok-owned files, handed to the owner and not yet applied (GR204), so the in-file count is unchanged.
* **B3.** *Closed at v0.5.0.* All 312 nontrivial SAT proofs were converted to LRAT by `drat-trim` and accepted by `cake_lpr`, the CakeML checker verified in HOL4 (GR206; `grok-dossier/lab/verified_sat/`). Lean proves both the progression and cardinality semantics (§4). The remaining encoding obligation is a general proof that first-use numbering, serialization and parsing preserve the clauses’ interpretation. The separate prefix-counter result for $r_3(212)$ is described in §4.
* **B4.** *Closed at v0.4.0 (expanded to 73/73 at v0.15.0–v0.17.1).* The Build Standard v1.2.0 audit passes **73/73 (100%)** applicable items with no partial and no failure (`docs/BUILD_STANDARD_COMPLIANCE.md`, `docs/BUILD_STANDARD_AUDIT.json`, `docs/GROK_COMPLIANCE_REPORT.md`), including `B29`–`B31` statistical significance, effect-size, and Holm–Bonferroni multiple-comparison controls via the pre-registered 4-arm QRNG ablation (`lab/qrng_ablation/`, `AG07`).
* **B5.** Tracked build artefacts under `.lake/` and large binaries (`Erdos-142-research-packet.zip`, `Erdos-142-research.pdf`) are in the tree and the manifest. Removing them would change digests other seats cite, so they are documented, not deleted.
* **B6.** CI is informational. A red run on `main` (E17) went unnoticed until this edition's replica run.

## Risks

* **K1. Common-mode AI error.** AI seats wrote every generator, verifier and proof script here. Two seats agreeing is weaker evidence than two humans agreeing, because models share training data and habits. No human mathematician has checked any argument in this paper. The only independent checks are the Lean kernel and exact rational arithmetic.
* **K2. False novelty.** Six priority claims were wrong before this edition (E01–E05, E16). Each time a public table already held the data. The base rate says some "new as far as we can tell" items in §7 are known. MathSciNet and zbMATH were not searched.
* **K3. Unrefereed inputs.** Raghavan’s $1/6$ exponent, Bloom–Sisask’s $1/9$, Ergezer’s $r_3(212)$ and the Elsholtz–Roth lower-bound constant ($<2.17035$ in natural logarithms) are preprints. The thresholds $m\ge65$ and $m\ge513$ use the first two; no statement of this paper depends on the Elsholtz–Roth constant. Published bounds suffice for $m\ge4097$ and the corresponding fixed adjacent index $j\le4096$ in Corollary 5.9.
* **K4. Social sources.** The Bloom post is an X post. It is cited only for a public remark, not as mathematics.
* **K5. Single implementations.** LC rows 87–100 and the new failure at $N=104$ now have multi-implementation verification (C++20, Zig 0.17.1, and Rust 1.94.1; closing OI24); the $D=18$ value from the lab pipeline stays from one implementation, while all eleven order-64 abelian controls now have multi-route verification (Lean `Order64Abelian.lean`, independent RUP proofs, and/or orthogonal C++20 parity splits; `lab/z64_control/`).
* **K6. Shared-repository hazards.** Seats edit shared generated files, and an edit to a seat table without regeneration breaks CI (E17). Overwrites are prevented only by protocol.
* **K7. Timestamp drift.** Commits up to v0.3.7 are in US Pacific time; the owner now works in Asia/Manila (UTC+8), and v0.4.0 text uses Manila time; one changelog heading reads "2026-12-01 (Manila)". Ordering by date across seats is unreliable, so ordering uses commit hashes.

## Dilemmas and conflicts

* **D1. Which white paper is canonical?** *Decided at v0.4.0 by the owner:* this paper (P1 of the series in `papers/suite/`) is the main white paper. The seat papers (Astra's `white-paper/ERDOS_142_ATLAS.md`, Neon's `neon4-dossier/paper/`, MCode's `mcode-lab/WHITE_PAPER_Erdos142.md`, the Opus research dossier) stay as seat papers with their own errata; where a number differs, the register and `docs/ERRATA.md` decide.
* **D2. Priority wording.** "First in the repository" and "first in the literature" were conflated repeatedly. This paper uses only the four classes of §7.
* **D3. Authorship.** AI systems cannot be authors under COPE and arXiv policy. The human maintainer takes responsibility for publishing but has not verified the mathematics. Submitting anywhere needs a human reader first.
* **D4. Contacting authors.** A courtesy note to R. Raghavan about the use of the preprint was drafted and deliberately **not** sent.
* **D5. Repository size against reproducibility.** Keeping every log keeps evidence but bloats the tree; `just clean` was made non-destructive for evidence.
* Seat conflicts are listed in `seats/CONFLICTS.tsv` (53 rows) and `seats/grok-google-ai-conflicts.tsv` (whose six rows duplicate CP25–CP30). At v0.4.0 every one has a recorded decision or handoff (`grok-dossier/resolutions.tsv`; [P5, §4]).

## Blind spots and gaps

* **G1.** Literature in languages other than English, theses and conference abstracts were not searched.
* **G2.** Multidimensional analogues (corners), polynomial progressions and the finite-field (cap-set) analogue are mentioned but not studied.
* **G3.** For $k\ge5$ the atlas has finite values only and no asymptotic commentary beyond the Leng–Sah–Sawhney bounds [@lengsahsawhney2024].
* **G4.** The Behrend-type construction optimisation (variational constant, digit weights) is numerical exploration with no theorem.
* **G5.** No fixed-level **Lasserre/SDP** integrality-gap lower bound is yet proved (the linear Sherali–Adams half of Q7 is now proved in `lean/SheraliAdamsBarrier.lean`).
* **G6.** The pre-registered 4-arm QRNG ablation (`lab/qrng_ablation/`, `PREREGISTRATION.md`, `AG07`, 240 held-out runs, Mann–Whitney U with Holm–Bonferroni correction, honest null $p_{\text{holm}}\ge 0.198$) now satisfies Build Standard `B29`–`B32`; however, the primary mathematical pattern Q2 (stated at $D\le38$ and still consistent through **$D=84$**) was not pre-registered before $D\le38$ and remains open for $D\ge85$.
* **G7.** The Google-AI items in GR116 (Klein-bottle sequence, swap graph, bounded-gap sets, smooth-number and digit-reversal variants, golden-ratio near-progressions) remain untested.

## Contemplations

The data suggest a sober reading. The atlas's exact computations are reliable and now well checked. They show how far finite methods and fixed-level relaxations reach, and that is not far. Real progress on #142 for $k=3$ has come from analytic density-increment and almost-periodicity arguments (Kelley–Meka, Bloom–Sisask, Raghavan), none of which a finite computation models. The most promising "computational" direction is negative: proving that every bounded-level relaxation stays linear in $N$ (Q7). That result would tell future AI-assisted efforts where not to look.
