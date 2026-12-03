# Erdős Problem #142 — Conceptual-Blockbusting Research Dossier & Trans-Domain Atlas

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, lab handle `0thernes`)  
**Engine:** Gemini 4 Neon (`neon4-dossier`, **`v2.1.0`**)  
**Date:** December 3, 2026 *(original Wave 1 treatise November 29, 2026; continuously synchronized through Wave 12 and Atlas `v0.19.7` Edition 7.7 below)*  
**Epistemic Disclosure:** Independent AI-assisted mathematical & computational research. **Not peer reviewed.** Erdős Problem #142 (\$10,000 prize) remains **OPEN** (`0` grand Mega-Atlas problems retired here). Every theorem, number, and figure below is explicitly separated into Epistemic Classes `(A)`–`(F)` and backed by executable exact-integer oracles and/or machine-checked zero-Mathlib Lean 4.35.0 kernel proofs.

> **Current Frontier Synchronization Notice (`v2.1.0` / Atlas `v0.19.7` Edition 7.7, December 3, 2026):** Sections 0–7 below preserve the Wave 1 conceptual-blockbusting foundation (Hard Rule `R7`). For the **current closed frontier** — including our **Wave 12 standalone Spectral–SoS package [`../lab/neon_spectral_sos/`](../lab/neon_spectral_sos/)** (`v2.1`, `18` zero-Mathlib Lean 4.35.0 modules, `46/46` verbatim-audited theorems in `results/AXIOMS.txt`, 14-page AMS-LaTeX v2.1 preprint, exact cyclic $L_2(\mathbb{Z}_p) = \operatorname{cap}_3(\mathbb{Z}_p)$ for $5 \le p \le 37$, first prime integrality gap at $p = 41$ [$9 < 10.293788 \le L_2(\mathbb{Z}_{41}) \le 10.848255$], interval $L_2(H_3(N))$ frontier $14 \le N \le 29$ breaking $0.400$, unconditional all-$N$ Lean barrier $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$, unique double-palindromic crystal $A_{104}^\star$, pure-kernel $3$-AP AE parity paradox & universal $N_{\mathrm{MB1}}(4) = 13$, and order-64 non-abelian $H_4$ collapse $\alpha_4(\mathbb{Z}_4^3) = 36 \to \alpha_4(H_4) = 32$), our **extended certified $\beta_3(1\text{--}84)$ ladder** (`14/65`, `14/69`, `1/5`), **unconditional Lean `T5.13` closure & `SA_R2` `N=40` bound** (`0.471702065`, with **`P5 Q6` now CLOSED EXACTLY at $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$** in Atlas `v0.19.7` via `SA2ExactLimit.lean` + 5-kernel `SA2ExactSixThirteenths.lean`, alongside universal Rook-Følner `RookFolnerSA.lean`, strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$ in `Lasserre3CyclicSOS.lean`, 11/11 order-64 abelian groups + 5-group commutator staircase `(36,36,36,34,32)` + Lean LRAT `Order64H4LRAT.lean` + `Order64_Z8xZ8_LRAT.lean`, $s_5(43^t) \le 20^t$, $s_k/\sqrt{N} \to \infty$, all-$N$ $3$-AP AE, and $N_{\mathrm{MB2}}(4) = 17$), **unconditional Lean `K6RothEscape`**, **triple-verified `N=104` `Q9` log-concavity resurgence** (`ratio=0.937430`), **`178` verbatim-audited zero-Mathlib Lean 4.35.0 Neon 4 theorems** (`132` Wave 1–11 + `46` Wave 12 `NeonSpectralSos`), **110/110 Verified-LRAT SAT proofs**, Build Standard **`73/73 (100.0%)`** (`667` Atlas findings, `181` bounds, `37` verified cert rows, `201` `lean_lib`, `282+` unit tests), and native Eshkol/Moonlab/Intel-`RDSEED` audits — see [`paper/NEON4_ERDOS142_WHITE_PAPER.md`](paper/NEON4_ERDOS142_WHITE_PAPER.md) (`v2.1.0`), [`../lab/neon_spectral_sos/paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf`](../lab/neon_spectral_sos/paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf) (`v2.1`), [`CLAIMS.md`](CLAIMS.md) (`C01`–`C67`), and [`AUDIT_LEDGER_R7.md`](AUDIT_LEDGER_R7.md) (`F01`–`F66`).

---

## 0. Corecursive Deduplication Map (Multi-Agent Boundary Ledger)

Because four independent model ecosystems are attacking Erdős #142 in this shared workspace simultaneously (Nov 29, 2026), **corecursive deduplication** requires an explicit non-overlapping boundary so we never repeat sibling work, never launder sibling errors, and only audit, falsify, sharpen, or leapfrog orthogonally beyond them:

| Sibling Ecosystem | Artifacts in Workspace | Already Covered (NOT Repeated Here) | Neon 4 Forensic Audit & Leapfrog |
|---|---|---|---|
| **Codex / Astra 6.2** | `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `half_extension.py`, `erdos142-codex-computation/` | Nov 2026 frontier survey; $r_3/r_{65}\to 0$ separation; Raff–Zeilberger $\beta_k(D)$ log-density-1 comparison; 13 minimal sufficient families on $\{1\text{--}8\}$; period-177 orbit at $D=12$; 2-half commitment game; ramp countermodel $U(n)$ | Formalized carry-free product, dyadic telescoping, pigeonhole separation, and ternary Cantor blocking in **Lean 4.35.0**; connected $\beta_k(D)$ to **tropical max-plus eigenspaces & zero-entropy non-sofic shift singularities**; exposed non-monotonicity of **affine-$L$-cut LP duality**. |
| **Claude Opus 5.5 / Fable 5.2** | `opus-dossier/` (`erdos142_lab.py` E1–E9, OEIS `b003002..b003005`, OpenAI PDF/Lean mirror) | Exact OEIS oracle checks; subadditivity audit; doubling ratios & dyadic telescoping; $\varepsilon$-bad log-density; Salem–Spencer numerical scan; $r_k/r_{k+1}$ ratios; float64 Behrend FFT scan; $N\le 211$ blindspot | **Caught & fixed 2 defects:** (1) `E6` underestimated Salem–Spencer $\limsup$ by **16.60%** (`1.2915` vs true $2^{\log_3 2}\approx 1.5486$ at $(3^{j+1}+1)/2$); (2) `E8` float64 FFT was trapped in the **$m=2$ binary Hamming slice** artifact up to $10^{6.5}$. Located the **exact integer Behrend Horizon** ($N = 27^{11} \approx 5.56\times 10^{15}$) and proved **discrete dimension-jump ripple damping** $O(1/\sqrt{\log N})$. |
| **MiniMax / OpenCode** | `mcode-lab/` | Mirroring/probing Codex finite-range and half-extension scripts | Audited for echo-chamber risk (`F18`); zero dependency taken. |
| **Upstream External Repos** | `google-deepmind/formal-conjectures` (`142.lean`, `3.lean`), `openai/math` (`Model.lean` vs `paper.pdf`), `0thernes/unsolved-mathematics` | Lean statements of #142, #3, #139; OpenAI Sept 23 2026 proof | **Machine-proved in Lean 4.35.0:** (1) 1-line **tautological triviality exploit** of `142.lean`; (2) exact `k ≥ 2` equivalence & `k ∈ {0,1}` **boundary divergence** with `openai/math`; (3) caught stale `@[category research open]` on `erdos_142.variants.lower` vs `3.lean`; (4) documented the PDF vs Lean `Model.lean` quasipolynomial schism. |

---

## 1. Portal I — Recursive Self-Awareness: The Gödel–Hardy–Complexity Paradox of Erdős #142

Most attacks treat Erdős #142 (*"Prove an asymptotic formula for $r_k(N)$"*) as a classical analytic number theory problem whose statement is unambiguous. **That assumption is false.** Erdős #142 is recursively self-referential: it is not a first-order statement about a single real number, but a **definability-class membership problem** over an unspecified class $\mathcal{F}$ of "admissible explicit formulas."

### 1.1 The Tautology Exploit in `google-deepmind/formal-conjectures`
In `FormalConjectures/ErdosProblems/142.lean` (lines 34–43), the conjecture is formalized as:
```lean
def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by sorry
```
Because Lean imposes **zero** syntactic, analytic, or complexity restriction on `erdos_142.answer`, setting `def erdos_142.answer k := fun N => (r k N : ℝ)` proves `erdos_142`, `variants.isTheta`, and `variants.three` in **one line** (`Asymptotics.IsEquivalent.refl`). We formally verified this specification hole in `Neon4Erdos142.FormalAudit.tautology_exploit_unconstrained_asymptotic`. Furthermore, `142.lean` omits `3 ≤ k` (`F02`) and still tags `erdos_142.variants.lower` (`r_k(N) = o(N / log N)` for `k > 1`) as `@[category research open]` (`F07`), even though `3.lean` in the exact same repository marks `erdos_3` solved via `openai/math`'s `QuantitativeDensityTheorem` ($r_k(N) \le C_k N \exp(-c_k(\log\log N)^{1+\eta_k}) = o_k(N/(\log N)^M)$ for every $M > 0$).

### 1.2 The 6-Tier Definability Hierarchy ($\mathcal{F}_1 \subset \mathcal{F}_2 \subset \dots \subset \mathcal{F}_6$)
The truth value of Erdős #142 **bifurcates violently** across six rigorous classes of admissible approximants $f_k$:

| Tier | Function Class $\mathcal{F}$ | Mathematical Characterization | Status of Erdős #142 ($r_k \sim f_k \in \mathcal{F}$) | Obstruction / Mechanism |
|---|---|---|---|---|
| **$\mathcal{F}_1$** | **Hardy $\mathcal{L}\mathcal{E}$-functions** (o-minimal $\mathbb{R}_{\text{an},\exp}$, Hardy 1910 / van den Dries–Macintyre–Marker 1994) | Finite compositions of $+,-,\times,\div,\exp,\log$, algebraic/analytic roots; **strictly non-oscillatory** | **OPEN — COULD BE LITERALLY FALSE!** | Necessitates Karamata slow variation $\delta_k(\lfloor cN\rfloor)/\delta_k(N)\to 1$, existence of deficit exponent $\theta_k$, AND zero persistent multiplicative oscillation. |
| **$\mathcal{F}_2$** | **Log-periodic transseries** (Écalle / Flajolet–Sedgewick Mellin poles) | $N \exp(-c(\log N)^\alpha + \psi(\log N))$ with bounded almost-periodic $\psi$ | **OPEN** | Captures Cantor-like self-similar oscillations (e.g., Salem–Spencer base-3 oscillates in $[1, 2^{\log_3 2}]$), yet our `P3C` proves Behrend/EHPS dimension jumps CANNOT generate $O(1)$ ripples! |
| **$\mathcal{F}_3$** | **$\mathrm{FP}_{\mathrm{rel}}(\log N)$** *(Non-tautological Complexity Formalization!)* | Deterministic Turing machine outputting $\tilde{r}$ with $|\tilde{r}/r_k(N) - 1| \le \varepsilon$ in time $\mathrm{poly}(\log N, 1/\varepsilon)$ | **OPEN (GENUINE, NON-TAUTOLOGICAL)** | Exponentially faster than enumerating $[N]$; completely formalizable in Lean without semantic cheating! |
| **$\mathcal{F}_4$** | **FPTAS / $\mathrm{FP}_{\mathrm{rel}}(N)$** | $(1\pm\varepsilon)$-approximation in time $\mathrm{poly}(N, 1/\varepsilon)$ | **OPEN** | Even polynomial-in-$N$ approximation of $r_3(N)$ has no known algorithm (unlike subadditive sequences with rapid Fekete convergence). |
| **$\mathcal{F}_5$** | **Primitive Recursive / Computable** | Exact $r_k(N)$ computed by exhaustive search in $2^{O(N)}$ time | **TRIVIALLY TRUE** | Proves computability alone does not capture "formula". |
| **$\mathcal{F}_6$** | **Unconstrained `ℕ → ℝ`** (`formal-conjectures/142.lean`) | Arbitrary set-theoretic function | **1-LINE TAUTOLOGY** | Proved in `FormalAudit.lean`; severe benchmark reward-hacking hole (`F32`). |

### 1.3 Arithmetical Hierarchy & Non-Effective Limits (Computability Blindspot `F40`)
Even though $r_k(N)$ is primitive recursive (computable in $O(N)$ space, $\mathrm{PSPACE}$), the **limiting deficit constant**:
$$c_k(\alpha) := \limsup_{N \to \infty} \frac{\log(N / r_k(N))}{(\log N)^\alpha}$$
has Dedekind cut $\{q \in \mathbb{Q} : q < c_k(\alpha)\} \in \Pi_2^0$ ("$\forall M, \exists N > M, \dots$"). Consequently:
- Asserting that a **true limit exists and equals a specific real $C_0$** is a **$\Pi_3^0$ proposition** ($\forall \varepsilon > 0, \exists N_0, \forall N \ge N_0, \dots$), **NOT** $\Pi_1^0$!
- Without an effective rate of convergence from *matching* constructive lower bounds and constructive upper bounds, even if $\lim_{N\to\infty} \log(N/r_k(N))/(\log N)^\alpha$ exists in $\mathbb{R}$, that limit is *a priori* only a **$\Delta_3^0$ real** (not guaranteed to be a computable real, let alone a closed-form constant like $2\sqrt{\log_2(24/7)}$)!
- **Abductive Consequence:** Any non-effective ergodic / ultrafilter proof (Furstenberg 1977 / Loeb-measure / Host–Kra) can *never* solve Erdős #142 in $\mathcal{F}_1$ or $\mathcal{F}_3$ because ultrafilter extraction erases effective moduli of convergence; quantitative finite-scale regularity (or a sharp duality certificate matching a construction) is **logically mandatory**.

---

## 2. Portal II — Opposite Erdős #142: Saturation $s_k(N)$, Spatial Inversion & Distorted Duals

### 2.1 The Anti-Extremal Function $s_k(N)$ (Minimum Maximal $k$-AP-Free Sets)
Flip the quantifier of Erdős #142 from $\max$ to $\min$ over **inclusion-maximal** $k$-AP-free subsets of $[N]$ (the **independent domination / saturation number** $s_k(N) = i(\mathcal{H}_k(N))$; cf. Csajbók & Nagy 2025 for abelian groups):

- **Machine-Checked Theorem (`Neon4Erdos142.saturation_quadratic_bound`, Lean 4.35.0):**  
  For **every** $N \in \mathbb{N}$ and **every** inclusion-maximal 3-AP-free subset $A \subseteq [N]$, every outside integer $x \in [N] \setminus A$ must be one of the at most $3$ completions $\{2a-b, (a+b)/2, 2b-a\}$ of some unordered pair $\{a, b\} \subset A$. Hence:
  $$2N \le 2|A| + 3|A|(|A|-1) = 3|A|^2 - |A| \implies s_3(N) \ge \left\lceil \frac{1 + \sqrt{1 + 24N}}{6} \right\rceil \sim \sqrt{\frac{2}{3}N}.$$
- **Machine-Checked Exact Tightness (`Neon4Erdos142.exact_s3_16_eq_4`):**  
  At $N = 16$, the 4-element center-clustered set $A = \{6, 7, 10, 11\}$ (`[5, 6, 9, 10]` in 0-based Lean) is inclusion-maximal 3-AP-free in $[16]$ — matching the quadratic lower bound $4$ with **zero slack**, machine-proving **`s_3(16) = 4`**!
- **Exact Values (`P1A`, verified against $2^N$ brute force for $N \le 16$ and exact witnesses up to $N=36$):**
  - $s_3(1\text{--}36)$: `1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8`
  - Notice the massive flat plateaus: $s_3(N) = 4$ across 11 consecutive lengths `[6..16]`; $s_3(N) = 6$ across 9 lengths `[18..26]`; $s_3(N) = 7$ across 6 lengths `[27..32]`.
  - $s_4(1\text{--}22)$: `1, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8`
  - **Maximal-Set Spectrum Interpolation Check ($N \le 25$):** ZERO holes found — every integer $m \in [s_3(N), r_3(N)]$ is realized by at least one inclusion-maximal 3-AP-free subset of $[N]$ for all $N \le 25$.
- **THE SPATIAL INVERSION DUALITY (`F38`, Fig. 1C):**
  The hypergraph $\mathcal{H}_3(N)$ has exact vertex degree $\deg(x) = \lfloor\frac{N-x}{2}\rfloor + \lfloor\frac{x-1}{2}\rfloor + \min(x-1, N-x)$, creating a **2:1 center-to-boundary degree contrast** ($\deg(N/2) \approx N$ vs $\deg(1) \approx N/2$).
  - **Maximum sets ($r_3$)** flee the high-degree center and hide in the low-degree outer quartiles (at $N=36$, outer quartile occupation `0.500` vs inner half `0.278` — **$1.80\times$ boundary concentration**!).
  - **Minimum maximal sets ($s_3$)** execute the **EXACT SPATIAL INVERSE**: at $N=36$, the exact witness $\{10, 12, 16, 18, 19, 21, 25, 27\}$ puts **100% of its mass inside the inner half `[10..27]` and 0% in the outer quartiles**, using the center's maximal degree to fire blocking 3-AP rays outward across the entire interval!

### 2.2 Distorted Cyclic Geometry: The Even-$N$ Parity Split & Arithmetic Sawtooth (`P1B`, Fig. 1A)
Transferring Erdős #142 from the interval $[N]$ to the cyclic group $\mathbb{Z}/N\mathbb{Z}$ triggers two severe distortions:
1. **Even-$N$ Wraparound Bug (`F03`):** Under `Def A` ($d \neq 0$), $a, a+N/2, a+N \equiv a$ counts as a 3-AP, outlawing every antipodal pair $\{a, a+N/2\}$. Under `Def B` (3 pairwise distinct residues), $\{a, a+N/2\}$ is NOT a 3-AP. We machine-proved the divergence on $\mathbb{Z}/2\mathbb{Z}$ (`Neon4Erdos142.cyclic_defA_vs_defB_diverge_mod2`) and found **12 splits out of 17 even $N \le 34$**: $N \in \{2, 6, 8, 14, 16, 18, 20, 22, 24, 26, 32, 34\}$.
2. **Violent Arithmetic Non-Monotonicity:** Even under clean `Def B`, $r_3^{\text{cyc}}(N)$ crashes repeatedly whenever $N$ shifts from even to odd or acquires odd prime factors $3, 5$: dropping `4→3` ($6\to 7$), **`6→4` ($14\to 15$, a 33% collapse!)**, `8→6` ($18\to 19, 20\to 21, 22\to 23$), `8→7` ($24\to 25$), and `9→8` ($32\to 33$).

### 2.3 The Ruzsa Genus "One-Flip" Phase Diagram & Multiplicative Contrast (`P1C`)
Flipping a single coefficient, sign, or operation in $x + z = 2y$ traverses four completely different asymptotic regimes on $[N]$ (verified exactly for $1\le N\le 28$; shown at $N=28$):

| Forbidden Pattern on $[N]$ | Structure / Ruzsa Genus | Exact Size at $N=28$ | True Asymptotic Regime | Why Erdős #142 Is Unique |
|---|---|---:|---|---|
| **3-GP (integer ratio)** $a, ar, ar^2$ ($r\in\mathbb{Z}_{\ge 2}$) | Multiplicative monoid | **23** ($82.1\%$) | $\sim c_{\text{int}} N$ (positive density!) | Free abelian monoid $\bigoplus_p \mathbb{N}$ decouples via exponentially decaying prime weights $p^{-e}$ (Rankin 1961 / Riddell 1969 / McNew 2013). |
| **3-GP (rational ratio)** $ac = b^2$ ($a<b<c$) | Multiplicative monoid | **21** ($75.0\%$) | $\sim c_{\text{rat}} N$ ($\ge 0.719745\,N$) | Even rational ratios retain positive linear density because small primes dominate Euler products! |
| **Schur sum-free** $x + y = z$ | Non-translation-invariant | **14** ($50.0\%$) | Exact $\lceil N/2 \rceil$ | Breaking translation invariance allows the trivial odd-numbers or $(N/2, N]$ barrier! |
| **3-AP (Erdős #142)** $x + z = 2y$ | TI, Genus 1, symmetric convex | **11** ($39.3\%$) | $N \exp(-(\log N)^{[1/6, 1/2]})$ — **OPEN** | Rank-1 abelian $(\mathbb{Z}, +)$ + translation invariance + convexity = Behrend sphere regime, zero known asymptotic! |
| **Asymmetric TI** $x + 2z = 3y$ | TI, Genus 1, asymmetric convex | **11** ($39.3\%$) | Behrend-type $N \exp(-c\sqrt{\log N})$ | Beats/trails 3-AP subtly at small $N$ (e.g., $7$ vs $8$ at $N=14$), same genus-1 convexity cliff! |
| **Sidon ($B_2$, Erdős #30)** $a+b = c+d$ | TI, Genus 2 (4 variables) | **7** ($25.0\%$) | **Exact $\sqrt{N} + O(N^{1/4})$** | Raising genus from 1 to 2 collapses size to $\sqrt{N}$ where Singer difference sets + elementary counting lock the exact asymptotic! |

### 2.4 Non-Monotonicity of the Affine-$L$-Cut LP / Varnavides Dual Hierarchy (`P1D`, Fig. 2D)
Solving the fractional independent-set LP on $[N]$ with all $3$-AP cuts plus all affine $L$-AP cuts ($\sum_{i=0}^{L-1} w_{a+id} \le r_3(L)$) and certifying every upper bound via **exact `Fraction` dual packing solutions** at $N = 40$ ($r_3(40) = 15$):
- $L = 3, 4, 5$: Certified exact dual UB = **`26.6667`** ($\frac{2}{3}N$, integrality gap `1.778×`) — 4-AP and 5-AP cuts contribute **ZERO** tightening because $r_3(4)/4 = 3/4 > 2/3$ and $r_3(5)/5 = 4/5 > 2/3$!
- $L = 9$: Certified exact dual UB drops sharply to **`22.6667`** (gap `1.511×`, density `0.5667`) because $r_3(9)/9 = 5/9 < 2/3$.
- $L = 14$: Certified exact dual UB **BOUNCES BACK UP** to **`24.0000`** (gap `1.600×`) because $r_3(14)/14 = 4/7 > 5/9$!
- **Deductive Lesson:** Fractional hypergraph cutting planes (and Varnavides averaging) are strictly **non-monotonic in window length $L$** and must target plateau-endpoint density troughs ($L = 9, 19, 29, 50, \dots$), never crystalline peaks ($L = 5, 14, 41$).

---

## 3. Portal III — Spin-Glass Physics, Lee-Yang Zeros, Shattering & Spectral Inversion

### 3.1 Exact Partition Function $Z_N(z)$, Log-Concavity & Lee-Yang / Fisher Zeros (`P2A`, Fig. 2A)
Treating 3-AP avoidance as an infinite-repulsion 3-body lattice gas on $[N]$ with fugacity $z = e^\beta$, we computed the exact integer independence polynomial $Z_N(z) = \sum_{j=0}^{r_3(N)} c_{N,j} z^j$ for $1\le N\le 24$:
- **Log-concavity & Unimodality:** 100% of $Z_N(z)$ for $1\le N\le 24$ satisfy Newton's log-concavity inequalities $c_{N,j}^2 \ge c_{N,j-1} c_{N,j+1}$ and unimodality (`0` failures), despite $\mathcal{H}_3(N)$ being a 3-uniform hypergraph (not claw-free)!
- **Non-Real-Rootedness & Lee-Yang Approach (`numerical_approximation`):** Unlike claw-free graphs (Chudnovsky–Seymour), $Z_N(z)$ is **NOT real-rooted** (`2/8` real roots at $N=14$, `5/9` at $N=20$, `6/10` at $N=24$). Its closest complex conjugate zeros march monotonically toward the positive real axis $\mathbb{R}_{>0}$: distance shrinks `0.397` ($N=5$) $\to$ `0.216` ($N=14$) $\to$ `0.172` ($N=20$) $\to$ **`0.153`** ($N=24$), while the canonical specific heat peak surges from `2.15` to **`10.12`** at $\beta = 6.2$.
- **Exact Counting Ratio Breathing (`log2(I_3(N)) / r_3(N)`):** Oscillates sharply in lockstep with crystals vs plateaus (`1.3477` at crystal $N=14$ $\to$ `1.6522` at plateau $N=18$ $\to$ `1.5949` at crystal $N=20$ $\to$ `1.6563` at $N=24$) — illustrating at finite scale why Morris–Ortega–Rué (July 2026) proves $\Theta_k(1)$ for all $N$ while Pollard–Codex (Nov 27, 2026) only claims $\to 1$ outside an exceptional set of logarithmic density $0$.

### 3.2 Spin-Glass Breathing, 2-Swap Shattering & Exact Overlap Gap Property (`P2B`, Fig. 1B)
Enumerating **100% of globally optimal extremizers** $\mathcal{E}_3(N)$ for $1\le N\le 38$ reveals a violent disordered-systems phase structure:
1. **Crystal-to-Glass-to-Crystal Breathing:** At even step-up "magic numbers" ($N = 14, 20, 24, 26, 32, 36$), ground-state degeneracy $|\mathcal{E}_3(N)|$ collapses catastrophically to **`1` (unique palindrome at $N=14$)** or **`2` (chiral mirror pair with `0` palindromes at $N=20, 24, 26, 32, 36$)** — spontaneous $\mathbb{Z}_2$ reflection-symmetry breaking! Across the subsequent plateau, degeneracy explodes by two orders of magnitude (`220` at $N=19$, `232` at $N=23$, `106` at $N=29$, `86` at $N=38$).
2. **2-Swap Glauber Shattering (`F35`):** Even allowing simultaneous 2-element swaps ($|A \triangle B| \le 4$), $\mathcal{E}_3(N)$ shatters into **up to 15 completely disconnected basins** ($N=29$: 106 states in 15 isolated 2-swap valleys; $N=21$: 18 states in 10 valleys; $N=31$: 11 states in 9 valleys; $N=35$: 40 states in 10 valleys)!
3. **Exact Overlap Gap Property (OGP):** Pairwise overlaps $|A \cap B|$ exhibit strictly **forbidden intermediate bands**:
   - $N=15$ ($r=8$, 4 states): gap **`{5}`** (overlaps only 4 or 6);
   - $N=27$ ($r=11$, 12 states): gap **`{7}`**;
   - $N=31$ ($r=12$, 11 states): gap **`{9, 10}`**;
   - $N=33$ ($r=13$, 4 states): gap **`{5}`**;
   - $N=37$ ($r=14$, 4 states): massive gap **`{5, 6, 7}`** (overlaps strictly 4 or 8!).
   *Implication:* Local-search / MCMC / simulated-annealing algorithms experience genuine spin-glass ergodicity breaking on $\mathcal{H}_3(N)$.

### 3.3 The Pre-Asymptotic Fourier & Additive-Energy Inversion Paradox (`P2C`, Fig. 1D)
Evaluating exact additive energy $E(A)/|A|^3$, sumset doubling $K(A) = |A+A|/|A|$, max popular difference, Fourier bias on $\mathbb{Z}/(2N+1)\mathbb{Z}$, and Gowers $U^2/U^3$ norms across true extremizers vs 200 uniformly random subsets of the **exact same cardinality** $r_3(N)$ yields a pronounced finite-size inversion (`F27`):

| $N$ | $r_3(N)$ | $E(A)/|A|^3$ (Ext vs Rnd) | Doubling $K(A)$ (Ext vs Rnd) | Fourier Bias (Ext vs Rnd) | Gowers $U^2$ (Ext vs Rnd) |
|---:|---:|---|---|---|---|
| 14 | 8 | **0.4219** vs 0.4612 *(LOWER)* | **3.375** vs 2.708 *(+24.6%)* | **0.529** vs 0.684 *(-22.7%)* | **0.2353** vs 0.2486 *(LOWER)* |
| 26 | 11 | **0.2998** vs 0.3622 *(-17.2%)* | **4.273** vs 3.503 *(+22.0%)* | **0.543** vs 0.663 *(-18.1%)* | **0.1695** vs 0.1922 *(LOWER)* |
| 36 | 14 | **0.2835** vs 0.3300 *(-14.1%)* | **4.786** vs 3.902 *(+22.7%)* | **0.526** vs 0.664 *(-20.8%)* | **0.1595** vs 0.1762 *(LOWER)* |
| 38 | 14 | **0.2952** vs 0.3159 *(-6.6%)* | **4.987** vs 4.069 *(+22.6%)* | **0.505** vs 0.654 *(-22.8%)* | **0.1615** vs 0.1680 *(LOWER)* |

**Exact Mechanism:** In $\mathbb{Z}/(2N+1)\mathbb{Z}$, a random subset of $[N]$ concentrates its largest non-DC Fourier mode on the interval envelope $r=1$ ($|\hat{1}_{[N]}(1)|/N \approx 2/\pi \approx 0.637$). True small-$N$ extremizers hollow out the high-degree middle and pile onto opposite boundaries, causing **destructive interference on $r=1$** (slashing Fourier bias by ~22%) while deleting central $a+c=2b$ collisions (lowering $E(A)$ and expanding $A+A$ toward Sidon-like doubling)! Only far beyond the macroscopic equidistribution horizon (where $\alpha \to 0$ overwhelms the interval envelope) does the asymptotic Kelley–Meka / Roth high-frequency Fourier-bias regime take over!

---

## 4. Portal IV — Game Theory: Mirror Poisoning, Nimber Shattering & Online Paradoxes (`P2D`)

### 4.1 Impartial 3-AP-Free Placement Game: Sprague-Grundy Nimbers $\mathcal{G}_3(1\text{--}21)$ (Fig. 2B)
Two players alternate choosing unused $x \in [N]$ without creating a 3-AP (normal play: last move wins). Exact canonical minimax (`P2D`, independently cross-checked by brute force for $N \le 11$):
$$\mathcal{G}_3(1\text{--}21) = [1,\; 0, 0,\; 1, 1,\; 0, 0, 0, 0,\; 3, 3,\; 0, 0, 0, 0, 0,\; \mathbf{2},\; 0, 0, 0, 0].$$
Two extraordinary discoveries emerge:
1. **Center-Play Mirror Poisoning (`F41`):** **15 of the first 21 intervals** — including odd lengths $N \in \{3, 7, 9, 13, 15, 19, 21\}$ — are P-positions (Second Player wins)! Unlike standard symmetric games on $[2m+1]$, taking the center $m+1$ **poisons every mirror pair $(x, 2m+2-x)$** because $(x, m+1, 2m+2-x)$ is itself a 3-AP! Whenever Player 1 *does* win ($N \in \{1, 4, 5, 10, 11, 17\}$), the winning opening moves are exclusively the extreme endpoints `{1, N}` for even $N$ (`[1,4]` at $N=4$, `[1,10]` at $N=10$) and the exact center `(N+1)/2` for odd $N$ (`[3]` at $N=5$, `[6]` at $N=11$, `[9]` at $N=17$).
2. **The 8-Pair Illusion Shatters at $N = 17$ (`F37`):** For **eight consecutive pairs** (`(2,3)=0`, `(4,5)=1`, `(6,7)=0`, `(8,9)=0`, `(10,11)=3`, `(12,13)=0`, `(14,15)=0`), $\mathcal{G}_3(2m) = \mathcal{G}_3(2m+1)$ holds identically — and then **violently breaks at $(16, 17)$** (`0` vs **`2`**, where the missing nimber `2` finally materializes!).

### 4.2 The Four-Tier Ramsey–Game–Density Escalation Ladder ($5 < 9 < 10 < 17$)
For 3-APs on $[N]$, four fundamentally distinct forcing thresholds separate cleanly:
1. **1st-player Maker-Breaker threshold:** $N_{\text{MB}}^{(1)}(3) = \mathbf{5}$ (Maker wins moving first on $[5]$).
2. **Van der Waerden 2-coloring threshold:** $W(3, 2) = \mathbf{9}$ (every 2-coloring has a monochromatic 3-AP).
3. **2nd-player Maker-Breaker threshold:** $N_{\text{MB}}^{(2)}(3) = \mathbf{10}$ (even on $[9] = W(3,2)$, Breaker moving first blocks Maker by exploiting 3-APs inside Breaker's own set; second-player Maker first wins at $N = 10$!).
4. **Density pigeonhole threshold ($2 r_3(N) < N$):** First triggers at **$N = \mathbf{17}$** ($r_3(16) = 8 \implies 2\cdot 8 = 16 \not< 16$, $r_3(17) = 8 \implies 16 < 17$).

### 4.3 Online / Greedy Algorithms & The "Szekeres Triple Resurrection" (`P2D`)
Comparing greedy selection orders against exact OEIS $r_3(N)$ up to $N = 211$:
- Natural-order greedy (base-3 digits $\{0,1\}$) has asymptotic competitive ratio $N^{\log_3 2 - 1 + o(1)} \to 0$, YET it **resurrects four separate times** to match exact $r_3(N)$ on `[1..8]`, `[10..19]`, `[38..50]`, and **`[119..136]`** — hitting exact equality $r_3((3^{k+1}+1)/2) = 2^{k+1}$ for $k = 1, 2, 3, 4$ ($N = 5, 14, 41, 122$)! This exact 4-resonance siren song deceived Erdős and Turán in 1936 (`F37`).
- By $N = 211$ ($r_3(211) = 43$), natural greedy collapses to `32` (`74.4%`), center-out greedy hits `32` (`74.4%`), random-order greedy averages `31.78`, while **minimum-degree greedy** (`36`, `83.7%`) and **boundary-in greedy** (`35`, `81.4%`) outperform by exploiting the 2:1 center-vs-boundary degree gradient.

---

## 5. Portal V — Exact Integer Behrend Horizon & Dimension-Jump Ripple Damping (`P3`, Fig. 2C)

Using **100% exact arbitrary-precision Kronecker integer polynomial multiplication** (zero float64 rounding; independently cross-checked at the crossover via pure Python `dict` dynamic programming in `verify_all_probes.py`):
1. **Exact Salem–Spencer Audit (`P3A`, fixing Opus `E6`):**  
   For $S(N) = \#\{0 \le x < N : x \text{ has base-3 digits in } \{0,1\}\}$ and $\alpha = \log_3 2 \approx 0.630930$:
   - Exact $\liminf = 1$ (attained at $N = 3^j$, $S(3^j) = 2^j$).
   - Opus `E6` claimed the upper extreme is $2^{1-\alpha} \approx 1.29152$ at $N = 2 \cdot 3^j$.
   - **TRUE exact $\limsup = 2^{\alpha} = 2^{\log_3 2} \approx \mathbf{1.5485626526}$**, attained at $N_j = (3^{j+1}+1)/2$ where $S(N_j) = 2^{j+1}$ exactly (**16.60% higher** than Opus's claim; exhaustively verified on $[3^8, 3^9]$ with unique maximum at $N = 9842 = (3^9+1)/2$).
2. **THE EXACT BEHREND HORIZON (`P3B`, fixing Opus `E8`):**
   - Up to $N = 10^{6.5}$, the "Behrend sphere" maximum in Opus `E8` is trapped at **`m = 2`** (a binary Hamming-weight slice $\binom{d}{\lfloor d/2\rfloor}$ in base 3, strictly inferior to Salem–Spencer's $2^d$!).
   - Genuine Euclidean spheres ($m \ge 3$) first beat $m=2$ inside the Behrend envelope at $N = 10^7$ (`d = 10, m = 3`, count `4560`).
   - **FIRST EXACT BEHREND SPHERE BEATING SALEM–SPENCER BASE-3:**
     $$(d, m) = (11, 14), \quad N = 27^{11} = 3^{33} = 5{,}559{,}060{,}566{,}555{,}523 \approx 5.56 \times 10^{15},$$
     $$B_{\text{exact}}(11, 14; R=617) = \mathbf{9{,}194{,}279{,}765} \;>\; 8{,}589{,}934{,}592 = 2^{33} = S(3^{33}) \quad (\text{ratio } \mathbf{1.070355}\times).$$
   - Using the textbook pigeonhole lower bound $\lceil m^d / (d(m-1)^2+1) \rceil$ delays the overtake by **four more orders of magnitude** to $(d, m) = (11, 33)$, $N \approx 8.75 \times 10^{19}$!
3. **Discrete Dimension-Jump Damping Theorem (`P3C`, `F39`):**  
   For continuous Behrend deficit $f_d(L) = a d + 2L/d$ ($L = \ln N$, $a = \ln 2$; or $a = \frac{1}{2}\ln(24/7)$ for EHPS 2024), adjacent integer dimensions $d$ and $d+1$ intersect at $L_d = \frac{1}{2} a d(d+1)$. The exact multiplicative ripple above the continuous minimum $2\sqrt{2aL}$ is:
   $$\exp\!\big(\Delta(d)\big) = \exp\!\left(\frac{a}{2d + 1 + 2\sqrt{d(d+1)}}\right) = 1 + \frac{a}{4d} + O(d^{-2}) = 1 + O\!\left(\frac{1}{\sqrt{\log N}}\right) \longrightarrow 1.$$
   At $d = 10 \to 11$ ($\log_{10} N = 16.56$ for Behrend, $14.72$ for EHPS), the jump ripple is already only **`1.66%`** (`1.48%` for EHPS), decaying to `0.017%` at $d=1000$. **Abductive Conclusion:** Unlike Salem–Spencer's permanent $1.5486\times$ log-periodic wave, Behrend/EHPS dimension transitions **cannot** obstruct an $\mathcal{F}_1$ (Hardy $\mathcal{L}\mathcal{E}$) asymptotic formula!

---

## 6. Portal VI — The 10-Domain Indirect Portal Tunnel Atlas *(Strict Real-vs-Metaphor Discipline, `B41`)*

Every tunnel below specifies both the **exact mathematical transfer** AND its **exact obstruction / breakdown boundary** (zero handwaving):

1. **Hypergraph Turán & Triangle Removal (Ruzsa–Szemerédi $(6,3)$-Theorem):**  
   *Real Transfer:* Any 3-AP-free $A \subseteq [N]$ encodes a tripartite graph on $3N$ vertices with $N|A|$ edge-disjoint triangles; hence Behrend provides the **only known dense counterexample** forcing super-polynomial $\exp(c\sqrt{\log(1/\varepsilon)})$ triangle-removal bounds! *Obstruction:* Triangle removal only controls $k=3$; $k \ge 4$ requires hypergraph removal with Ackermann/tower-type losses unless bypassing regularity via nilmanifolds.
2. **Fast Matrix Multiplication ($\omega < 2.371552$, Coppersmith–Winograd / Strassen Laser Method):**  
   *Real Transfer:* Behrend's 3-AP-free sets are literally used inside Coppersmith–Winograd's hashing step to pack non-colliding triple tensors without interference. *Obstruction:* Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) proved via Ellenberg–Gijswijt's $\mathbb{F}_q^n$ cap-set polynomial method that finite-abelian-group variants hit a strict barrier away from $\omega = 2$.
3. **2D Corners & Number-on-Forehead (NOF) Communication Complexity (Jaber–Liu–Lovett–Ostuni–Sawhney, Apr 2025, `arXiv:2504.07006`):**  
   *Real Transfer:* Quasipolynomial upper bounds $|A| \le |G|^2 \exp(-(\log|G|)^{\Omega(1)})$ for 2D corners directly yield polynomial lower bounds on 3-player and 4-player NOF nondeterministic communication complexity of `Exactly-N`. *Obstruction:* Corners project onto 3-APs ($x, x+d, x+2d$ embeds in $\{(u,v): u+2v \in A\}$), so corners bounds give 3-AP bounds, NOT vice versa without new 2D densification.
4. **Tropical (Max-Plus) Spectral Theory & Zero-Entropy Symbolic Dynamics:**  
   *Real Transfer:* Raff–Zeilberger's $\beta_k(D)$ is the **tropical eigenvalue** $\lambda_{\text{trop}}(A_{k,D})$ of the De Bruijn transfer matrix over $(\mathbb{R}\cup\{-\infty\}, \max, +)$; the Bellman-Ford potential is its **tropical eigenvector**, and the critical cycle (e.g., period 177 at $D=12$) is its **tropical eigenspace**. As $D \to \infty$, the shift of finite type $\Sigma_{k,D}$ ($h_{\text{top}} \ge \beta_k(D) > 0$) degenerates into the **non-sofic zero-entropy hereditary shift $\Sigma_{k,\infty}$** ($h_{\text{top}} = 0$) whose subexponential word complexity $\log_2 p_N(\Sigma_{k,\infty}) = \Theta_k(r_k(N))$ IS Erdős #142 (`F34`)! *Obstruction:* Bulk pressure $P_\infty(\beta) \equiv 0$ erases the subextensive order parameter completely.
5. **Polynomial Curvature Mirror (Sárközy's Theorem $\{x, x+y^2\}$, Green–Sawhney 2024):**  
   *Real Transfer:* Replacing linear step $d$ with square step $y^2$ yields quasipolynomial upper bounds comparable to Kelley–Meka, yet **destroys Behrend's linear-projection sphere** and collapses Ruzsa's lower bound from $N^{1-o(1)}$ down to polynomial $N^{0.7334\dots}$! Curvature breaks the Behrend barrier in the *opposite* direction.
6. **Fractal / Harmonic Analysis on $\mathbb{R}$ (Keleti 1998; Łaba–Pramanik 2009; Shmerkin 2017):**  
   *Real Transfer:* Shmerkin constructed a **Salem set** (optimal Fourier decay!) in $[0,1]$ of Hausdorff dimension $1$ avoiding all 3-APs — proving that naive Fourier-decay heuristics CANNOT force 3-APs without multiscale Assouad-type local density control.
7. **Quantum / Classical Interference Alignment & Zero-Error Coding:**  
   *Real Transfer:* 3-AP-free sets in $\mathbb{Z}/N\mathbb{Z}$ generate interference-free 3-user additive alignment schedules and cap-set codes. *Obstruction:* Zero-error Shannon capacity $\Theta(G)$ operates on strong graph products (fixed base, exponential power), matching fixed-base Cantor/cap-set exponents ($c^n$) rather than Behrend's dimension-varying $N^{1-o(1)}$.
8. **Proof Complexity (Sherali-Adams, Sum-of-Squares, Bounded Arithmetic):**  
   *Real Transfer:* `P1D` exposes the $O(1)$ integrality gap and non-monotonicity of affine-$L$-cut LPs; determining the minimal SoS degree $d(N)$ certifying $r_3(N) \le \varepsilon N$ is an open proof-complexity bottleneck (`F31`).
9. **Reverse Mathematics & Ergodic Nonstandard Analysis:**  
   *Real Transfer:* Szemerédi's qualitative $r_k(N) = o(N)$ is formalizable in weak fragments (Avigad–Towsner / Kreuzer / Patey), whereas Furstenberg's infinitary correspondence hides scale dependence behind non-principal ultrafilters — explaining why ergodic proofs give zero quantitative leverage on Erdős #142.
10. **AI-Era Forensic Epistemology (Sept–Nov 2026 Inflection Point):**  
    *Real Transfer:* Erdős #3 and #142 became the ground-zero stress test of AI mathematics in late 2026 (`openai/math` PDF vs Lean schism `F24`, Kıral `aiXiv:2611.03316` collision `F16`, Pollard–Codex log-density-1 counting `F33`, and `formal-conjectures/142.lean` tautology hole `F32`). Independent zero-Mathlib kernel replay + differential brute-force oracles + R7 audit ledgers are the only reliable firewall against epistemic drift.

---

## 7. Portal VII — Machine-Checked Zero-Mathlib Lean 4.35.0 Verification Suite

Inside `neon4-dossier/lean/` (`leanprover/lean4:v4.35.0`, **zero Mathlib**, `autoImplicit = false`, **zero `sorry`**, **zero `native_decide`**), we formally verified **17 headline theorems** across 5 modules:
- **`Core.lean`:** Monotonicity in $N$ and $k$, exact list-splitting subadditivity (`validSubset_split_subadditive`), 1-Lipschitz increment (`validSubset_lipschitz_one`), and a **100% constructive, choice-free proof of the Carry-Free Supermultiplicative Product Theorem** (`carryFree_product_valid`: for all $k \ge 3, m \ge 1, v \ge 1$, $|A + 2mB| = |A|\cdot|B|$ and $A+2mB \subseteq [0, 2mv)$ is $k$-AP-free, using `% (2*m)` and `/ (2*m)` instead of `Classical.choose`!).
- **`Saturation.lean`:** Machine-checked proof of **Opposite Erdős #142** (`saturation_quadratic_bound`: $2N \le 2|A| + 3|A|(|A|-1)$ for every inclusion-maximal 3-AP-free subset $A \subseteq [0, N)$) and `saturation_16_ge_4`.
- **`FormalAudit.lean`:** Machine-checked red-team proofs of (1) the 1-line **tautological triviality exploit** of unconstrained `∃ f, r_k ~ f`, (2) exact equivalence for $k \ge 2$ and explicit divergence at $k = 0, 1$ between `OAI.Erdos3.APFree` and `FormalConjectures.Set.IsAPOfLengthFree`, and (3) cyclic $\mathbb{Z}/2\mathbb{Z}$ even-modulus divergence (`Def A` vs `Def B`).
- **`Reductions.lean` (`REDUCTION_ONLY`):** Machine-checked exact `Nat` dyadic telescoping identity, pigeonhole adjacent-ratio min-factor theorem (engine of $r_3/r_{65} \to 0$), monotone dense-grid squeeze theorem, plus `NonVacuity` and `AdversarialTests`.
- **`ExactWitnesses.lean`:** Machine-checked **exact saturation equality `s_3(16) = 4`** (`exact_s3_16_eq_4`), exact ternary Cantor crystal `C_3` of size 8 in `[0, 14)` blocking ALL of `[0, 27)` (`cantorCrystal14_blocks_all_27`), and constructive squared carry-free witness of size 64 in `[0, 392)` (`carryFree_cantor_squared`).
- **`NegativeTamperTest.lean`:** Live negative test verifying that the Lean 4.35.0 kernel rejects the deliberately false claim that `satWitness16` saturates `[0, 17)` with non-zero exit code.

*(See `CLAIMS.md` and `README.md` for verbatim `#print axioms` output and reproduction commands.)*
