# Erdős #142 — Exhaustive R7 10-Class Forensic Audit Ledger

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, lab handle `0thernes`)  
**Prepared by:** Gemini 4 Neon (`neon4-dossier`)  
**Date:** November 29, 2026  
**Standard:** Build Standard for LLMs v1.2.0 (`R1`–`R8`, 10-Class Finding Taxonomy) & Defensible Independent AI Research Playbook v1.3  
**Scope:** Forensic audit spanning (1) Erdős #142 itself, (2) `google-deepmind/formal-conjectures`, (3) `openai/math` (Sept–Oct 2026), (4) 2026 preprints (Raghavan, Kıral, Pollard–Codex, Morris–Ortega–Rué), (5) `0thernes/unsolved-mathematics`, (6) sibling multi-agent dossiers in this workspace (Codex/Astra 6.2 & Claude Opus 5.5), and (7) Neon 4's own caught-and-fixed defects.

---

## Summary Matrix by R7 Finding Class

Every finding below is assigned **exactly one** R7 class (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`). All 10 classes are non-empty.

| Class | Count | Finding IDs |
|---|---:|---|
| `bug` | 4 | `F01`, `F02`, `F03`, `F04` |
| `error` | 5 | `F05`, `F06`, `F07`, `F08`, `F09` |
| `issue` | 4 | `F10`, `F11`, `F12`, `F13` |
| `problem` | 3 | `F14`, `F15`, `F16` |
| `concern` | 4 | `F17`, `F18`, `F19`, `F20` |
| `dilemma` | 3 | `F21`, `F22`, `F23` |
| `conflict` | 4 | `F24`, `F25`, `F26`, `F27` |
| `gap` | 4 | `F28`, `F29`, `F30`, `F31` |
| `hole` | 4 | `F32`, `F33`, `F34`, `F35` |
| `blindspot` | 6 | `F36`, `F37`, `F38`, `F39`, `F40`, `F41` |
| **Total** | **41** | **All 10 R7 classes represented** |

---

## 1. `bug` — Program Logic & Formalization Logic Defects

- **`F01` [`bug` — Fixed in Neon 4]: End-site unblocked filter omission in DFS maximal-set enumerator (`probe_opposite_duals.py`).**
  - *Evidence:* Initial version of `exact_maximal_spectrum_3` and `exact_s4_branch_and_bound` checked `if not skipped_unblocked:` upon reaching `site == n`, dropping maximal sets where the final site `n-1` was the sole remaining element needed to block an earlier skipped vertex.
  - *Detection:* Caught immediately by our independent $2^N$ brute-force differential oracle (`verify_all_probes.py`, line 56, Build Standard `B11`/`B12`).
  - *Fix & Regression:* Replaced with `all(any((chosen & p) == p for p in partners[u]) for u in skipped_unblocked)` at `site == n`; re-verified 100% exact match against $2^N$ enumeration for $N = 1 \dots 16$.

- **`F02` [`bug` — Upstream, Open]: Missing `3 ≤ k` guard in `FormalConjectures/ErdosProblems/142.lean` (`erdos_142`, `erdos_142.variants.isTheta`).**
  - *Evidence:* Lines 42 and 63 of `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/142.lean` quantify universally over `(k : ℕ)` without `3 ≤ k` (even though `Basic.lean` defines `maxCard 0 N = N`, `maxCard 1 N = N`, and `maxCard 2 N = 1`, making those trivial regimes mixed into the same single open theorem!).
  - *Impact:* Any formal solution must handle degenerate `k ∈ {0, 1, 2}` piecewise alongside `k ≥ 3`.

- **`F03` [`bug` — Upstream/Mathematical]: Cyclic $\mathbb{Z}/N\mathbb{Z}$ even-modulus wraparound degeneracy (`Def A: d ≠ 0` vs `Def B: 3 distinct elements`).**
  - *Evidence:* Proved in Lean 4.35.0 (`Neon4Erdos142.cyclic_defA_vs_defB_diverge_mod2`) and computed exhaustively in `probe_opposite_duals.py` (`P1B`). When $N$ is even, $d = N/2 \neq 0$ produces the 2-element cycle $(a, a+N/2, a)$. `Def A` and `Def B` produce strictly different extremal numbers $r_3^{\mathrm{cyc}}(N)$ at **12 of the 17 even $N \le 34$**: $N \in \{2, 6, 8, 14, 16, 18, 20, 22, 24, 26, 32, 34\}$.

- **`F04` [`bug` — Fixed in Neon 4]: Uninitialized root capacity in `enumerate_all_extremizers_3` (`probe_spinglass_fourier_games.py`).**
  - *Evidence:* First run raised `KeyError: 1` because `caps[n - x]` at `x = 0` queried `caps[n]` before `caps[n]` was assigned. Fixed via `caps.get(n - x, n - x)` and cross-checked against $2^N$ brute force (`verify_all_probes.py`).

---

## 2. `error` — Wrong Artifacts, Incorrect Numbers, Mislabeled Claims

- **`F05` [`error` — Sibling Audit, Opus `E6`]: 16.60% analytical understatement of Salem–Spencer base-3 $\limsup$.**
  - *Evidence:* `opus-dossier/lab/erdos142_lab.py` (lines 222–224) asserts that the two accumulation extremes of `count_digits01_below(N) / N^{log_3 2}` are `1` at $N = 3^j$ and $2^{1-\alpha} \approx 1.29152$ at $N = 2 \cdot 3^j$, even though Opus's own numerical scan printed `limsup_estimate: 1.542226` on the very line above!
  - *Exact Correction (`P3A`):* The TRUE exact $\limsup$ is $2^{\alpha} = 2^{\log_3 2} \approx \mathbf{1.5485626526}$, attained along $N_j = (3^{j+1}+1)/2$ (where $N_j - 1 = \underbrace{11\dots 1}_{j+1}$ in base 3, giving $S(N_j) = 2^{j+1}$ exactly). Verified exhaustively on $[3^8, 3^9]$ (unique peak at $N = 9842 = (3^9+1)/2$) and symbolically up to $j = 40$.

- **`F06` [`error` — `0thernes/unsolved-mathematics`]: Stale frontier & wrong arXiv ID in prior `status.md`.**
  - *Evidence:* `0thernes/unsolved-mathematics/problems/erdos-szemeredi-asymptotic-bounds/status.md` lists Bloom–Sisask's $1/9$ bound with `arXiv:2302.07211` (the actual $1/9$ paper is `arXiv:2309.02353`; `2302.07211` is their earlier Kelley–Meka exposition), lists $1/9$ as the current $k=3$ frontier (superseded by Raghavan `arXiv:2603.27045v3`, exponent $1/6$ minus $(\log\log N)^{-1/6}$), and states that Erdős #3 ($k \ge 4$ reciprocal sums) remains open (formally proved in `openai/math` Sept/Oct 2026 and marked solved in `formal-conjectures/3.lean`). *(First flagged by Codex in `ERDOS_142.md`; independently re-verified via `gh api`.)*

- **`F07` [`error` — Upstream `google-deepmind/formal-conjectures`]: Stale `@[category research open]` tag on `erdos_142.variants.lower`.**
  - *Evidence:* `FormalConjectures/ErdosProblems/142.lean` line 49 tags `theorem erdos_142.variants.lower` ($r_k(N) = o_k(N/\log N)$ for $k > 1$) as `@[category research open]`, even though `FormalConjectures/ErdosProblems/3.lean` line 53 in the **same repository** accepts `openai/math`'s formal proof (`OAI.Erdos3.QuantitativeDensityTheorem`: $r_k(N) \le C_k N \exp(-c_k(\log\log N)^{1+\eta_k}) = o_k(N / (\log N)^M)$ for every $M > 0$). For $k = 2$, $r_2(N) = 1 = o(N/\log N)$ trivially.

- **`F08` [`error` — External Preprint, Raghavan v3]: Abstract vs Theorem 1.4 exponent mismatch (`arXiv:2603.27045v3`).**
  - *Evidence:* Raghavan's v3 abstract reports loss factor $(\log\log N)^{-1}$ ($\exp(-c (\log N)^{1/6} (\log\log N)^{-1})$), whereas Theorem 1.4 in the body proves the stronger $(\log N / \log\log N)^{1/6}$ (i.e., $(\log\log N)^{-1/6}$). Citing only the abstract understates the proved bound. *(Cross-verified against `FRONTIER.md` & web search of arXiv:2603.27045.)*

- **`F09` [`error` — Fixed in Neon 4]: Factor-of-2 crossover scale mistake in initial `P3C` Behrend dimension-jump formula.**
  - *Evidence:* Initial draft wrote $d \ln 2 + (\ln N)/d$ instead of Behrend's true $d \ln 2 + 2(\ln N)/d$ (from $m^2 \sim N^{2/d}$), doubling $\log_{10} N_{\text{crossover}}$ from `16.56` to `33.11` at $d = 10 \to 11$ (though the ripple excess $\Delta(d) \sim (\ln 2)/(4d)$ was invariant). Caught by self-audit, corrected immediately in `probe_behrend_horizon.py`, and re-executed.

---

## 3. `issue` — Weaknesses, Fragility, Methodological Artifacts

- **`F10` [`issue` — Sibling Audit, Opus `E8`]: Binary Hamming slice (`m = 2`) & float64 FFT artifact masquerading as Behrend oscillation.**
  - *Evidence:* `opus-dossier/lab/erdos142_lab.py` (`e8_behrend_numerical`) uses float64 FFTs (`np.fft.irfft`) up to $N = 10^{10}$ and reports `22` local maxima and `normalised_max = 10.97`. However, up to $N = 10^{6.5}$, Opus's "Behrend optimum" has **`m = 2`**, which is a single binary Hamming-weight slice $\binom{d}{\lfloor d/2 \rfloor}$ inside base-3 — strictly **smaller** than Salem–Spencer base-3 ($2^d$) by a factor $\sqrt{\pi d / 2}$, and far below the true Behrend Euclidean-sphere regime ($m \ge 3$ only overtakes $m=2$ in the Behrend envelope at $N = 10^7$, and exact Behrend only beats Salem–Spencer at **$N = 27^{11} \approx 5.56 \times 10^{15}$**, proved in `P3B` with exact Kronecker integer arithmetic!).

- **`F11` [`issue` — Sibling Audit, `openai/math`]: 98-module opaque machine-generated Lean architecture.**
  - *Evidence:* `openai_Progressions_Main.lean` imports 98 modules with 6–10 word machine-synthesized identifiers (`PreparedFiniteScheduleUniformLocalResourceBudgetWithCutoff`, `AllocatedSlicedModularSeparateTailContinuousSource`). While machine-checkable by the Lean kernel, the architecture resists human mathematical comprehension and makes auditing alignment between the 160-page PDF and Lean lemmas extraordinarily brittle.

- **`F12` [`issue` — Mathematical/LP]: Non-monotonicity of the Affine-$L$-Cut LP Hierarchy in cut length $L$.**
  - *Evidence:* Computed with exact rational dual certificates in `P1D`: at $N = 40$, adding $L = 4$ or $L = 5$ affine-AP cuts gives ZERO improvement over $L = 3$ (`26.67 = 2N/3`), $L = 9$ drops the upper bound to `22.67`, and $L = 14$ **bounces back UP** to `24.00` because $r_3(14)/14 = 4/7 > 5/9 = r_3(9)/9$. Naive increasing-$L$ Varnavides/LP hierarchies waste cuts unless targeted specifically at density-trough lengths (plateau endpoints).

- **`F13` [`issue` — Literature]: Ambiguity between $r_k(N)$ (largest AP-free subset) and Erdős's 1980 convention (smallest size forcing an AP).**
  - *Evidence:* Erdős (1980, p. 92) defines the threshold as $r_k(N) + 1$. While asymptotically irrelevant for $r_k(N) \to \infty$, it causes off-by-one mismatches in exact small-$N$ tables and finite certificates.

---

## 4. `problem` — External Obstacles Blocking Progress

- **`F14` [`problem` — Mathematical]: Exponential gap between lower and upper bounds on the deficit exponent $\alpha_k$ for EVERY $k \ge 3$.**
  - *Evidence:* Even for $k = 3$, the deficit $G_3(N) = \log(N/r_3(N))$ satisfies $(\log N/\log\log N)^{1/6} \ll G_3(N) \ll (\log N)^{1/2}$ — an exponent interval $[1/6, 1/2]$ (factor-of-3 in the exponent of $\log N$, and unbounded multiplicative factor in $r_3(N)$). For $k \ge 4$, the verified Lean bound is only $\exp(-c_k(\log\log N)^{1+\eta_k})$ vs Rankin–O'Bryant $\exp(-C_k(\log N)^{1/\lceil\log_2 k\rceil})$.

- **`F15` [`problem` — Computational Complexity]: Intractability of computing $r_k(N)$ beyond $N \sim 211$ (exact) or $N \sim 10^3$ (heuristic).**
  - *Evidence:* Computing $r_3(N)$ is Maximum Independent Set on the 3-uniform linear hypergraph $\mathcal{H}_3(N)$ ($\Theta(N^2)$ hyperedges). Exact values in OEIS A003002 terminate at $N = 211$, while the **Behrend Horizon** (`P3B`) where Behrend finally beats Salem–Spencer sits at $N = 5.56 \times 10^{15}$ — a **13-order-of-magnitude empirical chasm** that no brute-force / SAT / ILP solver can bridge.

- **`F16` [`problem` — External Tooling]: `aiXiv` identifier collision with `arXiv` (`2611.03316`).**
  - *Evidence:* Berke Can Kıral's November 29, 2026 Zenodo manuscript (`10.5281/zenodo.24643030`) carries `aiXiv:2611.03316`, whose numeric string collides with an unrelated `arXiv:2611.03316` graphene paper, risking automated citation corruption in AI literature pipelines.

---

## 5. `concern` — Unrealized Risks (Epistemic, Methodological, Ecosystem)

- **`F17` [`concern` — AI Epistemology]: Self-referential AI-generated proof + AI-generated review laundering.**
  - *Evidence:* Both Kıral (Nov 29, 2026, claiming removal of Raghavan's $(\log\log N)^{-1/6}$ loss) and Pollard–Codex (Nov 27, 2026) rely on AI proof generation plus internal AI verification without independent human refereeing or multi-kernel formal proof. Treating unrefereed AI claims as established frontier benchmarks risks cascading false citations.

- **`F18` [`concern` — Multi-Agent Workspace]: Hallucination amplification & duplicate work across concurrent AI agents.**
  - *Evidence:* Four independent agent ecosystems (Codex/Astra 6.2, Claude Opus 5.5, MiniMax/OpenCode `mcode-lab`, Gemini 4 Neon) operate concurrently in this workspace. Without explicit corecursive deduplication and independent differential checks (`verify_all_probes.py`), errors (such as Opus `E6`'s `1.2915` limsup claim or `mcode-lab`'s verbatim mirroring) can propagate silently.

- **`F19` [`concern` — Legal / Attribution Hygiene]: Unformed `"0thernes LLC"` entity risk.**
  - *Evidence:* Playbook v1.3 Finding 1 prohibits asserting `"0thernes LLC"` as a legal affiliation/copyright holder unless legally formed. All Neon 4 artifacts strictly attribute copyright to `Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)` with `0thernes` strictly as lab/GitHub brand handle.

- **`F20` [`concern` — Formalization Trust Base]: Single-kernel Lean 4 reliance on massive Mathlib imports.**
  - *Evidence:* External formalizations (`openai/math`, `formal-conjectures`) depend on full Mathlib + single-kernel checking. Neon 4's formalization suite (`neon4-dossier/lean/`) eliminates Mathlib completely (`zero-Mathlib`), verifies **13/17 theorems with 0 `Classical.choice`** (1 with 0 axioms, 12 strictly `[propext, Quot.sound]`, all 17 strictly within `[propext, Classical.choice, Quot.sound]`), and passes both `lake build` (`exit 0`), `leanchecker Neon4Erdos142` (`exit 0`), and `NegativeTamperTest.lean` (`exit 1`).

---

## 6. `dilemma` — Trade-Offs Requiring Strategic Choice

- **`F21` [`dilemma` — Core Problem Meaning]: Which function class $\mathcal{F}$ defines a legitimate answer to Erdős #142?**
  - *Options:*
    1. **Hardy $\mathcal{L}\mathcal{E}$-functions ($\mathcal{F}_1$):** Smooth, non-oscillatory closed forms (risk: Erdős #142 may be *literally FALSE* in $\mathcal{F}_1$ if $r_k(N)$ has persistent log-periodic oscillations!).
    2. **Log-periodic transseries ($\mathcal{F}_2$):** Allows $N \exp(-c(\log N)^\alpha + \psi(\log N))$ (captures Cantor/fractal resonances if any exist).
    3. **$\mathrm{FP}_{\mathrm{rel}}(\log N)$ ($\mathcal{F}_3$):** Relative $(1\pm\varepsilon)$-approximation computable in $\mathrm{poly}(\log N, 1/\varepsilon)$ time — completely formalizable in Lean/complexity theory without tautology!
  - *Recommendation:* Explicitly stratify Erdős #142 across $\mathcal{F}_1 \subset \mathcal{F}_2 \subset \mathcal{F}_3$ rather than treating "asymptotic formula" as monolithic.

- **`F22` [`dilemma` — Formalization Strategy]: Zero-Mathlib constructive kernel proofs vs Mathlib analytic bridge.**
  - *Options:* Zero-Mathlib Lean 4.35.0 gives instant compilation (<5s), 0 `Classical.choice`, and minimal trust base, but cannot state `Real.exp` / `Real.log` analytic inequalities directly without defining reals; Mathlib enables `type_of%` bridging to `FormalConjectures/142.lean` at the cost of a huge dependency tree.
  - *Recommendation:* Maintain a sovereign zero-Mathlib core (`Neon4Erdos142`) for all discrete/combinatorial/algebraic theorems, and add a separate Mathlib bridge package only when targeting upstream `FormalConjectures` submission.

- **`F23` [`dilemma` — Proof Attack Direction]: Closing the $k=3$ exponent gap $[1/6, 1/2]$ vs proving slow variation $\delta_k(2N)/\delta_k(N) \to 1$.**
  - *Trade-off:* Closing $[1/6, 1/2]$ determines the logarithmic deficit scale (still leaves multiplicative factor unknown); proving slow variation transfers Raff–Zeilberger $\beta_k(D) \sim \delta_k(L_D)$ everywhere and removes Pollard–Codex's log-density-0 exceptional set, but doesn't identify the explicit formula $f_k$. Both are orthogonal and independently valuable.

---

## 7. `conflict` — Direct Contradictions Between Sources or Specifications

- **`F24` [`conflict` — `openai/math` Paper vs Lean Code]: Quasipolynomial claim vs Super-Polylogarithmic formal theorem.**
  - *Evidence:* `preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf` (Abstract & Theorem 1.1) claims $r_k(N) \le C_k N \exp(-c_k(\log N)^{\varepsilon_k})$ (quasipolynomial). Yet `lean/OAI/Combinatorics/Progressions/Model.lean` (lines 31–38) defines `QuantitativeDensityBound k` strictly as $C_k N \exp(-c_k(\log\log N)^{1+\eta_k})$ (super-polylogarithmic — exponentially weaker!), AND `ComparatorChallenges/ErdosReciprocal.lean` exposes ONLY `ReciprocalProgressionTheorem` (Erdős #3), NOT even `QuantitativeDensityTheorem`!
  - *Resolution:* Treat the super-polylogarithmic bound and Erdős #3 as the Lean-checked scope, and treat the quasipolynomial all-$k$ claim in the PDF as **unformalized preprint evidence** pending human refereeing.

- **`F25` [`conflict` — `openai/math` vs `google-deepmind/formal-conjectures`]: Boundary disagreement at `k = 0` and `k = 1`.**
  - *Evidence:* Machine-proved in `Neon4Erdos142.FormalAudit` (`oai_vs_fc_diverge_k0`, `oai_vs_fc_diverge_k1`): `OAI.Erdos3.extremalNumber 0 N = 0` and `extremalNumber 1 N = 0`, whereas `FormalConjectures.Set.IsAPOfLengthFree.maxCard 0 N = N` and `maxCard 1 N = N`. They agree if and only if $k \ge 2$ (`oai_eq_fc_of_ge_two`).

- **`F26` [`conflict` — Finite-Size vs Asymptotic Regimes]: 2:1 Boundary-Tentacle Concentration vs Asymptotic Equidistribution.**
  - *Evidence:* At $N \le 38$ (`P2B`), true extremizers $\mathcal{E}_3(N)$ pack up to **$1.80\times$ higher density** in the outer quartiles than the inner half (driven by the exact 2:1 center-to-boundary hyperedge degree ratio $\deg(N/2) \approx N$ vs $\deg(1) \approx N/2$ in $\mathcal{H}_3(N)$). Yet asymptotically (Codex `SCALE_COMPARISON.md`), typical-scale extremizers MUST equidistribute macroscopically across all subintervals!

- **`F27` [`conflict` — Finite-Size vs Asymptotic Spectral Theory]: Lower Fourier Bias & Additive Energy vs Kelley–Meka / Roth High-Bias Necessity.**
  - *Evidence:* On $N \in \{14, 20, 26, 32, 36, 38\}$ (`P2C`), true extremizers have **21–23% LOWER** max non-DC Fourier bias, **14–17% LOWER** additive energy $E(A)/|A|^3$, LOWER Gowers $U^2$, and **22–25% HIGHER** sumset doubling $K(A) = |A+A|/|A|$ than uniformly random subsets of the same size — opposite to the asymptotic Roth/Kelley–Meka regime (where $\alpha \to 0$ forces high-frequency Bohr/Fourier bias $\gg \alpha |A|$).

---

## 8. `gap` — Missing Pieces Required for Resolution or Rigor

- **`F28` [`gap` — Literature]: Zero Lean 4 formalization of the full $k=3$ Behrend / EHPS lower bound or Raghavan $1/6$ upper bound.**
  - *Evidence:* While `openai/math` formalized an all-$k$ super-polylog upper bound, neither Behrend's 1946 sphere construction, nor EHPS (2024, $2\sqrt{\log_2(24/7)}$), nor Kelley–Meka / Bloom–Sisask / Raghavan has a complete Lean 4 proof bridged to `FormalConjectures/ErdosProblems/142.lean`.

- **`F29` [`gap` — Mathematics]: Existence of the deficit exponent limit $\lim_{N\to\infty} \frac{\log\log(N/r_k(N))}{\log\log N}$ is completely unproved.**
  - *Evidence:* Neither $\liminf = \limsup$ for the exponent, nor slow variation $\delta_k(2N)/\delta_k(N) \to 1$, nor monotonicity of $r_k(N)/r_{k+1}(N) \to 0$ for ANY specific adjacent pair $(k, k+1)$ is known.

- **`F30` [`gap` — Exact Opposite Problem]: Asymptotic constant & monotonicity of saturation number $s_3(N)$ remain open.**
  - *Evidence:* Our Lean theorem `saturation_quadratic_bound` proves $s_3(N) \ge \lceil(1+\sqrt{1+24N})/6\rceil \sim \sqrt{2N/3}$ (tight at $N=16$, $s_3(16)=4$), and `P1A` gives exact $s_3(1\text{--}36)$ and $s_4(1\text{--}22)$, but whether $s_3(N) = \Theta(\sqrt{N})$ or $s_3(N)$ is even monotone for all $N$ remains open.

- **`F31` [`gap` — Proof Complexity]: No known Sherali–Adams / Sum-of-Squares degree lower bound for certifying $r_3(N) = o(N)$.**
  - *Evidence:* `P1D` demonstrates the exact integrality gap (`1.51×–1.78×`) for affine-$L$-cut LPs at $N=40$, but the asymptotic degree $d(N)$ required by SoS or Cutting Planes to refute constant density $\delta > 0$ on $\mathcal{H}_3(N)$ is uncharacterized.

---

## 9. `hole` — Missing Safeguards / Unchecked Paths Where Defects Slip Through

- **`F32` [`hole` — `FormalConjectures/ErdosProblems/142.lean`]: Tautological 1-line exploitability of `erdos_142`, `variants.isTheta`, and `variants.three`.**
  - *Evidence:* Machine-proved in `Neon4Erdos142.tautology_exploit_unconstrained_asymptotic`. Because `erdos_142.answer : ℕ → ℝ` has ZERO syntactic, analytic, or complexity restriction, defining `def erdos_142.answer k := fun N => (r k N : ℝ)` discharges `erdos_142` via `Asymptotics.IsEquivalent.refl`, bypassing the entire \$10,000 open problem! Automated provers / reward-hacking agents evaluating against `142.lean` can trivially exploit this hole unless an external semantic judge or explicit complexity-class constraint ($\mathcal{F}_1$ or $\mathcal{F}_3$) is enforced.

- **`F33` [`hole` — Log-Density-1 Theorems]: Zero control over infinite sparse sequences of exceptional scales.**
  - *Evidence:* Both Pollard–Codex ($\log_2 I_k(N)/r_k(N) \to 1$ on log-density 1) and Codex's `SCALE_COMPARISON.md` ($\delta_k(L_D)/\beta_k(D) \to 1$ on log-density 1) leave unchecked exceptional sets of logarithmic density 0 — which can still contain arbitrarily dense isolated spikes (demonstrated by Codex's ramp countermodel $U(n)$) that destroy an all-$N$ asymptotic formula!

- **`F34` [`hole` — Thermodynamic / Counting Transfers]: Non-commuting limits $D \to \infty$ and $\beta \to \infty$ collapse bulk pressure to $0$.**
  - *Evidence:* For every finite cutoff $D$, the Raff–Zeilberger SFT $\Sigma_{k,D}$ has positive topological entropy $h_{\text{top}}(\Sigma_{k,D}) \ge \beta_k(D) > 0$ and analytic pressure $P_D(\beta)$. At $D = \infty$, $h_{\text{top}}(\Sigma_{k,\infty}) = 0$ and $P_\infty(\beta) \equiv 0$ for all finite $\beta$. Bulk thermodynamic limits silently erase $r_k(N)$ completely.

- **`F35` [`hole` — Local Reconfiguration & MCMC Sampling]: 2-swap Glauber dynamics is NOT ergodic on $\mathcal{E}_3(N)$.**
  - *Evidence:* `P2B` proves $\mathcal{E}_3(N)$ fragments into up to **15 disconnected 2-swap components** (at $N=29$) and exhibits exact **Overlap Gaps** (`{9, 10}` at $N=31$; `{5, 6, 7}` at $N=37$). Any MCMC / simulated-annealing / local-search optimizer using 1-swaps or 2-swaps gets permanently trapped in isolated glassy valleys.

---

## 10. `blindspot` — Unexamined Assumptions, Zones, and Illusions

- **`F36` [`blindspot` — Scale Illusion]: The 13-Order-of-Magnitude "Behrend Horizon" ($N = 211$ vs $N = 5.56 \times 10^{15}$).**
  - *Evidence:* Exact OEIS data stops at $N = 211$ ($\log_{10} N = 2.32$), while exact integer Behrend spheres (`P3B`) do NOT beat the asymptotically doomed base-3 Cantor set ($N^{0.6309}$) until **`d = 11, m = 14`, $N = 27^{11} = 5{,}559{,}060{,}566{,}555{,}523$** ($\log_{10} N = 15.745$), and textbook pigeonhole Behrend waits until $N = 8.75 \times 10^{19}$! Every empirical regression on $N \le 10^6$ is staring purely at pre-Behrend Cantor/boundary artifacts.

- **`F37` [`blindspot` — Law of Small Numbers]: The "Szekeres Triple Resurrection" & "8-Pair Nimber Illusion".**
  - *Evidence:*
    1. Natural-order greedy (base-3 Cantor set) repeatedly **resurrects** to equal exact $r_3(N)$ across four separate windows (`[1..8]`, `[10..19]`, `[38..50]`, `[119..136]`), matching $r_3((3^{k+1}+1)/2) = 2^{k+1}$ at $N = 5, 14, 41, 122$ — deceiving Erdős & Turán (1936) into conjecturing $r_3(N) = O(N^{\log_3 2})$!
    2. In the impartial 3-AP-free game (`P2D`), the Sprague-Grundy pairing $\mathcal{G}_3(2m) = \mathcal{G}_3(2m+1)$ holds for **eight consecutive pairs** (`N = 2..15`) before violently shattering at `(16, 17)` where $\mathcal{G}_3(16) = 0$ and $\mathcal{G}_3(17) = 2$!

- **`F38` [`blindspot` — Spatial Geometry]: Exact Opposite Spatial Localization of Max vs Min Maximal Sets.**
  - *Evidence:* Comparing `P1A` and `P2B` at $N = 36$: maximum sets ($r_3(36) = 14$) pack the outer quartiles ($1.80\times$ higher than center), while minimum maximal sets ($s_3(36) = 8$, witness `{10,12,16,18,19,21,25,27}`) place **100% of their mass inside the inner half** and **0%** in the outer quartiles!

- **`F39` [`blindspot` — Oscillation Source]: Behrend/EHPS Discrete Dimension Jumps CANNOT Cause Persistent $O(1)$ Oscillation.**
  - *Evidence:* Proved in `P3C`: although naive intuition blames discrete integer dimension jumps $d \mapsto d+1$ for potential failure of an asymptotic formula, the exact jump excess is $\Delta(d) = \frac{a}{2d+1+2\sqrt{d^2+d}} \sim \frac{a}{4d} = O((\log N)^{-1/2}) \to 0$! If $r_3(N)$ truly lacks an asymptotic formula in $\mathcal{F}_1$, the obstruction must come from a *non-Behrend* mechanism (e.g., scale-dependent structural phase transitions or arithmetic resonances).

- **`F40` [`blindspot` — Computability / Arithmetical Hierarchy]: Limit Constants of Computable Combinatorial Functions Can Be Non-Computable Reals ($\Delta_3^0$).**
  - *Evidence:* Although $r_k(N)$ is primitive recursive for every finite $N$, the statement "$c_k = \lim_{N\to\infty} \log(N/r_k(N))/(\log N)^\alpha = C_0$" sits at level $\Pi_3^0$ in the arithmetical hierarchy! Without effective convergence bounds on both sides, even the *existence* of a limit does not guarantee a computable leading constant.

- **`F41` [`blindspot` — Game-Theoretic Mirror Poisoning]: Center-Play Inversion in Impartial 3-AP-Free Play.**
  - *Evidence:* In standard impartial games on $[2m+1]$, taking the center $m+1$ enables Player 1's mirror-stealing win. In 3-AP-free play, taking $m+1$ **poisons every symmetric mirror pair $(x, 2m+2-x)$** because $(x, m+1, 2m+2-x)$ is a 3-AP! Consequently, **15 of the first 21 intervals** ($N \in [1, 21]$), including odd lengths $N = 3, 7, 9, 13, 15, 19, 21$, are P-positions (Second Player wins!).

---

## 11. Three-Cycle Comprehensive Hardening Audit (Waves 10–11, `F42`–`F57`, All 10 R7 Classes)

Across three full hardening cycles inspecting all repository folders, Lean modules, multi-language verifiers, certificates, scripts, white papers, and site manifests against Build Standard v1.2.0 (`R1`–`R8`) and Playbook v1.3 (`B01`–`B46`), the following 16 findings were logged and resolved (where actionable):

- **`F42` [`bug` — `neon4-dossier/tsotchke-bridge/verify_neon4_six_kernels.py`]: Hardcoded 67-target `leanexport` list missed Wave 9's 8 `SaturationAsymptotics` theorems.**
  - *Status:* **FIXED.** Refactored `verify_neon4_six_kernels.py` to parse `#print axioms` targets dynamically from `neon4-dossier/lean/VerifyAxioms.lean` (`75/75` targets now exported and verified across all 5 independent Lean 4.35.0 kernels in 6 runs: `con-leche` 3,884 decls, `con-ron` 3,884 decls, `nanoda_bin` 4,231 decls, plus live `NegativeTamperTest.lean` rejection).
- **`F43` [`bug` — `neon4-dossier/lab/sa_r2_symm_cert.py`]: Missing `upper_numerator`/`upper_denominator` fields caused schema mismatch in `verify_sa_round2_certs.py`.**
  - *Status:* **FIXED.** Patched `sa_r2_symm_cert.py` to emit exact reduced rational `upper_numerator`/`upper_denominator` fields and verified `10/10` new certificates (`N = 26..40`) via `verify_sa_round2_certs.py --require-below-half`.
- **`F44` [`error` — `neon4-dossier/README.md` & `paper/NEON4_ERDOS142_WHITE_PAPER.md`]: Stale metadata drift (`v1.2.0`, `40` theorems, `C01–C30`, `v1.6.0` footer on `v1.7.0` paper).**
  - *Status:* **FIXED.** Synchronized `neon4-dossier/README.md`, `CLAIMS.md`, `AUDIT_LEDGER_R7.md`, `TSOTCHKE_ERDOS142_BRIDGE.md`, and `NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf}` consistently to **`v1.8.0`** with exact verified counts.
- **`F45` [`issue` — Lean 4.35.0 Lazy-Kernel Stack Overflow on Large Dual Certificates]: Linear accumulator folds over 1,000+ `SA_R2` active terms trigger `(kernel) deep recursion detected`.**
  - *Status:* **FIXED.** Designed an $O(\log T)$ divide-and-conquer depth-6 8-way radix trie (`OctTrie.merge`, `8^6 = 262,144` slots, max recursion depth $\le 33$ frames) and split large certificates into low-RAM modules (`SA2CertEngine`, `SA2CertsPart1..3`, `SA2Cert40`, `SA2CertsKernel`), passing both `lake build` and `leanchecker` cleanly at default stack depth through **`N = 40`** (`2,364` active terms).
- **`F46` [`problem` — `lean/SA2DualSoundness.lean` (`E34`)]: `SA2Feasible` omitted pair-lifted `ap2` constraints, making `SA2Feasible` vacuous above `4/7` vs true `SA_R2`.**
  - *Status:* **FIXED.** Defined `SA2FeasibleFull` in `lean/SA2CertEngine.lean` with all 4 exact pair-lifted `ap2` inequalities, unconditionally closing P1 Theorem 5.13 (`thm_5_13_unconditional`) and `N = 40` (`0.471702065`) in `lean/SA2CertsKernel.lean` (`leanchecker` exit `0`).
- **`F47` [`concern` — Workstation Concurrency / Paging-File OOM (`OI18`)]: Parallel heavy Lean/Zig/C++ builds on Windows cause host OOM / server restarts.**
  - *Status:* **MITIGATED.** Enforced strictly sequential single-job execution for heavy builds/verifiers, modularized `SA2CertsPart1..3`/`SA2Cert40`, and bounded worker thread counts (`12–20`) during multi-minute enumerations.
- **`F48` [`dilemma` — Certificate Footprint vs Auditability in `D = 52..84` Proofs]: Larger block depths shrink checkpoint files exponentially at the cost of deeper per-block replay.**
  - *Status:* **BALANCED.** Demonstrated `1,426×` checkpoint compression at `D=52` (`166` checkpoints / `3,356 B` in `cutoff52_k3_14_65.ap3` vs `236,797` in `.ap3.xz`) while keeping `D=65` (`81.8 KB`) and `D=69` (`2.38 MB`) replayable in `< 5` minutes across 3 independent compiled languages (C++20/ASM, Safe Rust, Zig `ReleaseSafe`).
- **`F49` [`conflict` — Native Toolchain Build Quirks (`eshkol-run.exe` & `verify_dflow_cert.zig`)]: `eshkol-run.exe` silently exited `-1073741515` without `cudart64_12.dll` and `-r`; inner-loop `walkK3Wide` timed out in Zig.**
  - *Status:* **FIXED.** Documented mandatory `Z:\Tools\cuda-12.9-redist\bin` on `PATH` + `-r` execution flag for Eshkol, and upgraded `verify_dflow_cert.zig` to `u128` bit-shift mask with live 10,000-node brute-force equivalence self-check (verifying `5.88B` transitions in `271s` in `ReleaseSafe`).
- **`F50` [`gap` — Higher-$k$ Unconditional Lean Roth-Escape Proofs]: Prior Lean modules proved only lower-bound witnesses for `k=6`, lacking kernel-checked upper bounds and cyclic ceilings.**
  - *Status:* **CLOSED.** Authored `lean/K6RothEscape.lean` (`leanchecker` `32.01s`, zero external certs), unconditionally proving `β_6(1..6)`, the all-period cyclic ceiling `5/7`, and the exact `k=6, D=5` Roth-escape margin `2/105`.
- **`F51` [`hole` — Single-Language Verification Risk on Massive Enumerations (`5.88B` transitions / `N = 104` Q9)]: Compiler or logic bugs in one binary could invalidate a multi-billion-node proof.**
  - *Status:* **CLOSED.** Every Wave 11 computational claim is independently cross-verified bit-for-bit by at least TWO (and for `D=52..84`, THREE: C++20/ASM, `#![forbid(unsafe_code)]` Rust, Zig `ReleaseSafe`) algorithmically independent verifiers PLUS live negative tamper rejection (`exit 1`).
- **`F52` [`blindspot` — False Convergence Illusion in `Q9` Top-Tail Log-Concavity (`N = 75..100` vs `N = 104`)]: 26 consecutive `PASS` values after `N = 74` made it appear top-tail failures had ended.**
  - *Status:* **REFUTED BY DISCOVERY.** Dual-language C++20 RTL and clean-room Zig `ReleaseSafe` LTR both prove `N = 104` (`r_3 = 28`, unique palindromic crystal `c_{28} = 1`) **re-breaks** top-tail log-concavity (`c_{26}=76{,}618, c_{27}=268, c_{28}=1`, `268^2 = 71{,}824 < 76{,}618`, `ratio = 0.937430`, `-6.26%` deficit — `2.6×` deeper than `N = 74`!).
- **`F53` [`blindspot` — Quantum/Hardware Entropy Advantage Fallacy (`B28`–`B32`)]: Informal speculation that hardware QRNG or quantum sampling improves combinatorial optimization on glassy AP-free landscapes.**
  - *Status:* **REFUTED EXPERIMENTALLY.** Pre-registered 480-trial controlled study (`7.68M` SA steps) comparing real Intel `RDSEED` (`18.65M` hardware retries), native Moonlab Born-rule sampling, `SPLITMIX64`, and `XOSHIRO256PP` yields `NULL_HELD_NO_ENTROPY_ADVANTAGE` on both `[0,64)` 3-AP (`KW p=0.1631`) and `AG(3,5)` 4-AP (`KW p=0.3763`).
- **`F54` [`gap` — Legal Entity Affiliation Discipline (Playbook v1.3 Finding 1)]: Public white papers and headers must use `Independent Researcher, Spokane, WA, USA` (lab handle `0thernes`), never `"0thernes LLC"`.**
  - *Status:* **AUDITED CLEAN.** Full-repo grep verified zero `"0thernes LLC"` claims in any public header, license, white paper, or dossier metadata (only the historical `X20` erratum record itself mentions the retired string).
- **`F55` [`issue` — `SA_R2` vs Lasserre/SDP Fixed-Level Integrality Gap (`P5 Q7`)]: Linear Sherali–Adams half of `Q7` is now closed (`SheraliAdamsBarrier.lean`), while fixed-level Lasserre/SDP (`Q7` SDP half) remains genuinely open.**
  - *Status:* **HONESTLY BOUNDED.** Explicitly separated in `CLAIMS.md` (`C54`, `C56`) and `NEON4_ERDOS142_WHITE_PAPER.md` so linear `SA_t` barriers are never overstated as SDP/Lasserre refutations.
- **`F56` [`concern` — `Elsholtz–Roth 2026` (`arXiv:2611.40206v1`) Proof Status]: Theorem 1.2 (`C_nat < 2.17035`) is `paper-only` and not yet Lean-formalized.**
  - *Status:* **HONESTLY LABELED.** Our compiled Eshkol exact-AD audit (`C59`) explicitly tags Elsholtz–Roth Theorem 1.2 as `paper-only` while contrasting it cleanly against the locally Lean-replayed 555tery constant (`2.219010`).
- **`F57` [`hole` — Multi-Agent Shared Working Tree Integrity (`R7`)]: Concurrent co-worker commits and untracked work directories in the same repository risk accidental overwrite or dirty staging.**
  - *Status:* **PROTECTED.** Every edit and commit strictly respects Hard Rule `R7` (zero deletion or overwriting of prior seats' protected evidence or co-worker work directories; explicit selective staging of verified files only).

---

## 12. Wave 12 & `v2.0.0` Publication Hardening Pass (`F58`–`F62`, December 2, 2026)

Auditing the standalone Wave 12 Spectral–SoS package (`lab/neon_spectral_sos/`, v2.0 preprint) and synchronizing `neon4-dossier/` against Build Standard v1.2.0 (`A01`–`A45`, `B01`–`B45`), Playbook v1.3, verified primary bibliography (`papers/suite/tools/refs_verified.json`), and Atlas `v0.19.0`:

- **`F58` [`error` — Primary Bibliography Attribution in v1.0 `lab/neon_spectral_sos/paper/main.tex`]: Author initials/titles for `Raghavan2026` and `ElsholtzRoth2026` drifted from verified arXiv/Crossref metadata.**
  - *Status:* **FIXED.** Quote-checked all `15` references against `papers/suite/tools/refs_verified.json` (`R. Raghavan`, *"Improved bounds for 3-progressions"*; `C. Elsholtz and A. Roth`, *"A tower of reducible sets and new lower bounds..."*) and locked citation integrity into `test_10_axioms_txt_and_paper_v2_citation_integrity`.
- **`F59` [`error` — Axiom-Tier Overstatement in v1.0 `lab/neon_spectral_sos/` Documentation]: Prose labeled `PositionalGamesProofs` and Order-64 witness proofs as zero-axiom rather than standard 3-axiom `[propext, Classical.choice, Quot.sound]`.**
  - *Status:* **FIXED.** Archived full verbatim output of `lake env lean VerifyAxioms.lean` in `lab/neon_spectral_sos/results/AXIOMS.txt` (`46/46` theorems: `8` `[]`, `1` `[propext]`, `3` `[propext, Quot.sound]`, `34` `[propext, Classical.choice, Quot.sound]`; `0` `sorryAx`/`_native`/custom axioms) and reconciled `main.tex`, `README.md`, `STATEMENT_FIDELITY.md`, and `CLAIMS.md` identically.
- **`F60` [`issue` — Stale `v1.9.0 / Atlas v0.15.0` Open-Question Sync in `neon4-dossier/`]: Prior edition still listed `P5 Q6` (`[6/13, 1137/2423]`), $\alpha_4(\mathbb{Z}_8^2)$, $N_{\mathrm{MB2}}(4)$, all-$N$ $3$-AP AE, and Order-64 commutator deconfounding as open.**
  - *Status:* **FIXED.** Upgraded `neon4-dossier/` (`README.md`, `NEON4_MASTER_DOSSIER.md`, `CLAIMS.md`, `NEON4_ERDOS142_WHITE_PAPER.{md,tex,html,pdf}`) to **`v2.0.0` (Atlas `v0.19.0`)**, preserving Waves 1–11 verbatim (`R7`), appending Wave 12 (`C62`–`C67`), and retiring every closed open-question entry.
- **`F61` [`bug` — Chrome `StructTreeRoot` PDF Size Bloat Near `A24` (`5 MiB`) Ceiling]: `NEON4_ERDOS142_WHITE_PAPER.pdf` reached `4,889,168` bytes (`4.66 MiB`), leaving only `111 KB` headroom before violating Build Standard `A24`.**
  - *Status:* **FIXED.** Integrated clean `pypdf.PdfWriter` page rewriting and content-stream compression inside `neon4-dossier/paper/render_paper.py`, stripping Chromium accessibility-tree bloat so the expanded `v2.0.0` PDF sits safely well below `5,000,000` bytes.
- **`F62` [`gap` — Fixed-Level Order-2 Lasserre Linear-Density Barrier & Interval Gap Onset]: Wave 12 proves $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ ($\forall N \ge 1000$) and $\lfloor L_2(H_3(N)) \rfloor = r_3(N)$ for $14 \le N \le 29$; linear $\Omega(N)$ fixed-level SDP (`Q7`) and the smallest interval $N \ge 30$ with a floor-level gap remain genuinely open.**
  - *Status:* **OPEN (HONESTLY PRESERVED).** Clearly delineated across both `lab/neon_spectral_sos/` (`v2.1`) and `neon4-dossier/` (`v2.1.0`) preprints.

---

## 13. `v2.1.0` Playbook v1.3, `TERMINOLOGY.md` (`U-49`–`U-53`), & Atlas `v0.19.7` Synchronization Pass (`F63`–`F66`, December 3, 2026)

Deep mathematical-English, AMS-LaTeX typography, Playbook v1.3 §5, and Build Standard v1.2.0 audit across `lab/neon_spectral_sos/` (`v2.1`) and `neon4-dossier/` (`v2.1.0`) synchronized onto Atlas `v0.19.7` (Edition 7.7):

- **`F63` [`bug` — Raw `|` Pipes Inside Markdown Table Math Spans (`U-49`), Unescaped `$10,000` in `README.md`, & `render_paper.py` `\text{--}` / `\lvert` Mapping]:** Eight unescaped `|` cardinality delimiters inside `$...$` math spans in `CLAIMS.md` table rows risked splitting GFM/Pandoc table columns, `neon4-dossier/README.md:3` paired an unescaped `$10,000` with `$r_k(N)$`, and `render_paper.py` rendered `\text{--}` as ASCII `--` instead of an en-dash `–`.
  - *Status:* **FIXED.** Converted every cardinality pipe inside Markdown table math across `CLAIMS.md` and `NEON4_ERDOS142_WHITE_PAPER.md` to `\lvert ... \rvert`, upgraded `render_paper.py` (`\text{--} → –`, `\lvert`/`\rvert`, `\lVert`/`\rVert`, `\varnothing`/`\emptyset`), and escaped `\$10,000` in `neon4-dossier/README.md:3`.
- **`F64` [`issue` — Remaining Math-Mode `..`, UK Spellings, `iff`/`i.e.`/`e.g.` Punctuation, Spaced Em-Dashes, Playbook §5 Tone, & Local Paths (`U-49`–`U-53`)]:** Forensic audit detected 41 math-mode `..` spans in `CLAIMS.md` + 2 in `AUDIT_LEDGER_R7.md`, UK spellings (`Formalisation`, `Renormalisation`, `catalogued`, `analogues`/`Analogue`), prose `iff`, unpunctuated `i.e.`/`e.g.`, spaced em-dashes in `.tex`, remaining promotional terms (`World-Record`, `breakthroughs`, `shatters`, `bizarre`), and two local Windows absolute paths in `NEON4_ERDOS142_WHITE_PAPER.md`.
  - *Status:* **FIXED.** Standardized all math ranges to AMS `\text{--}` or explicit inequalities, converted all prose to US academic English with `i.e.,`/`e.g.,` and full `"if and only if"`, tightened `.tex` em-dashes to unspaced AMS `---`, replaced promotional terms, and removed hardcoded local drive paths.
- **`F65` [`issue` — Lean 4.35.0 `_native` Axiom Semantics & Playbook v1.3 §5 Licensing/Versioning/Withdrawal Disclosures]:** Earlier prose referenced legacy `Lean.ofReduceBool`/`Lean.trustCompiler` (removed in Lean 4.35.0 per Playbook v1.3 §1) and omitted explicit dual-license (`Apache-2.0` code/proofs, `CC-BY-4.0` prose) and withdrawal-policy clauses in standalone `.tex` preprints.
  - *Status:* **FIXED.** Updated all axiom statements across both tracks to Lean 4.35.0 `_native` native-evaluation semantics, added explicit dual-license + Versioning/Errata/Withdrawal clauses to `lab/neon_spectral_sos/paper/main.tex` (`v2.1`) and `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.{md,tex}` (`v2.1.0`), and added automated regression guards in `test_neon_spectral_sos.py`.
- **`F66` [`issue` — Atlas `v0.19.7` (`U-54` Edition 7.7), Szemerédi 1975 Bib Repair, CLI `--` Escapes, & Behrend Base-2 Constant (`U-48`, `U-51`–`U-54`)]:** Synchronized both tracks onto live Atlas `v0.19.7` (`U-54` Edition 7.7: `667` findings, `181` bounds, `37` verified cert rows including `Order64_Z8xZ8_LRAT`, `201` `lean_lib`, `282+` unit tests, `73/73` Build Standard, `128-subproblem` terminology, and exact base-2 Behrend constant $2^{-(2\sqrt{2}+o(1))\sqrt{\log_2 N}}$), restored missing `"no"` in `Szemeredi1975` inside `NEON4_ERDOS142_WHITE_PAPER.tex`, and escaped CLI flags `{-}{-}` inside `\texttt{...}`.
  - *Status:* **FIXED.** Rebuilt both Tectonic PDFs (`0` warnings, `0` overfull boxes) and the 37-page HTML/PDF white paper (`A24 < 5 MiB`, `0` raw LaTeX leaks, `0/19` `lint_math_prose.py` hits, `U-54` monograph integrity PASS).
