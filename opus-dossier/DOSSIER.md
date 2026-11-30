# Erdős Problem #142 — Exhaustive Research Dossier (Opus lane)

**Author of record:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA · ORCID 0009-0006-8168-9648 · lab handle `0thernes`)
**Prepared by:** an AI research assistant (Claude Opus 5.5 lane, inside Antigravity), 2026-11-29. See §14 for disclosure.
**Status:** NOT peer reviewed. **Erdős #142 remains OPEN. Problems retired by this dossier: 0 / 1.**

> [!IMPORTANT]
> Evidence labels used everywhere: **[K]** kernel-checked Lean in this folder · **[X]** exact-arithmetic computation in this folder · **[N]** float64 `numerical_approximation` · **[P]** paper proof written here (not machine-checked) · **[L]** published literature, verified against primary source this session · **[C]** external *claim*, not independently verified · **[R]** recalled from memory, NOT verified this session.

---

## 0. One-paragraph verdict

#142 asks for an *asymptotic formula* for r_k(N), the largest subset of {1,…,N} with no non-trivial k-term AP. As of 2026-11-29 nobody even knows the **order of magnitude** for any k ≥ 3, nor whether the exponent β₃ in r₃(N) = N·exp(−(log N)^{β₃+o(1)}) exists (known: 1/6 ≤ β₃ ≤ 1/2 if it exists). The biggest change of 2026 is an unrefereed OpenAI preprint (23 Sep 2026) that claims **quasipolynomial upper bounds for every k**; its Lean formalization covers only a *much weaker* bound (which nonetheless already settles Erdős #3, #140-for-all-k, and the formal-conjectures variant `erdos_142.variants.lower` — if the Lean build is sound). The biggest *conceptual* hole is that "asymptotic formula" is **undefined**: the formal-conjectures statement is a tautology once its `sorry` answer is filled with `r k` itself (we kernel-checked this), and the only comment on the problem page (James Leng, 9 Aug 2026) asks why an asymptotic should exist at all. This dossier gives a complete map, five new elementary results, a 46-item gap ledger, an independent computational lab, and a reduction ladder.

---

## 1. Canonical statement and provenance

| Item | Value | Label |
|---|---|---|
| Statement | "Let r_k(N) be the largest possible size of a subset of {1,…,N} that does not contain any non-trivial k-term arithmetic progression. Prove an asymptotic formula for r_k(N)." | [L] erdosproblems.com/142, last edited 27 Nov 2026 |
| Sources | [Er80, p.92] [Er81, p.4] [Er97c] [Va99, 1.27] | [L] |
| Prize | \$10000 [Er81] ("probably enormously difficult"); \$1000 [Er97c]; cf. \$5000 for the much weaker #3 | [L] |
| Erdős's softer asks | order of magnitude [Er80, Va99]; "we do not even know whether r_k(n)/r_{k+1}(n) → 0 for any k ≥ 3" [Er80] | [L] |
| Site remark | "An asymptotic formula is still far out of reach, even for k=3." Thanks: Zach Hunter | [L] |
| Community signals | "Looks difficult": TerenceTao, msawhney, TFBloom, jleng01, fefemath, … ; 11 users "currently working on" (incl. several apparently AI-assisted accounts); comments now suspended | [L] |
| Only comment | jleng01 (9 Aug 2026): "Is there a good reason why we should expect an asymptotic at all (and not merely one on a subsequence of N's)?" | [L] |
| Formal statement | google-deepmind/formal-conjectures `FormalConjectures/ErdosProblems/142.lean` (local clone commit `b33be91e8e889f85f7de0506442871927212ab35`) | [L] |
| OEIS | A003002 (r₃, n ≤ 211), A003003 (r₄, n ≤ 142), A003004 (r₅, n ≤ 115), A003005 (r₆, n ≤ 147) | [L] b-files saved in `data/` |

Related problems: #3 (divergent reciprocal sums ⇒ APs; claimed solved 2026), #139 (r_k = o(N); Szemerédi 1975), #140 (r₃ ≪ N/(log N)^C ∀C; Kelley–Meka), #201 (G_k vs R_k; is R₃/G₃ → 1?), #219 (Green–Tao).

---

## 2. State of the art (verified 2026-11-29)

### 2.1 Upper bounds
| k | Bound | Source | Label |
|---|---|---|---|
| 3 | N/log log N → N/(log N)^c → N(log log N)^4/log N → N/(log N)^{1+c} | Roth 1953; Heath-Brown 1987, Szemerédi 1990; Bourgain 1999/2008; Sanders 2011; Bloom 2016; Bloom–Sisask 2020 | [L] |
| 3 | N·exp(−c(log N)^{1/12}) | Kelley–Meka, FOCS 2023 | [L] |
| 3 | N·exp(−c(log N)^{1/9}) | Bloom–Sisask, arXiv:2309.02353 | [L] |
| 3 | **N·exp(−c(log N)^{1/6}(log log N)^{−1})** | **R. Raghavan, arXiv:2603.27045v3 (15 May 2026)** | [L] abstract verified |
| 4 | N/(log N)^c | Green–Tao, Mathematika 2017 | [L] |
| ≥5 | N·exp(−(log log N)^{c_k}) | Leng–Sah–Sawhney, arXiv:2402.17995 | [L] |
| all ≥3 | N·exp(−c_k(log N)^{ε_k}) ("exponent not optimized") | OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions*, 198 pp., 23 Sep 2026 | **[C]** |
| all ≥3 | N·exp(−c(log log N)^{1+η}) | OpenAI Lean `OAI.Erdos3.manuscriptQuantitativeDensityTheorem` | **[C]** (we did not rebuild; toolchain v4.34.1, `enable_nanoda: false`) |

### 2.2 Lower bounds
| k | Bound | Source | Label |
|---|---|---|---|
| 3 | N·exp(−2√(2 log 2)·√log N·(1+o(1))) | Behrend 1946 | [L] |
| 3 | extra (log N)^{1/4} factor | Elkin 2011; Green–Wolf | [L] |
| 3 | **first improvement of Behrend's exponent constant** (quasipolynomial improvement) | Elsholtz–Hunter–Proske–Sauermann, arXiv:2406.12290 (and Hunter arXiv:2401.16106) | [L] abstract verified; exact constant not re-verified |
| k | N·2^{−n·2^{(n−1)/2}(log N)^{1/n} + (1/2n) log log N}, n = ⌈log₂ k⌉ | Rankin 1961; O'Bryant 2011 | [L] (secondary confirmation) |
| any | Mathlib: `roth_lower_bound : N·exp(−4√log N) ≤ rothNumberNat N`; `rothNumberNat_isLittleO_id` | Mathlib (Dillies, Mehta et al.) | [L] located in local Mathlib |

### 2.3 Consequence ladder (what is actually known)
Let θ_k(N) := log(N / r_k(N)).

| Rung | Statement | k=3 | k ≥ 4 |
|---|---|---|---|
| L0 | r_k = o(N) | ✅ | ✅ Szemerédi |
| L1 | r_k ≪ N/(log N)^C ∀C (#140 strong form) | ✅ KM | ✅ only via OpenAI Lean [C] |
| L1′ | r_k = o(N/log N) (`erdos_142.variants.lower`) | ✅ | ✅ only via OpenAI Lean [C] |
| L2 | θ_k(N) = (log N)^{Θ(1)} (quasipolynomial shape both sides) | ✅ (1/6 ≲ exponent ≤ 1/2) | upper side only via OpenAI paper [C] |
| L3 | β_k := lim log θ_k / log log N exists | ❌ open | ❌ |
| L4 | θ_k(N) ~ c·(log N)^{β} (log-asymptotic) | ❌ | ❌ |
| L5 | r_k ≍ f (order of magnitude; Erdős's "reasonable" version) | ❌ | ❌ |
| L6 | r_k ~ f (**#142**) | ❌ | ❌ |

Distance from L2 to L6 for k = 3: pin β (between 1/6 and 1/2), then the constant c, then every lower-order factor (Elkin-type (log N)^{1/4}), then a multiplicative constant — and all of this for a function that may oscillate (§6).

---

## 3. The ill-posedness core (deepest blindspot)

1. **Tautology.** r_k(N) ~ r_k(N). Any "formula" requirement needs a definition of admissible answers. Neither Erdős nor the site gives one. [P]
2. **Computability trap.** r_k(N) is computable (finite search), so "an algorithm" is not a formula. A meaningful version must restrict to a class such as Hardy-field functions, exp-log functions, or regularly varying functions with explicit index. [P]
3. **Lean encodes none of it.** In formal-conjectures, `erdos_142.answer : ℕ → ℕ → ℝ := sorry`. Replacing it by `fun k N => (r k N : ℝ)` makes `erdos_142` the one-line `IsEquivalent.refl`. Same for `variants.isTheta` and `variants.three`. **[K]** `lean/Opus142Vacuity.lean` (verbatim upstream definitions; compiled with Lean v4.33.1 + local Mathlib).
4. **Leng's question.** An asymptotic may hold only along a subsequence. A legitimate *negative* resolution is therefore possible: prove that for every f in a natural class, r_k/f fails to converge (e.g. by exhibiting log-periodic or √log-periodic oscillation). §6 shows such oscillation is the *norm* for the known extremal constructions.
5. **Positive-but-strange resolution.** The answer could be "r₃(N) ~ N·exp(−c√log N)·(log N)^a·P(√log N)" with P periodic and non-constant (Trollope–Delange-type). Whether Erdős would accept a periodic factor is a judgment call, not mathematics. Who decides is an unresolved **dilemma**.

---

## 4. New elementary results from this session

All are elementary and could be folklore; we found no literature reference in this session (a novelty search is still owed, see ledger G38).

### O1 — Dyadic telescoping identity and the sparse-defect theorem  [P] + [K core lemma] + [X]
**Lemma (subadditivity).** For every k and M, N: r_k(M+N) ≤ r_k(M) + r_k(N). *Proof:* split an optimal set at M; translate the upper part down by M. **[K]** `Opus142.maxCard_add_le`, `maxCard_two_mul_le`, stated for the **upstream** formal-conjectures `maxCard`. Compiled clean with standard axioms only (§12).

**Identity.** Let k ≥ 2 (so r(1) = 1). For J ≥ 1,
$$\prod_{j=0}^{J-1}\frac{2\,r_k(2^j)}{r_k(2^{j+1})}=\frac{2^J}{r_k(2^J)},\qquad\text{each factor}\ \ge 1.$$
Taking logs, with D_j := log(2r(2^j)/r(2^{j+1})) ≥ 0: Σ_{j<J} D_j = θ_k(2^J). [P], verified exactly for k = 3,4,5,6 up to 2^7 [X] (E4).

**Theorem O1.** For 0 < ε < 1, #{ j < J : r_k(2^{j+1}) ≤ (2−ε) r_k(2^j) } ≤ 2θ_k(2^J)/ε ≪_k J^{1/⌈log₂k⌉}/ε (by O'Bryant's lower bound), and = O(√J/ε) for k = 3.

**Log-density version (all N).** Write g(N) = θ_k(N). Then g(2N) − g(N) = log(2r(N)/r(2N)) ≥ 0, and using r(M) ≥ √M (Salem–Spencer) to absorb parity errors,
$$\sum_{N\le X}\frac{g(2N)-g(N)}{N}=\sum_{X<M\le 2X}\frac{g(M)}{M}+O(1)\le(\log 2+o(1))\max_{M\le 2X}g(M)+O(1).$$
Hence B_ε := {N : r_k(2N) ≤ (2−ε) r_k(N)} has **logarithmic density 0**, with Σ_{N≤X, N∈B_ε} 1/N ≪_k ε^{−1}(log X)^{1/⌈log₂ k⌉}. [P]

**Meaning.** "Most" scales double almost perfectly; a regularly varying asymptotic formula additionally needs **every** scale to do so. Conversely, Raghavan's bound forces Σ_{N≤X} D(N)/N ≥ c(log X)^{1/6−o(1)} → ∞: imperfect doubling is common enough to matter, but sparse.

### O2 — The regular-variation gate  [P]
If r_k ~ f with f(λN)/f(N) → λ (true for every candidate of the form N·L(N) with L slowly varying — every formula anyone has proposed), then **r_k(λN)/r_k(N) → λ for every λ > 0**. So:
- **H1 (open, apparently new as a named target):** r_k(2N)/r_k(N) → 2. Necessary for every "natural" answer to #142.
- **Refutation route:** proving liminf r_k(2N)/r_k(N) < 2 kills every regularly varying formula (a negative resolution).
- **Caution (uncanny):** in the data range the doubling ratio averages **1.60** for k = 3 (N ∈ [53,105], min 1.5) [X] (E3). Small N looks like N^{0.68}, not N^{1−o(1)}.
- Behrend-type sawtooth oscillation lives in the variable √log N, so it is **compatible** with regular variation. H1 does not exclude periodic factors P(√log N).

### O3 — r₃ = o(r_k) for every k ≥ 65  [P from L]
Raghavan: r₃(N) ≤ N·exp(−(log N)^{1/6−o(1)}). O'Bryant: r_k(N) ≥ N·exp(−C_k(log N)^{1/n}), n = ⌈log₂ k⌉. For n ≥ 7 (k ≥ 65) we have 1/n < 1/6, so r₃(N)/r_k(N) → 0. With Bloom–Sisask's 1/9 alone this gives k ≥ 513.

**Unlock table.** An r₃ upper exponent β > 1/m gives r₃ = o(r_k) for all k ≥ 2^{m−1}+1:

| r₃ upper exponent β | = 1/6 − o(1) (now; > 1/7) | > 1/6 | > 1/5 | > 1/4 | > 1/3 |
|---|---|---|---|---|---|
| r₃ = o(r_k) for all k ≥ | 65 | 33 | 17 | 9 | 5 |

(Rule: β > 1/m gives r₃ = o(r_k) for every k with ⌈log₂ k⌉ ≥ m, i.e. k ≥ 2^{m−1}+1. β > 1/2 is impossible because Behrend forces β ≤ 1/2. So the best this method could ever give is r₃ = o(r₅), needing β > 1/3. An off-by-one in the first draft of this table is logged as G47.)

**Shape barrier for consecutive ratios (Erdős's question).** r₃/r₄ → 0 can never come from exponent-level comparison: both lower bounds have shape exp(−C√log N). It needs constant-level control: an upper bound r₃ ≤ N·exp(−C⁺√log N) with C⁺ beating the best 4-AP-free construction constant. More generally, r_k/r_{k+1} → 0 is reachable by exponent comparison **only at power-of-two transitions** k = 2^{n−1} (e.g. k = 4 vs 5 needs β₄ > 1/3; k = 8 vs 9 needs β₈ > 1/4), and even then needs a Kelley–Meka-strength bound for k = 2^{n−1} with an explicit exponent. OpenAI's ε_k is not explicit.

### O4 — Step-bounded density sandwich (links the Codex lane to #142)  [P] + [X]
Let δ_k(D) be the largest density of a 0/1 word on ℤ with no k-AP of step ≤ D (Codex `finite_range.py` computes it exactly). Then
$$\max_{M}\frac{r_k(M)}{M+D}\ \le\ \delta_k(D)\ \le\ \frac{r_k((k-1)D+1)}{(k-1)D+1}.$$
*Upper:* every k-AP inside a window of length (k−1)D+1 has step ≤ D, so each window is k-AP-free. *Lower:* periodize an optimal A ⊂ [1,M] with D empty slots; no AP with step ≤ D can jump a gap of D. With subadditivity, δ_k(D) ≍ r_k(D)/D within a factor of 2k/(k−1). Verified on all 24 current Codex certificates [X] (E10). **Consequence:** step-bounded asymptotics are *exactly as hard* as the order of magnitude of r_k. They are a faithful proxy, not a shortcut.

### O5 — Non-nesting of extremizers  [X]
From the (re-run, byte-identical) Codex `half_extension.py` data: the unique optimal 3-AP-free subset of [1,14] (size 8) extends to at most 9 elements in [1,28], although r₃(28) = 11. For [1,20] (optimal 9), the best completion in [1,40] is 12, while r₃(40) = 15. Optimal structure at scale m is "wrong" at scale 2m. Greedy or inductive constructions cannot be asymptotically optimal, which fits the parameter-switching picture of §6.

---

## 5. Formal-statement audit (formal-conjectures, OpenAI Lean)

| ID | Finding | Class (R7) |
|---|---|---|
| F1 | `erdos_142`, `variants.isTheta`, `variants.three` are tautological once `answer := r` **[K]** | **hole** |
| F2 | `erdos_142.variants.lower` states an *upper* bound o(N/log N); the name is misleading | **bug** |
| F3 | `erdos_142 (k : ℕ)` has no `k ≥ 3` guard; upstream `maxCard 0 N = maxCard 1 N = N`, r₂ = 1 | **issue** |
| F4 | OpenAI `extremalNumber k N` agrees with upstream `maxCard k N` only for k ≥ 2; for k ∈ {0,1} OpenAI gives 0, upstream gives N | **conflict** |
| F5 | The OpenAI Lean bound (log log N)^{1+η} implies o(N/log N), so `variants.lower` (k ≥ 3) is closable by a bridge; k = 2 is trivial. No bridge exists yet | **gap** |
| F6 | The OpenAI paper claims (log N)^{ε_k}, but Lean proves only (log log N)^{1+η}; "Lean-verified" applies only to the weaker statement (erdosproblems #3 phrases this correctly) | **concern** |
| F7 | Erdős's ratio question r_k/r_{k+1} → 0 and the L3/L4 rungs are not formalized anywhere | **gap** |
| F8 | The site shows "Formalised statement? Yes" for a statement whose Lean content is vacuous | **blindspot** |
| F9 | OpenAI comparator config has `enable_nanoda: false` and toolchain v4.34.1, with no independent multi-kernel replay published | **concern** |
| F10 | Upstream `TODO(firsching)`: known small-k upper bounds not yet added | **gap** |

---

## 6. Oscillation: why an asymptotic may not exist

- **Salem–Spencer set (base-3 digits {0,1})**, a natural 3-AP-free set: count(N)/N^{log₃2} equals **exactly 1** at N = 3^j and **exactly 2^{1−log₃2} ≈ 1.2915** at N = 2·3^j for every j. So no C gives count ~ C·N^{log₃2} [X] (E6, exact digit DP to 3^30). A log-periodic factor is unavoidable.
- **Behrend's construction, optimized over integer parameters (d, m)** up to N = 10^{10}: the ratio B(N)/(N·exp(−2√(2 log 2)·√ln N)) wanders between 2.45 and 10.97, with **22 local maxima** across 7 decades as the optimal (d, m) jumps [N] (E8). Optimal parameters switch at a rate set by √log N, which gives a sawtooth in √log N.
- **Implication.** If extremizers are Behrend-like at every scale, then r_k(N)/f(N) can oscillate for every smooth f. That would make #142 have a **negative** or **periodic-factor** answer. Nothing known rules this out. Subadditivity (O1) only forbids oscillation that is fast in log N.
- **Pre-asymptotic horizon.** Telling (log N)^{1/2} apart from (log N)^{1/6} by a factor of 10 needs (log N)^{1/3} ≈ 10, i.e. N ≈ e^{1000}. Exact computation (frontier N = 211) can **never** settle #142 [N] (E9).

---

## 7. Portal tunnels into adjacent domains

| Domain | Bridge to #142 | Status / what transfers |
|---|---|---|
| Finite-field model F_p^n (cap sets) | r₃(F₃ⁿ) ≤ 2.756ⁿ (Ellenberg–Gijswijt [R]); lower (cp)ⁿ with c > 1/2 (EHPS [L]); AI-found cap-set constructions (FunSearch, Nature 2024 [R]) | The exponential base is unknown even here, so even the model lacks an asymptotic. The polynomial method gives a power saving, which Behrend makes impossible in ℤ |
| ℤ_N vs [N] | transfers lose constant factors | worthless for "~" (they only work at L5 and below) |
| Ergodic theory (Furstenberg) | qualitative recurrence | compactness gives no constants: structurally blind to L4–L6 |
| Higher-order Fourier / nilsequences | LSS quasipolynomial inverse theorem; OpenAI "triangular polynomial cells" | upper-bound engines only; nothing on matching lower bounds |
| Statistical mechanics | r_k = ground-state packing of a k-body hard-core gas; Cameron–Erdős counting: #AP-free sets = 2^{O(r_k(n))} for infinitely many n (Balogh–Liu–Sharifzadeh, IMRN 2017 [L]) | "infinitely many n" again: irregularity of r_k blocks all-n statements (our reading; verify, G44) |
| Discrete scale invariance (physics) | log-periodic corrections from discrete scale symmetry | Behrend's sawtooth is the analogue, with variable √log N |
| Spherical codes / information theory | Behrend ↔ lattice points on spheres; 2√(2 log 2) is an entropy optimum | EHPS beat this; the true constant is unknown |
| Game theory | #201: G_k(N) (guaranteed AP-free subset of any N-set); KSS: R_k ≍ G_k; R₃/G₃ → 1? | another "~"-type question with the same oscillation risk |
| Ramsey / van der Waerden | W(k) vs r_k (OpenAI companion vdW paper [C]); diagonal regime k = k(N) | uniformity in k is a separate blindspot (G27) |
| Computation / SAT | exact r₃ to N = 211 (Cariboni); Ergezer 2026 arXiv:2606.04016 "witness-split" refinement [L, OEIS citation] | stuck below the pre-asymptotic horizon (§6) |
| Logic | "formula" as definability (Hardy field / o-minimal exp-log) | a precise negative #142 could be posed as "r_k is not asymptotic to any exp-log function" |
| AI ecosystem | ~hundreds of OpenAI 2026 "solutions" (Hadwiger counterexample, VP ≠ VNP, …) [C]; AI agents swarm erdosproblems | verification bottleneck; statement-fidelity gaps (F6) are the typical failure mode |

---

## 8. Unorthodox / opposite / distorted / uncanny angles (systematic sweep)

| Lens | Angle | Takeaway |
|---|---|---|
| Opposite | No asymptotic exists (Leng) | Well-posed negative versions exist (§3 item 4); currently as open as the positive version |
| Opposite | r₃/r₄ does *not* tend to 0 | Possible if the 3- and 4-AP extremal constants coincide; no evidence either way. Data at N ≤ 142 drifts from 0.75 to 0.57 [X] (pre-asymptotic, inconclusive) |
| Distorted | ℤ_N, step-bounded APs (O4), "consecutive-element" APs (false even for k = 3, per Bloom on #3), APs with d < 0 (same), {0..N−1} (same) | only translation and reflection are harmless for "~" |
| Weird | prize inversion: \$1000 for #142 vs \$5000 for #3 | Erdős's valuations are not monotone in difficulty; do not use prize as a difficulty proxy |
| Nothing | k = 0, 1, 2 degenerate; empty set; vacuous Lean | F1, F3, F4 |
| Everything | one formula uniform in k? k growing with N? | completely unexplored (G27) |
| Uncanny valley | small-N data mimic polynomial growth N^{0.68}; doubling ratio 1.6 instead of 2 | any curve fit to OEIS data is meaningless for #142 |
| Illogical | "asymptotic formula" for a function with no notion of admissible formula | §3 |
| Psycho / creepy | the AI swarm: 11 "working on" users, suspended comments, mass AI preprints | provenance and fidelity discipline is mandatory (§11) |
| Recursive self-awareness | this dossier is itself pre-asymptotic: it can map but not cross L2 → L6 | stated explicitly; no overclaiming |

---

## 9. Reduction ladder (Reduction Protocol, honest version)

The parent target is ill-posed, so a Lean glue theorem `H1 → … → Target` would be meaningless (F1). Instead, here are well-posed, formalizable nodes:

| Node | Statement | Status |
|---|---|---|
| H0 | r_k(M+N) ≤ r_k(M)+r_k(N) (upstream defs) | **[K]** done: `maxCard_add_le` (§12) |
| H0′ | dyadic identity + sparse-defect theorem O1 | [P]; Lean next (needs Real.log or a multiplicative form) |
| H1 | r_k(2N)/r_k(N) → 2 (regular variation) | OPEN; necessary for every natural answer |
| H2 | β₃ exists | OPEN |
| H3 | r₃ = o(r₆₅) | true from literature [P from L]; formalizing it would need Raghavan + O'Bryant in Lean (heavy) |
| H4 | bridge: OpenAI `QuantitativeDensityTheorem` ⇒ formal-conjectures `erdos_142.variants.lower` | feasible once the OpenAI library is built; definitions agree for k ≥ 2 (F4) |
| H5 | negative #142: ∃ k, r_k is not asymptotic to any Hardy-field function | OPEN (needs a definition first) |

All nodes are tagged `REDUCTION_ONLY — open parent problem remains OPEN`.

---

## 10. Gap / hole / blindspot ledger (every item kept; R7 classes)

| ID | Class | Finding |
|---|---|---|
| G01 | hole | "Asymptotic formula" undefined; tautology r ~ r (§3) |
| G02 | hole | formal-conjectures statement vacuous once answer := r **[K]** (F1) |
| G03 | bug | `variants.lower` misnamed (F2) |
| G04 | issue | no k ≥ 3 guard in `erdos_142` (F3) |
| G05 | conflict | OpenAI vs upstream extremal function disagree at k ≤ 1 (F4) |
| G06 | gap | no bridge closing `variants.lower` from OpenAI Lean (F5) |
| G07 | concern | OpenAI paper vs Lean fidelity mismatch (F6) |
| G08 | concern | OpenAI Lean not independently multi-kernel replayed; nanoda disabled (F9) |
| G09 | concern | OpenAI 198-page proof unrefereed; no independent expert check reported |
| G10 | gap | ratio question r_k/r_{k+1} → 0 unformalized (F7) |
| G11 | blindspot | site lists #142 as "formalised" (F8) |
| G12 | problem | order of magnitude unknown for every k ≥ 3 (L5) |
| G13 | problem | existence of exponent β₃ unknown (L3) |
| G14 | problem | gap 1/6 ≤ β₃ ≤ 1/2 |
| G15 | problem | no Kelley–Meka-type bound with explicit exponent for any k ≥ 4 |
| G16 | gap | ε_k in OpenAI theorem not explicit, so it is useless for O3-type comparisons |
| G17 | problem | regular variation H1 open (O2) |
| G18 | dilemma | whether periodic factors P(√log N) count as a "formula" (§3 item 5) |
| G19 | blindspot | possible negative answer (no asymptotic) rarely considered (Leng) |
| G20 | problem | r₃/r₄ → 0 blocked by the shape barrier (O3) |
| G21 | problem | r_k/r_{k+1} for non-power-of-two transitions needs constant-level precision (O3) |
| G22 | gap | EHPS constant for 4-AP-free sets vs 3-AP-free: is any 4-AP construction strictly better than r₃'s? |
| G23 | blindspot | small-N data are pre-asymptotic: doubling ratio 1.6 instead of 2 (E3, E9) |
| G24 | blindspot | computational horizon N ≈ e^{1000} needed to discriminate exponents (§6) |
| G25 | issue | extremizers do not nest (O5), so inductive constructions fail |
| G26 | concern | Behrend-type optimization produces sawtooth oscillation (E8) and possibly in r_k itself |
| G27 | gap | uniformity in k and the regime k = k(N) are unexplored |
| G28 | gap | transfer [N] ↔ ℤ_N loses constants; no exact-constant transfer theorem |
| G29 | blindspot | ergodic and compactness methods are structurally incapable of L4–L6 |
| G30 | problem | finite-field analogue also lacks an asymptotic (base unknown) |
| G31 | conflict | prize values \$1000 / \$5000 / \$10000 inconsistent across sources |
| G32 | issue | the sparse-defect theorem (O1) gives log density; natural density version not proved |
| G33 | gap | is r_k(N)/N eventually monotone along some explicit sequence? (unknown; no data trend visible) |
| G34 | gap | #201 (R₃/G₃ → 1) interacts with #142; no joint analysis exists |
| G35 | gap | no Lean formalization of Kelley–Meka / Raghavan in Mathlib (LeanAPAP status not checked this session) |
| G36 | error | Lab note in the first draft cited 2^{1−α} ≈ 1.2920; corrected to 1.2915 (logged for transparency) |
| G37 | concern | the Codex certificate set changed during this session (24 rows: k=3 up to D=13); cross-agent files are moving targets |
| G38 | gap | novelty search for O1–O5 not yet done (likely folklore) |
| G39 | concern | the EHPS exact constant was not verified from the PDF; secondary sources were garbled |
| G40 | concern | the O'Bryant formula is verified via a secondary summary only, not the PDF |
| G41 | gap | lower-bound analogue of Raghavan's iteration (any structural reason Behrend is optimal?) is wholly absent |
| G42 | blindspot | no heuristic or probabilistic model predicts β₃; "Behrend is sharp" is folklore belief, not a conjecture with evidence |
| G43 | issue | `erdos_142.variants.three` is redundant with `erdos_142 3` |
| G44 | concern | our reading that Balogh–Liu–Sharifzadeh's "infinitely many n" reflects irregularity of r_k is unverified |
| G45 | dilemma | multi-agent overlap: Astra / Fable / Neon / OpenCode may duplicate O1–O5; need claim IDs (§11) |
| G46 | blindspot | AI-generated "solutions" to #142 are likely; the vacuity of the Lean statement makes fake "formal proofs" trivial to produce |
| G47 | error | First-draft O3 unlock table was shifted by one column (corrected before release; logged for transparency) |

---

## 11. Multi-agent coordination and corecursive deduplication

1. **Claim IDs:** cite this lane's results as `OPUS142-O1 … O5`, `OPUS142-F1 … F10`, `OPUS142-G01 … G46`.
2. **Dedup rule:** two claims are duplicates if their mathematical statements are equivalent after normalizing definitions (k ≥ 2, [1,N], d > 0). Keep the version with the strongest evidence label (K > X > P > L > C > R).
3. **Red flags to check in any agent's output:** (a) "solved #142" means check F1 vacuity first; (b) curve fits to OEIS data (G23); (c) citing OpenAI's paper bound as Lean-verified (F6); (d) using ℤ_N transfers for "~" (G28).
4. **Suggested lane split:** Astra: novelty search for O1–O5 (G38) and EHPS/O'Bryant PDF verification (G39, G40). Fable: Lean bridge H4 (G06). Neon: finite-field / cap-set portal (G30) and the #201 interaction (G34). OpenCode: extend the Codex δ_k(D) certificates and push the sandwich of O4.

---

## 12. Lean artifacts in this folder

- `lean/Opus142Vacuity.lean`: verbatim upstream definitions (Apache-2.0, formal-conjectures @ `b33be91…`), the tautology theorems, and the subadditivity lemma `maxCard_add_le` / `maxCard_two_mul_le` with `#print axioms`.
- Build: `lake env lean` inside the local formal-conjectures checkout (Lean v4.33.1, its pinned Mathlib).
- Output: `lean/lean_output.txt`.

**Result (2026-11-29, verbatim `#print axioms`, exit 0, zero warnings):**
```
'Opus142.erdos_142_with_tautological_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.erdos_142_exists_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.erdos_142_isTheta_with_tautological_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.maxCard_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.maxCard_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- No `sorry`, `admit`, `native_decide`, or custom `axiom` appear in proof code; the only textual "sorry" is inside a doc comment.
- **Negative tamper control:** `lean/TamperMustFail.lean` claims N ~ 2N via the same proof term. It is **rejected** (type mismatch, exit 1). Log: `lean/tamper_output.txt`.
- **Single-kernel only:** six-kernel replay was not done.

> [!NOTE]
> This uses Mathlib and the upstream toolchain (v4.33.1), not the zero-Mathlib v4.35.0 six-kernel standard. That deviation is deliberate, because it binds the result to the upstream definitions. A sovereign zero-Mathlib port plus six-kernel replay is owed before any release.

---

## 13. Computational lab (`lab/erdos142_lab.py`, run with `uv run --no-project --with numpy`)

| Exp | Result | Label |
|---|---|---|
| E1 | independent exact solver matches OEIS: r₃ ≤ 58, r₄ ≤ 40, r₅ ≤ 34, r₆ ≤ 30; 0 mismatches | [X] |
| E2 | subadditivity and 1-Lipschitz hold on all OEIS data (r₃ ≤ 211, r₄ ≤ 142, r₅ ≤ 115, r₆ ≤ 147) | [X] |
| E3 | r₃(2N)/r₃(N): exact doubling only at N = 1, 3, 7, 8; upper-half mean 1.60, min 1.5 | [X] |
| E4 | dyadic identity holds exactly (k = 3: product = 4 = 128/32; k = 4: 128/53) | [X] |
| E5 | log-density of ε-bad doubling in the data range is still large (pre-asymptotic) | [X] |
| E6 | Salem–Spencer ratio exactly 1 at 3^j and exactly 2^{1−α} at 2·3^j (j = 30 checked) | [X] |
| E7 | r₃/r₄ falls 0.75 → 0.57 (N ≤ 142); r₄/r₅ ≈ 0.69–0.79; r₅/r₆ ≈ 0.87–0.95 | [X] |
| E8 | optimized Behrend ratio oscillates (22 local maxima, range 2.45–10.97) | [N] |
| E9 | θ₃(N)/√ln N rises 0.42 → 0.69 for N ≤ 211; cannot discriminate exponents | [N] |
| E10 | O4 sandwich holds on all 24 Codex certificates | [X] |
| Audit | Codex `finite_range.py verify` passes; `half_extension.py` re-run byte-identical (SHA-256 `edf5b8fb…`) | [X] |

---

## 14. Epistemic boundaries, classes, and disclosure

- **(A)** Open literature questions answered: none.
- **(B)** New theorems: O1 (sparse-defect / log-density), O3 (r₃ = o(r_k), k ≥ 65), O4 (sandwich): elementary, possibly folklore.
- **(C)** Bounded or partial: O5 (finite data), E-series.
- **(D)** Refutations: none of the mathematics. Statement-level: F1 (vacuity) and F2 (naming bug).
- **(E)** Known results formalized: subadditivity against the upstream definitions.
- **(F)** Engineering: lab and audit scripts.
- **Not peer reviewed. 0/1 problems retired.**
- **AI disclosure:** All text, code, and Lean in `opus-dossier/` were drafted by an AI assistant (Claude Opus 5.5 via Antigravity) under the direction of Alexander S. Donahue, who is responsible for any external use. No DOIs, reviews, or submissions were fabricated. External claims are labeled [C] or [R].

## 15. Primary sources consulted (SHA-256 in `MANIFEST.sha256`)
- erdosproblems.com/142, /3, /139, /140, /141, /201 and forum threads 142, 3 (accessed 2026-11-30 UTC)
- formal-conjectures `ErdosProblems/142.lean`, `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` (commit b33be91…)
- openai/math @ `3344da59991ed94f9ba711217b29c1d760badfa6`: `preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf`; `lean/ComparatorChallenges/ErdosReciprocal.{lean,json}`; `lean/OAI/Combinatorics/Progressions/{Main,Model}.lean`, `Results/{Basic,Conclusions,Reciprocal}.lean`
- arXiv API: 2603.27045 (Raghavan), 2406.12290 (EHPS), 2402.17995 (LSS)
- OEIS A003002–A003005 b-files and A003002 entry text
