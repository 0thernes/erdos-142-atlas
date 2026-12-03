# Terminology, mathematical notation, constants, algorithms and typography

The canonical spellings, symbols, constants, proof-kernel conventions, and LaTeX rules of the Erdős #142 Atlas (v0.20.0, Edition 8.0), together with the automated checks that enforce them. Every paper volume, static register, site page, and specialist monograph is written against this register. See [`docs/ALGORITHMS_AND_COMPLEXITY.md`](ALGORITHMS_AND_COMPLEXITY.md) for data-structure, encoding, and complexity definitions and [`docs/STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) for the repo-wide Lean 4 statement-fidelity audit.

## 1. Canonical mathematical objects

| Object | Canonical form | Avoid | Meaning and domain |
|---|---|---|---|
| extremal function | $r_k(N)$ | $r(k)$, $R_k(N)$ | largest cardinality of a subset of $\{1,\dots,N\}$ containing no nonconstant $k$-term arithmetic progression ($k \ge 3$) |
| bounded-difference finite maximum | $f_{k,D}(n)$ | $\beta_k(D)$ | largest $k$-AP-free subset of $\{1,\dots,n\}$ forbidding common differences $1 \le d \le D$ |
| bounded-difference limiting density | $\beta_k(D)$ | $\alpha_{k,D}$, $f(D)$, $\delta_k(D)$ | Fekete limit $\lim_{n\to\infty} f_{k,D}(n)/n = \inf_{n\ge 1} f_{k,D}(n)/n$ |
| extremal defect | $G_k(N) = \log(N/r_k(N))$ | deficit | logarithmic shortfall from $N$ (natural logarithm) |
| defect-exponent window | $1/6 \le \liminf \frac{\log G_3(N)}{\log\log N} \le \limsup \frac{\log G_3(N)}{\log\log N} \le 1/2$ | “shape is pinned down” | open; allows oscillation without a limiting exponent |
| forbidden cutoff / progression length | $D$ (cutoff), $k$ (length) | cutoff $d$, length $K$ | $D \ge 1$ is maximum forbidden step; $d$ is a single progression step; $k \ge 3$ is progression length |
| cyclic cap | $\operatorname{cap}_k(\mathbb{Z}_P)$ | $r_k(\mathbb{Z}_P)$ without modulus note | maximum subset of $\mathbb{Z}/P\mathbb{Z}$ avoiding nonconstant modular $k$-APs |
| group $k$-AP-free maximum | $\alpha_k(G)$ (standard / one-sided), $\alpha_4^{2\mathrm{s}}(G)$ (two-sided) | conflating one- and two-sided | maximum subset of a finite group $G$ avoiding $\{g, gd, \dots, gd^{k-1}\}$ (distinct terms; right progressions; two-sided adds left progressions) |
| saturation number | $s_k(N)$ | $r_k^{\min}(N)$ | minimum cardinality of an inclusion-maximal $k$-AP-free subset of $\{1,\dots,N\}$ |
| asymmetric additive energies | $E_{1,1}(A)$, $E_{2,1}(A)$ | $E(A)$ unqualified | pair-collision counts bounding $(N - \lvert A\rvert)^2 \le k^2 \lvert A\rvert \max(E_{1,1}(A), E_{2,1}(A))$ (`SaturationEnergyGap`) and the sharper uniform $k$-independent bound $(N - \lvert A\rvert)^2 \le 16 \lvert A\rvert \max(E_{1,1}(A), E_{2,1}(A))$ for all $k \ge 4$ (`PrimeBaseSaturation`, sharp counterexample at $k=3$) |
| $k$-AP hypergraph | $H_k(N)$ | $G_k(N)$ | $k$-uniform hypergraph of nonconstant $k$-APs on $\{1,\dots,N\}$ |
| Sherali–Adams hierarchy | $\mathrm{SA}_r(H_k(N))$, $\mathrm{SA}_1^+(N)$, $U_{\mathrm{full}}(N)$ | bare $\mathrm{SA}$ without level | round-$r$ linear lift, round-1 PSD lift, and full degree-3 round-2 moment LP $\mathrm{SA}_2^{\mathrm{full}}(H_3(N))$ |
| Rook-Placement SA polynomials | $B(m, n)$, $R(k, r)$ | unindexed rook factor | non-attacking rook counts on $m \times n$ Følner grids governing exact $\mathrm{SA}_r(H_k)$ duality (`RookFolnerSA`) |
| Lasserre / SoS hierarchy | $L_r(H_k(N))$, $L_r^+(\mathbb{Z}_p)$ | confusing with $\mathrm{SA}_r$ | degree-$2r$ sum-of-squares / PSD moment relaxation on intervals or cyclic groups $\mathbb{Z}_p$ |
| Maker–Breaker thresholds | $M_{\mathrm{MF}}(k)$, $M_{\mathrm{BF}}(k)$ | $W^*(k)$ without first-player tag | smallest $N$ where Maker forces a $k$-AP in $[N]$ (Maker-first / Breaker-first) |
| strict Avoider–Enforcer outcomes | $A_{\mathrm{AF}}(k)$, $A_{\mathrm{EF}}(k)$ | monotone threshold | Avoider-first / Enforcer-first winners; non-monotone in $N$ with Step-2 parity monotonicity |
| independence polynomial & tail ratio | $T(N,m)$, $\rho(N) = \frac{T(N,r_3-1)^2}{T(N,r_3-2)\,T(N,r_3)}$ | $c_m$ without $N$ | count of $m$-element 3-AP-free subsets of $[N]$ and top-coefficient log-concavity ratio ($\rho < 1$ fails) |
| finite non-abelian benchmarks | $H_p = \mathrm{Heis}_3(\mathbb{Z}/p\mathbb{Z})$, $E_d^\pm = 2_\pm^{1+2d}$, $D_{2n}$, $Q_{4n}$, $\mathrm{Twist}_2$ | ambiguous $H_4$ versus $H_4^{(2)}$ | modulus-$p$ Heisenberg group, extraspecial 2-groups, dihedral/quaternion families, and exponent-4 commutator-rank-2 order-64 control |

Subscripts are set with `<sub>` in HTML and LaTeX subscripts inside `$...$` math spans. Unicode subscript characters appear only in plain-text prose, never inside LaTeX math delimiters.

## 2. Logarithms and sharp constants

Every logarithm states its base. The repository writes $\log N$ or $\ln N$ for the natural logarithm and $\log_2 N$ for base 2. Lower-bound Behrend-family constants convert between natural log and base 2 by the exact factor $1/\sqrt{\ln 2} \approx 1.201122408786$ (`GrokConstants.base2_nat_conversion`).

| Construction / law | Natural log (or exact rational) | Base-2 / decimal enclosure | Epistemic tag |
|---|---|---|---|
| Behrend (1946) | $2\sqrt{2\ln 2} = 2.354820\dots$ | $2\sqrt{2} = 2.828427\dots$ | `verified` / `proof-checked` |
| Elsholtz–Hunter–Proske–Sauermann (2024) | $2\sqrt{\ln(24/7)} = 2.220039\dots$ | $2\sqrt{\log_2(24/7)} = 2.666539\dots$ | `reported` / `proof-checked` (`GrokConstants`) |
| Strjker (Zenodo 24664164, 2026) | $\sqrt{2\ln(1/\mu)} = 2.219927\dots$ (`STR01`) | $\sqrt{2\log_2(1/\mu)} = 2.666404\dots$ (`STR02`) | `reported` (existential Lean v2; volume arithmetic checked) |
| 555tery (2026) | $2\sqrt{\ln(250/73)} = 2.219010\dots$ | $2.665303\dots$ | `proof-checked` (Lean replay) |
| Elsholtz–Roth (arXiv:2611.40206v1, 2026) | $< 2.17035$ ($2.60685\sqrt{\ln 2}$) | $< 2.60685$ | `reported` (unrefereed preprint) |
| Behrend rounding coefficient (Prop. 5.15) | $(\ln 2)^{3/2}/(4\sqrt{2})$ | $(0.1020148, 0.1020149)$ | `proof-checked` (`BehrendRounding`, `GrokProp515`) |
| Round-1 & round-2 Sherali–Adams limits | $\mathrm{SA}_1(H_k)/N \to \frac{(k-1)^2}{k^2-k+1}$; $U_{\mathrm{full}}/N \to 6/13$ | $4/7$ ($k=3$); $6/13 \approx 0.461538$ | `proof-checked` (`SAHierarchyExact`, `SA2ExactLimit`, `SA2ExactSixThirteenths`) |
| Rook-Placement SA limits | $\mathrm{SA}_2(H_4) \to 21/34$; $\mathrm{SA}_2(H_5) \to 52/73$; $\mathrm{SA}_3(H_3) \in [8/21, 8/19]$ | $0.617647$; $0.712329$; $[0.380952, 0.421053]$ | `proof-checked` (`RookFolnerSA`) |
| Prime-base $k+1$ & $k=5$ saturation | $s_k((k+1)^t) \le (k-1)^t$ ($k+1$ prime); $s_5(43^t) \le 20^t$ ($20^5 < 43^4$) | $\log_{43}(20) \approx 0.796483 < 4/5$ | `proof-checked` (`PrimeBaseSaturation`) |
| Saturation universal lower separation | $k \ge 4$: $s_k(N) \ge \lceil\sqrt{N}\rceil$; $k = 3$: $2N \le 3 s_3^2 - s_3$ | exact factor $\sqrt{3/2} \approx 1.224745$ | `proof-checked` (`SaturationK4Theory`) |

A lower-bound constant quoted without its logarithmic base is an error, enforced automatically by `papers/suite/tools/check_constants.py`.

## 3. Algorithms, data structures, and proof-kernel stack

| Layer | Algorithm / structure | Verification trust base |
|---|---|---|
| SAT / UNSAT refutation | CDCL (`CaDiCaL 2.1.2`, `Kissat`), Sinz sequential counters, Binary-Totalizer cardinality encoders, symmetry-breaking orbit splits | `drat-trim` $\to$ LRAT $\to$ HOL4-verified `cake_lpr`, plus zero-Mathlib Lean 4.35.0 LRAT checkers (`LratSoundness`, `LeanLRAT`, `Order64N8Engine`, `Staircase64SplitEngine`) |
| Bounded-difference upper bounds | Strict-prefix reduction (`StrictPrefixReduction`) and lossless $(k-2)D$-window `(recent, blocked)` bit-compressed DP/DAG traversal (`GeneralCompression`) | Bit-for-bit cross-language replay (x86-64 BMI2 ASM, ISO C++20, `#![forbid(unsafe_code)]` Safe Rust, Zig `ReleaseSafe`, Go) + live peak-tamper rejection + Lean induction |
| Convex relaxation duals | 2D multiplicative Følner grids ($2^a 3^b$, $2^a 9^b$), Rook-Placement transpose duality, $\mathrm{AGL}(1,\mathbb{F}_p)$-invariant degree-6 SOS duals, exact rational `Int`/`Nat` Gram checks | Zero-float exact arithmetic inside Lean 4.35.0 (`SA2ExactLimit`, `SA2ExactSixThirteenths`, `RookFolnerSA`, `Lasserre2Cert`, `Lasserre3CyclicSOS`, `lab/neon_spectral_sos/`) |
| Positional game trees | Retrograde alpha-beta bitboard search with canonical DAG compression (`STree8` balanced tries, 2-move fork certificates, Erdős–Selfridge potential leaves) | Pure kernel `by decide` replay (`MakerBreaker3AP`, `MakerBreaker4AP`, `MakerBreaker5APFinal`, `MakerBreakerKAPMaster`, `AvoiderEnforcerOscillation`) + Rust/Zig verifiers |
| Independent Lean kernel auditing | 5/6-kernel validation: default `lean` (4.35.0), `leanchecker`, `leanchecker --paranoid`, `con-leche`, `con-ron`, `nanoda_bin`, plus Mathlib Lean 4.33.1 | Strictly standard axioms within `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `native_decide`, or custom `axiom` in proved tier (`scripts/lean_sorry_fence_audit.py`) |

## 4. Terms that collide (do not conflate)

| Term | Canonical meaning in this atlas | Must not be confused with |
|---|---|---|
| $r_{k,D}$ | O'Bryant's *polynomial* progression bound of degree at most $D$ (arXiv:0811.3057) | difference-bounded $\beta_k(D)$ (coincides only at $D=1$) |
| “asymptotic formula” | an explicit function $g_k$ with $r_k(N)/g_k(N) \to 1$ | unconstrained existential `∃ f, r ~ f` (tautological via `f := r`) |
| “exact” | an exact rational density or exact finite integer optimum | an unrounded decimal approximation |
| “proved” versus “proof-checked” | `proved` = published or paper argument; `proof-checked` = Lean kernel accepted | `computer-assisted` = independent non-verified checker accepted |
| “certified” versus “verified” | `certified` = finite certificate accepted by independent programs; `verified` = checked directly by this repository | `reported` = attributed to an external source without local re-derivation |
| “witness” versus “certificate” | `witness` attains a lower bound; `certificate` proves an upper bound or UNSAT refutation | using a period-bounded search to claim an upper bound (MC05) |
| “asymptotic” | behavior as $N \to \infty$ | finite values $N \le 211$, which do not determine the asymptotic regime |
| $H_k(N)$ versus $H_m$ | $H_k(N)$ is the $k$-AP hypergraph on $\{1,\dots,N\}$; $H_m = \mathrm{Heis}_3(\mathbb{Z}/m\mathbb{Z})$ is the modulus-$m$ Heisenberg group of order $m^3$ | dropping the argument $(N)$ on the hypergraph or conflating $H_4$ with $H_4(N)$ |
| $\alpha_k(G)$ versus $r_k(N)$ | $\alpha_k(G)$ is the maximum $k$-AP-free subset of a finite group $G$; $r_k(N)$ acts on integer intervals $\{1,\dots,N\}$ | conflating interval, cyclic ($\operatorname{cap}_k(\mathbb{Z}_P)$), and group maxima |

## 5. Mathematical English, diacritics, punctuation, and LaTeX house style

- **Diacritics (mandatory in prose and citations):** write **Erdős** (`Erd\H{o}s`), **Szemerédi** (`Szemer\'edi`), **Følner** (`F\o lner`), **Kıral** (`K\i ral`), **Rényi** (`R\'enyi`), **Turán** (`Tur\'an`), and **Csajbók–Nagy** (`Csajb\'ok--Nagy`).
- **En-dashes for joint authors and numeric ranges:** write `Bloom–Sisask`, `Kelley–Meka`, `Green–Tao`, `Raff–Zeilberger`, `Sherali–Adams`, `Maker–Breaker`, `Avoider–Enforcer`, `Erdős–Selfridge`, `Cauchy–Schwarz`, `Elsholtz–Roth`, `Leng–Sah–Sawhney`, and ranges `52–64` (never ASCII hyphens between co-authors).
- **Upright mathematical operators and braced blackboards:** set `\lim`, `\liminf`, `\limsup`, `\inf`, `\sup`, `\max`, `\min`, `\log`, `\exp`, `\gcd`, `\operatorname{cap}`, `\mathrm{AG}`, `\mathrm{AGL}`, `\mathrm{SA}`, `\mathrm{Heis}` upright, and always brace blackboard bold as `\mathbb{Z}`, `\mathbb{F}`, `\mathbb{N}`, `\mathbb{R}`, `\mathbb{Q}` (never unbraced `\mathbb Z`). Inside `papers/suite/`, write `\log` (not `\ln`) for the natural logarithm (enforced by `lint_text.py`).
- **Pipe-safe absolute value / cardinality inside Markdown tables:** inside `$...$` math spans inside Markdown table rows, always write `\lvert A\rvert` (or `\lVert x\rVert`) instead of raw `|` pipes, which split Pandoc/GFM table cells (enforced automatically by `papers/suite/tools/lint_text.py`).
- **AMS ellipsis and range syntax in math mode:** never write ASCII `..` inside `$...$` math mode; use inequalities ($5 \le p \le 37$), en-dashes in `\text{--}` ($\beta_3(52\text{--}64)$), or comma-separated `\dots` ($r_3(0),\dots,r_3(49)$).
- **Halmos/Knuth sentence-start rule, prose spelling, and US academic English:** never open a sentence with a bare mathematical symbol (introduce the object with a noun or quantifier: "The function $r_k(N)$...", "Let $s_k(N)$ denote..."); write out "if and only if" in full inside publication prose rather than abbreviating it; use consistent US academic English across the five-paper suite (`minimized`, `maximize`, `optimization`, `labeled`, `license`, `color`, `defense`, `artifacts`, preserving literal `LICENSE` filenames and verbatim external quotes).
- **Comparison and arrow glyphs in prose:** use Unicode `≤`, `≥`, `→`, `≠`, `×`, `−` (or LaTeX `\le`, `\ge`, `\to`, `\neq`, `\times`) — never raw ASCII `<=`, `>=`, `->`, `!=` outside code spans or verbatim quotes.
- **Quotation marks and headings:** typographic quotes in prose; straight quotes only inside code spans; sentence-case headings.
- **Vocabulary discipline:** exactly nine epistemic labels (`verified`, `proof-checked`, `paper-only`, `computer-assisted`, `conjecture`, `speculation`, `reported`, `derived`, `unverified`) and exactly ten finding classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).
- **Epistemic banner:** every paper, release note, and site page states plainly that **Erdős #142 remains open** for every $k \ge 3$ and that all publications are AI-assisted and unrefereed.

## 6. Automated enforcement commands

    python -B papers/suite/tools/lint_text.py --repo
    python -B papers/suite/tools/check_numbers.py
    python -B papers/suite/tools/check_constants.py
    python -B scripts/lint_math_prose.py --check
    python -B scripts/check_front_door.py
    python -B scripts/lean_sorry_fence_audit.py

The first four verify typography, numerical rounding, logarithmic base constants, and math-prose/LaTeX structural integrity; the fifth verifies front-door register synchronization; the sixth enforces the Lean zero-sorry/zero-forbidden-axiom fence.
- **Braced radicals, AMS delimiters, Latin abbreviations & standalone-monograph sobriety (`v0.19.9`):** Always brace radical arguments (`\sqrt{N}`, never `\sqrt N`); prefer AMS paired cardinality/modulus delimiters `\lvert S\rvert` over bare `|S|` in prose LaTeX; follow US academic English commas after `i.e.,` and `e.g.,` and US spellings (`analog`/`analogs`, `formalization`, `license`, `neighborhood`); and enforce Playbook v1.3 §5.6 sober non-hype titles and prose across every standalone AMS-LaTeX monograph and dossier as well as `papers/suite/`.
