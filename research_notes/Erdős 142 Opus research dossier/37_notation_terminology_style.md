AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, notation, terminology and style standard), 2026-12-01 PT.

# 37. Notation, terminology and style standard for Erdős #142, with an audit of the current texts

Written on 2026-12-01 at 11:32 PT (system clock). Audited snapshot: commit `c2aa10bf7735549c4288f9a298005f264be1a764` (the commit current when this pass started; the repository head moved to `fb4c61df10fec974eada50f6298da4b9dd494da7` during the pass and was not re-audited). Scouting and design pass: nothing outside this notes folder was changed. The machine-checkable form of this standard is `reconciled/STYLE_lint_spec.md`, with the reference runner `reconciled/tools/style_lint.py`.

Problem context (unchanged by this note): Erdős Problem #142 asks for an asymptotic formula for $r_k(N)$, the largest size of a subset of $\{1,\dots,N\}$ with no nontrivial $k$-term arithmetic progression. It is open. Nothing here solves it, and nothing here is a result about $r_k(N)$.

## 0. Summary and the decisions this standard makes

**What was done.** (1) The conventions of the primary literature, of Mathlib and of formal-conjectures were recorded (§2). (2) One canonical symbol and one canonical phrase were fixed for every object, the repository’s own objects were defined precisely, and every symbol collision found was listed with a resolution (§3). (3) Typography, a LaTeX macro set, number and rounding rules, name and glyph rules were written (§4). (4) An English register and a claim-status vocabulary were written, with a crosswalk to the vocabularies already in use (§5). (5) Sixteen documents were scanned with a rule engine written for this pass (59 rules, 122 self-tests, all passing), six PDFs were checked for glyph and markup problems, and the 50 worst passages were listed with corrected text (§6). (6) The rule engine and rules were delivered as a lint specification (§7).

**The result in numbers** (snapshot `c2aa10b`, 16 documents, default profiles): 4,137 lint hits (9 errors, 2,047 warnings, 2,081 info). The best-typeset document is `papers/suite/E142-P1-Main-White-Paper.md` (5.5 error-plus-warning hits per 1,000 lines). The worst headline documents are `ATLAS.md` (633 per 1,000 lines) and `white-paper/ERDOS_142_ATLAS.md` (264 per 1,000 lines, with 516 formulas set as code spans), and the white-paper PDF prints raw `^{…}` and `x_y` notation (§6.3). Eighteen name collisions are listed in §3.2; four of them have mathematical content ($	heta_k$, $\alpha$, $H_3$, $n$), and one bracket convention ($\beta_k([D])$) collides with the ground-set bracket $[N]$. The repository already has three text linters; the new rule set is a superset in vocabulary and notation and leaves link and path checks to them (spec §1.1).

**The 13 decisions that need the owner’s or the planner’s yes** (each has a default that this standard already applies):

| id | decision | default in this standard |
|---|---|---|
| D1 | The spelling and meaning of “nontrivial” | “nontrivial”; a $k$-AP is nontrivial when its $k$ terms are pairwise distinct (for integers: $d\neq0$) |
| D2 | The argument letter of the problem’s function | $r_k(N)$ with $N$ the interval length; lowercase $n$ only for the length of a 0/1 word or after an explicit “for every length $n$” |
| D3 | The symbol for the bounded-difference density | $\beta_k(D)$ with $D$ an integer; $\beta_k(S)$ for a set $S$ of constrained steps; $\alpha_{k,D}$ and $\beta_k([D])$ retired |
| D4 | The symbol for the defect exponent, and the one for the log-power exponent | $\theta_k$ is the defect exponent only; the log-power exponent of hypothesis T2 becomes $\kappa_k$; the Rankin–O’Bryant exponent becomes $\xi_k=1/\lceil\log_2k\rceil$ (was $p_k$ and $\alpha$) |
| D5 | The symbol for the 3-AP hypergraph | $\mathcal H_3(N)$; $H_m$ stays the Heisenberg group |
| D6 | The meaning of `log` | natural logarithm everywhere; `ln` retired; any source that writes $\log=\log_2$ is converted when quoted |
| D7 | Mathematics in code spans | forbidden; formulas go in `$…$` (GitHub math) |
| D8 | Unicode in running text | single symbols and single-digit subscripts only (`k ≥ 3`, `r₃(N)`); everything else in math |
| D9 | Dashes, minus, quotes | U+2212 minus in prose, ASCII hyphen in math and code, en dash for ranges and joint authors, unspaced em dash for breaks, curly quotes |
| D10 | Spelling variety | US English throughout |
| D11 | Claim-status words | six prose statuses plus “derived here”, with the crosswalk of §5.2; “verified” never stands alone; an unrefereed preprint is never called a theorem or a proof |
| D12 | Results about variants | every such result carries a scope sentence (§3.4) |
| D13 | The dossier’s public name | “Erdős #142 Research Dossier”; the word “Opus” stays only in paths |

## 1. Evidence base and its limits

### 1.1 What was read, and how

| source | how it was read | label |
|---|---|---|
| Mathlib `Mathlib/Combinatorics/Additive/AP/Three/Defs.lean` (Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, the trusted worktree) | file read in full around the definitions and docstrings | verified (read) |
| formal-conjectures `FormalConjectures/ErdosProblems/142.lean` and `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` (revision `72c0a4648ab62d881b1d133312509813a348d6fd`) | files read in full | verified (read) |
| Kelley–Meka, arXiv:2302.05537 (79 pp.); Bloom–Sisask, arXiv:2309.02353 (9 pp.); Green–Tao, arXiv:1705.01703 (96 pp.); Leng–Sah–Sawhney, arXiv:2402.17995 (13 pp.); Peluse survey, arXiv:2509.22962 (26 pp.); Raghavan, arXiv:2603.27045v3 (24 pp., Theorem 1.4 only) | targeted question answered by a document-query tool over the PDF; not read line by line by me | reported |
| Elkin, arXiv:0801.4310; O’Bryant, arXiv:0811.3057; Elsholtz–Hunter–Proske–Sauermann, arXiv:2406.12290; Raghavan, arXiv:2603.27045 (abstract pages) | arXiv abstract page read | verified (read) |
| Green, *100 open problems* (Oxford preprint) | text extracted by an earlier pass; Problem 9 and its comments read | verified (read) |
| Green, *Arithmetic progressions*, J. London Math. Soc. 2026 (doi 10.1112/jlms.70483) | search excerpt only | reported |
| Erdős’s own notation in Er80 §1 (Rényi archive scan) | not re-read; taken from note `01_primary_sources_history.md` of this dossier, which read the scan | reported |
| Erdős–Turán 1936, Behrend 1946 | not read; Behrend’s bound is taken from Elkin’s abstract | unverified |
| the repository documents (16 audited, see §6) | read by script at the snapshot commit, plus targeted reading of about 40 passages | verified (read, scripted) |
| the six PDFs of `papers/suite/` and `white-paper/` | text extracted with `pdftotext`, fonts listed with `pypdf` | verified (computed) |

### 1.2 Limits

- The lint is a pattern engine. It cannot judge whether a sentence is true, only whether a form is the one the standard prescribes. Every rule has known false positives (spec §5).
- Page-by-page visual inspection of the PDFs was not done, and the PDF toolchain (`tectonic`, which would download a bundle) was not run, so “no missing glyph” means “no replacement character, no private-use code point, no unembedded font in the extracted text”, not “every glyph is visibly right”.
- The audit covers the documents listed in §6.2. The notes folder (about 60 files), `seats/`, `lab/` READMEs, the Lean sources and the HTML dossier were not scanned; the runner is meant for them next.
- No decision in this standard overrides the owner’s instructions or AGENTS.md; where AGENTS.md prescribes a form (nine labels, ten classes), this standard adds a crosswalk instead of replacing it.

## 2. What the literature does

### 2.1 Table

“Ground set” is the set the progression-free set lives in. “Free-set phrase” is the wording for a set without progressions. All quotations are single words or short phrases.

| source | extremal function and argument | ground set | progression phrase | free-set phrase | asymptotic notation, log, constants | evidence |
|---|---|---|---|---|---|---|
| Erdős, Er80 §1 (pp. 90–92) | $r_k(n)$, **the smallest $\ell$ such that any $\ell$ integers in $[1,n]$ contain a $k$-AP**, so one more than the maximum size | $[1,n]$ | $k$-AP | — | $r_k(n)=o(n)$ conjectured; $n\exp(-c_1(\log n)^{1/2})<r_3(n)<c_2n/\log\log n$ quoted | reported (note 01) |
| Elkin 2008, arXiv:0801.4310 | none; a set $S\subseteq\{1,\dots,n\}$ with $\lvert S\rvert$ | $\{1,2,..,n\}$ | “arithmetic triple” | “progression-free” (title) | $\Omega$ as a lower bound; $\log_2$ and $\log$ in one formula (Behrend’s form) | verified (abstract) |
| O’Bryant 2011, arXiv:0811.3057 | $r_k(N)$, “the largest size of a subset of $\{1,2,\dots,N\}$ that does not contain a $k$ element AP” | $\{1,\dots,N\}$ | “$k$ element AP”, “AP” | — | **$\log=\log_2$** in the stated bounds; $n=\lceil\log k\rceil$ is an integer parameter | verified (abstract) |
| Green–Tao 2017, arXiv:1705.01703 | $r_4(N)$, and $r_k(N)$ | $[N]:=\{1,\dots,N\}$ | “four elements in arithmetic progression” | not reported | $\ll$ or $O$; $\log N$; $r_4(N)\ll N(\log N)^{-c}$ | reported (query) |
| Kelley–Meka 2023, arXiv:2302.05537 | no extremal function named in the tool’s answer; $\lvert A\rvert$, density $\delta=\lvert A\rvert/N$ | $\{1,\dots,N\}$ | “non-trivial three-term arithmetic progression” | — | $o,O,\Omega,\ll,\gg,\asymp$ listed; $\exp(-c(\log N)^{1/12})$ | reported (query) |
| Bloom–Sisask 2023, arXiv:2309.02353 | none; $\lvert A\rvert\le\exp(-c(\log N)^{1/9})N$ | $\{1,\dots,N\}$ | “non-trivial three-term arithmetic progressions” | — | $O$; density $\alpha=\lvert A\rvert/q^n$ in the $\mathbb{F}_q^n$ part | reported (query) |
| Leng–Sah–Sawhney 2024, arXiv:2402.17995 | $r_k(N)$ | $[N]=\{1,\dots,N\}$ | “$k$-term arithmetic progressions” | — | $f=O(g)$, $f\ll g$, $g=\Omega(f)$, $g\gg f$; $r_k(N)\ll N\exp(-(\log\log N)^{c_k})$, constant $c_k$ depends on $k$ | reported (query) |
| EHPS 2024, arXiv:2406.12290 | none in the abstract; “maximum size of subsets $A\subseteq\{1,\dots,N\}$ or $A\subseteq\mathbb{F}_p^n$ not containing three-term arithmetic progressions” | $\{1,\dots,N\}$, $\mathbb{F}_p^n$ | “three-term arithmetic progressions” | — | quasipolynomial improvement of Behrend; $(cp)^n$ with $c>1/2$ | verified (abstract) |
| Raghavan 2026, arXiv:2603.27045v3 | none; $A\subset\{1,\dots,N\}$, $\lvert A\rvert\le\dots N$ | $\{1,\dots,N\}$ | “nontrivial three-term arithmetic progressions” | — | abstract prints `\exp(-c\log(N)^{1/6}\log\log(N)^{-1})N`; Theorem 1.4 (query) prints `\exp(-\Omega(\log(N)^{1/6}\log\log(N)^{-1/6}))N` | verified (abstract); reported (Theorem 1.4) |
| Peluse survey 2025, arXiv:2509.22962 | $r_k(N)$ | $[N]$ | “$k$-term arithmetic progressions” | “progression-free”, “AP-free”, “free of nontrivial $k$-term arithmetic progressions” | $o,O,\ll,\gg$; Kelley–Meka printed as $\lvert A\rvert/N=O(1/\exp(C(\log N)^{1/12}))$ | reported (query) |
| Green, *100 open problems* | $r_k(N)$; $r_k(G)$ for a finite abelian group $G$ | $[N]$ | “nontrivial $k$-term progressions” | “without” | $\ll$; $Ne^{-c(\log N)^{\beta}}$; $\exp\exp$ for a double exponential | verified (read) |
| Mathlib | `rothNumberNat N` (3-AP only), `addRothNumber s` for a finset $s$; predicate `ThreeAPFree` (additive form of `ThreeGPFree`) | `Finset.range N` $=\{0,\dots,N-1\}$ | “non-trivial arithmetic progression of length three”; formally $a+c=b+b\Rightarrow a=b$ | “3AP-free”, “Salem–Spencer” (cited) | `Real.log`; docstring cites Bloom–Sisask 2020 only | verified (read) |
| formal-conjectures #142 | `r k N` $:=$ `Set.IsAPOfLengthFree.maxCard k N`; $k,N:\mathbb{N}$ | `Finset.Icc 1 N` | `IsAPOfLength l` (a **set** of $l$ elements); non-trivial is encoded as `l ≤ 1` | `Set.IsAPOfLengthFree s l` | `~[atTop]` ($\sim$), `=o[atTop]`, `=Θ[atTop]` ($\asymp$); `Real.log` | verified (read) |

### 2.2 What follows from the table

1. **The extremal function is $r_k(N)$ almost everywhere, with a capital $N$ as the interval length.** Exceptions: Erdős’s own $r_k(n)$, which is the maximum size **plus one** (note 01, from the Er80 scan), and the three papers that avoid naming a function. Citing “Erdős’s $r_k(n)$” without the shift silently changes values by one. The standard says: our $r_k(N)$ is the maximum size; Erdős’s is $r_k(N)+1$.
2. **The ground set is $\{1,\dots,N\}$ or $[N]$.** Mathlib uses $\{0,\dots,N-1\}$ (`Finset.range N`); the sizes agree by translation, so `rothNumberNat N` equals $r_3(N)$, but a formal statement written over `range` is not literally the problem’s statement.
3. **“Nontrivial” is spelled both ways and defined three ways.** Hyphenated: Kelley–Meka, Bloom–Sisask, Mathlib, formal-conjectures. Closed: Green, Raghavan, Peluse. Definitions: $d\neq0$ (informal); “the $k$ terms are distinct” (formal-conjectures, via the cardinality of the set); $a+c=b+b\Rightarrow a=b$ (Mathlib, for $k=3$). For the integers these agree. In $\mathbb{Z}/n\mathbb{Z}$ and $\mathbb{F}_p^n$ they can differ ($d\neq0$ does not force distinct terms when the order of $d$ is less than $k$), so the standard defines nontrivial by **distinct terms** (§3.1).
4. **The names for the free set are not settled.** “Progression-free” (Elkin, Peluse), “AP-free” (Peluse), “3AP-free” (Mathlib), “Salem–Spencer set” (Mathlib docstring, Wikipedia), “cap set” (only in $\mathbb{F}_3^n$, where it coincides with “no three collinear points”), and Green’s “without nontrivial $k$-term progressions”. No source uses “$k$-AP-free” as a term of art; this repository does, defensibly.
5. **Asymptotic notation.** $\ll$ and $O$ dominate; $\Omega$ has two standard meanings (Knuth: $g=\Omega(f)$ means $f=O(g)$; Hardy–Littlewood: $f$ is not $o(g)$). Elkin and Leng–Sah–Sawhney use the first; the standard avoids $\Omega$ and writes $\gg$. Formal-conjectures encodes “asymptotic formula” as $\sim$ and “order of magnitude” as $\Theta$.
6. **`log` has no default base.** Natural in Green–Tao, Leng–Sah–Sawhney, Mathlib; $\log_2$ in O’Bryant’s displayed bounds; Elkin and Behrend’s printed form mixes $2^{2\sqrt2\sqrt{\log_2n}}$ with a bare $\log^{1/4}n$. A quotation must say which.
7. **Constants.** $c,C$ absolute; $c_k$ depends on $k$ (Leng–Sah–Sawhney); Raghavan: “for some absolute constant $c>0$”. A statement that compares two numerical constants (2.219010 versus 2.220039) is about specific numbers, not “some constant”, and must say so.
8. **Size or density.** The Roth line states bounds on $\lvert A\rvert\le N\exp(\dots)$ (Bloom–Sisask, Raghavan, the Kelley–Meka abstract) or on $\delta=\lvert A\rvert/N$; the problem’s statement is on $r_k(N)$ itself. The repository’s $\alpha_k(N)=r_k(N)/N$ is the density of an extremal set.
9. **Iterated logarithms are typeset ambiguously in print.** `\log\log(N)^{-1/6}` can be read as `\log(\log(N)^{-1/6})`, and `\log(N)^{1/6}` as `\log(N^{1/6})`. Raghavan’s abstract and Theorem 1.4 differ for this reason or for a typo (§3.3, item 7).
10. **Upstream defects, not ours.** The `rothNumberNat` docstring in Mathlib cites Bloom–Sisask 2020 and not Kelley–Meka; `erdos_142.variants.lower` in formal-conjectures is named “lower” but states an **upper** bound ($r_k(N)=o(N/\log N)$, for $1<k$); the main theorem `erdos_142` quantifies over every $k$, including $0,1,2$ (§3.1, item 4).

## 3. The standard: notation and terminology

The rules below are normative for new text and for every document touched by an improvement wave. “Canonical” means the form to write; “allowed” means acceptable but not preferred; “banned” means the lint reports it. Where a repository form already exists and is sound, it is kept.

### 3.1 Objects, symbols and phrases

| # | object | canonical symbol | canonical phrase | allowed | banned or retired | note |
|---|---|---|---|---|---|---|
| 1 | ground set | $[N]=\{1,\dots,N\}$ | “the interval $[N]$” | $\{1,\dots,N\}$ at first definition; “the integers $1,\dots,N$” | $\{0,\dots,N-1\}$ for $[N]$ (Mathlib’s `range N`; sizes agree by translation, say so); $[1,N]$ (a real interval) | A 0/1 word of length $n$ lives on $[n]$. |
| 2 | site | — | “site”: an element of $[n]$ regarded as a position of a 0/1 word; “occupied site”: a position carrying 1 | “position” | “site” for a group element without saying so | 140 uses in the white paper, 9 in `README.md`; define at first use (finding F21). |
| 3 | progression | $\{a,a+d,\dots,a+(k-1)d\}$ | “$k$-term arithmetic progression ($k$-AP)”, then “$k$-AP” | “three-term” (and “four-term”, …) when $k$ is a number; “arithmetic progression of length $k$” when discussing `IsAPOfLength` | “$k$-length AP”, “$k$-element AP”, “AP of $k$ terms” | Integer case: $d\ge1$ after reordering. |
| 4 | nontrivial | — | a $k$-AP is **nontrivial** when its $k$ terms are pairwise distinct (integers: $d\ne0$; in $[N]$, $d\ge1$) | — | “non-trivial”, “nonconstant”, “nondegenerate”, “proper” | The problem is stated for $k\ge3$ only. For $k\le2$ the value depends on the definition: formal-conjectures gives $r_0(N)=r_1(N)=N$ and $r_2(N)=1$, while “contains no $k$-term progression” read literally gives $r_1=r_0=0$ (finding F26). |
| 5 | free set | “$k$-AP-free” | “a $k$-AP-free subset of $[N]$ contains no nontrivial $k$-AP” | “progression-free” once $k$ is fixed; “free of nontrivial $k$-term arithmetic progressions”; **Salem–Spencer set** for a 3-AP-free set of integers (historical name); **cap set** only for $\mathbb{F}_3^n$ | “AP free”; “3AP-free” outside Lean identifiers; “cap set” for integer or cyclic sets | In $\mathbb{F}_3^n$ a cap set is a set with no three distinct collinear points, equivalently 3-AP-free. |
| 6 | extremal function | $r_k(N)=\max\{\lvert A\rvert:A\subseteq[N],\ A\text{ is }k\text{-AP-free}\}$ | “the largest size of a $k$-AP-free subset of $[N]$” | “the extremal function”; “the Roth number” for $k=3$ (`rothNumberNat N`); $r_k(G)$ for a finite group $G$ (Green) | $A_k(m)$; $R_k(n)$; `r(N)` without $k$; Erdős’s $r_k(n)$ without saying it is $r_k(n)+1$ | Erdős’s own $r_k(n)$ (Er80) is the smallest $\ell$ such that any $\ell$ integers of $[1,n]$ contain a $k$-AP, i.e. $r_k(n)+1$ in this notation. |
| 7 | density | $\alpha_k(N)=r_k(N)/N$ | “the extremal density” | — | $a(k,N)$, $\delta(N)$, $\delta(L)$, $\alpha_{k,D}$ | $\delta(A)=\lvert A\rvert/N$ is reserved for a set $A$ (as in Kelley–Meka and Bloom–Sisask). |
| 8 | asymptotic formula | $r_k(N)\sim F_k(N)$ | “an asymptotic formula for $r_k(N)$: an explicitly given function $F_k$ with $r_k(N)/F_k(N)\to1$” | “asymptotic equivalence” | “asymptotic” alone; “the shape of $r_k(N)$”; “pinned down” | “Explicit” is an informal convention. The literal formal-conjectures statement is satisfied by $F_k=r_k$, so the mathematical content is the informal formula class (AGENTS.md, known traps). |
| 9 | order of magnitude | $r_k(N)\asymp_kF_k(N)$ | “the order of magnitude of $r_k(N)$” | $\Theta$ in formal text | “rough size”, “growth rate” | $f\asymp g$ means $f\ll g$ and $g\ll f$. |
| 10 | asymptotic notation | $\sim$, $o$, $O$, $\ll$, $\gg$, $\asymp$; $\ll_k$ for dependence on $k$ | as in `papers/suite/common/notation.md` | — | $\Omega$ (two meanings in the literature; write $\gg$) | $f\ll g$ and $f=O(g)$ are synonyms; fix one per document. |
| 11 | defect | $G_k(N)=\log\bigl(N/r_k(N)\bigr)=-\log\alpha_k(N)$ | “the defect” | — | “deficit”, “deficiency”, “gap” (a register class) | Nonnegative, nondecreasing is **not** claimed; $G_k(N)\to\infty$ is Szemerédi’s theorem. |
| 12 | normalized exponent | $e_k(N)=\log G_k(N)\big/\log\log N$ | “the normalized defect exponent” | — | — | Defined when $G_k(N)>0$ and $N\ge16$ (so that $\log\log N>1$). |
| 13 | defect exponent | $\theta_k=\lim_{N\to\infty}e_k(N)$ if the limit exists; $\underline\theta_k=\liminf$, $\overline\theta_k=\limsup$ | “the defect exponent” | — | $\theta_k$ for any other exponent | For $k=3$: $1/6\le\underline\theta_3\le\overline\theta_3\le1/2$ (Raghavan 2026, a preprint, for the lower end; Behrend for the upper end). |
| 14 | exponent window | $[\underline\theta_k,\overline\theta_k]$ | “the defect-exponent window” | “the exponent window” | “the shape window”; “the 1/9 frontier” (superseded for $k=3$) | A window for an exponent is not a window for $r_k$; the problem asks for the full formula. |
| 15 | targets | T-exponent, T-constant, T-multiplicative, T-relative (`ATLAS.md` §1) | “target” | — | — | Only T-relative is Erdős #142. The prefix “T-” also names hypotheses T1–T5 and the count $T(N,j)$ (collision 9 in §3.2). |
| 16 | log-power exponent | $\kappa_k$ in $r_k(N)=N/(\log N)^{\kappa_k+o(1)}$ | “the log-power exponent” | — | $\theta_k$ (current white-paper hypothesis T2) | Under hypothesis T2, $G_k(N)=(\kappa_k+o(1))\log\log N$, so the defect exponent would be $0$. |
| 17 | staircase exponent | $\xi_k=1/\lceil\log_2k\rceil$ | “the Rankin–O’Bryant exponent” | “the staircase exponent” | $p_k$, $\alpha$ | $r_k(N)\ge N\exp(-C_k(\log N)^{\xi_k})$ (Rankin, O’Bryant); $\xi_3=\xi_4=1/2$. |
| 18 | bounded-difference function | $f_{k,D}(n)$; $f_D:=f_{3,D}$ | “the largest size of $A\subseteq[n]$ with no nontrivial $k$-AP of common difference $d\le D$” | “the largest number of ones in a 0/1 word of length $n$ …” | $f(n)$ without indices | $f_{k,D}(n)\ge r_k(n)$; non-increasing in $D$. Here $n$ is a word length (collision 6). |
| 19 | bounded-difference density | $\beta_k(D)=\lim_nf_{k,D}(n)/n=\inf_nf_{k,D}(n)/n$ | “the bounded-difference density at cutoff $D$” | “cutoff density” | $\alpha_{k,D}$; $\beta_k([D])$ for an integer $D$ | For a set $S\subseteq\mathbb{N}$ of constrained steps write $\beta_k(S)$; then $\beta_k(D)=\beta_k(\{1,\dots,D\})$, and e.g. $\beta_3(\{1,\dots,19\}\cup\{27\})$ is legitimate. |
| 20 | cutoff | $D$ | “cutoff $D$” | “the cutoff” | “cut-off”; “window” (reserved for the exponent window) | $D$ is the largest constrained difference. |
| 21 | plateau | — | a maximal run of consecutive cutoffs on which $\beta_k$ is constant | — | “flat region” | Example: $\beta_3(D)=3/13$ for $39\le D\le51$. |
| 22 | scale comparison | $L_D=(k-1)D+1$ | “the sandwich” | — | — | $L_D\beta_k(D)\le r_k(L_D)\le(L_D+D)\beta_k(D)$ (white paper, section on the D-flow; P1 Theorem 5.3 for $k=3$). |
| 23 | saturation | $s_k(N)$ | “saturation number”: the least size of an inclusion-maximal $k$-AP-free subset of $[N]$ | “saturated” (inclusion-maximal) | “maximal” when “maximum” is meant | A **maximum** set has size $r_k(N)$; a **maximal** (saturated) set cannot be extended; $s_k(N)\le\lvert A\rvert\le r_k(N)$ for every inclusion-maximal $A$. |
| 24 | the three flows | N-flow, D-flow, $k$-flow | N-flow: the sequence $N\mapsto\alpha_k(N)$ with the density-increment scheme that bounds it; D-flow: $D\mapsto\beta_k(D)$; $k$-flow: $k\mapsto\xi_k$ with the Rankin–O’Bryant constructions | “ladder” for the finite part of the D-flow | “flow” for a workflow or pipeline; “the flows commute” without “at fixed $k$” | These are sequences, not dynamical systems; the word is a metaphor taken from renormalization language. A theorem says “the sequence $D\mapsto\beta_k(D)$”. |
| 25 | relaxations and counts | $\mathrm{SA}_1(N)$, $\mathrm{SA}_1^{+}(N)$, $U(N)=\mathrm{SA}_{R2}(N)$, $\Lambda_2(N)$, $I_k(N)$, $T(N,j)$, $Z_N(z)$ | “first-round Sherali–Adams value”, “first PSD lift”, … | — | $G(N)$ for the PSD lift; $L_2(n)$ | $\Lambda_2(N)$ replaces $L_2(n)$ (Lasserre value; fixes the $n/N$ and $L$ collisions). A bound on a relaxation is about the relaxation. |
| 26 | hypergraph and Heisenberg group | $\mathcal H_3(N)$; $H_m$ | “the 3-uniform hypergraph of 3-APs in $[N]$”; “the Heisenberg group of order $m^3$” | — | $H_3(N)$ | $H_3$ is both a hypergraph and a group (collision 4). |
| 27 | cyclic and group versions | $r_k(\mathbb{Z}/n\mathbb{Z})$, $r_k(G)$ | “the largest $k$-AP-free subset of $\mathbb{Z}/n\mathbb{Z}$” | $\mathrm{cap}_3(\mathbb{Z}_n)$ only as the OEIS alias of A304884 | “cap” for a cyclic group | Define “nontrivial” by distinct terms in a group. |
| 28 | constants | $c,C$ absolute; $c_k,C_k$ depending on $k$ only; named numerical constants carry a source subscript | “for some absolute constant $c>0$” | — | “some constant” in a comparison of two numbers | $C_{\mathrm{EHPS}}=2\sqrt{\log(24/7)}=2.22003935\ldots$; $2\sqrt{\log(250/73)}=2.21901011\ldots$ (§4.4). |
| 29 | logarithm | $\log$ (natural), $\log_2$; $\log\log N$ | “the natural logarithm” stated once per document | — | $\ln$, $\lg$, `loglog`, $\log^{(2)}$ | Convert sources that write $\log=\log_2$ (O’Bryant) when quoting. |
| 30 | dossier | “Erdős #142 Research Dossier” | — | — | “the Opus dossier” | A multi-AI product; the word “Opus” remains in paths (`opus-dossier/`, the notes folder). |

### 3.2 Collisions found, and their resolution

Each row is a symbol or word that currently denotes two or more objects in the audited texts. Locations are at the snapshot commit.

| # | symbol | meanings found | resolution |
|---|---|---|---|
| 1 | $\theta_k$ | (i) the defect exponent: `ATLAS.md` §1 table (T-exponent), white paper lines 102 and 760; (ii) the log-power exponent of hypothesis T2: `white-paper/ERDOS_142_ATLAS.md` line 649, with the falsification line 651 | (i) keeps $\theta_k$; (ii) becomes $\kappa_k$ |
| 2 | $\alpha$ | (i) $\alpha_k(N)=r_k(N)/N$; (ii) $\alpha_{k,D}$ for the bounded-difference density (`ATLAS.md` line 251: α_{3,14..16} = 6/19; 15 uses in the audited documents); (iii) $\alpha=1/\lceil\log_2k\rceil$ in the dyadic variation bound (`ATLAS.md` line 102); (iv) the exponent of a power-law fit $\beta_3(D)\approx aD^{-\alpha}$ (P1 §5); (v) a density in Bloom–Sisask | (i) only; (ii) → $\beta_k(D)$; (iii) → $\xi_k$; (iv) a local exponent introduced as “for an exponent $b>0$” |
| 3 | $\delta$ | $\delta(A)=\lvert A\rvert/N$ for a set (Kelley–Meka); $\delta(L_D)=r_k(L_D)/L_D$ (17 uses in `ATLAS.md` and the white paper) | $\delta(A)$ for sets; $\delta(L_D)$ → $\alpha_k(L_D)$ |
| 4 | $H_3$ | the hypergraph $H_3(N)$ (P1 symbol table, P3, P5); the Heisenberg group $H_m$ and $H_4$ (P1 Claim 17) | hypergraph → $\mathcal H_3(N)$ |
| 5 | $G$ | defect $G_k(N)$; legacy PSD lift $G(N)$ (before v0.5.0, still in the history rows) | $G_k(N)$ only; the lint reports a bare $G(N)$ |
| 6 | $n$ | word length in $f_{k,D}(n)$; a generic length in $r_3(n)/(n+D)$ and $L_2(n)$; $n=\lceil\log k\rceil$ in O’Bryant (the dossier report copies it) | word length only; use $N$ for the interval; call O’Bryant’s integer $s$ |
| 7 | $p$, $q$, $p_k$ | a prime $p$ ($\mathbb{Z}/p\mathbb{Z}$, digit deletion); the target density $p/q$ of a certificate $q\,f_{k,D}(n)\le pn+M$; the staircase exponent $p_k$ (`README.md` T1 row, `ATLAS.md` k-flow) | prime and certificate keep $p,q$; staircase → $\xi_k$ |
| 8 | $C$ | an absolute constant; the ternary set $C_t$ at $N=3^t$; Rankin’s $C_m$; the numerical $C=2\sqrt{\log(24/7)}$ | the ternary set becomes $K_t$; numerical constants get a source subscript |
| 9 | $T$ | hypotheses T1–T5; targets T-exponent … T-relative; the count $T(N,j)$ (A334187); $T(N,r)$ in the log-concavity ratio | keep $T(N,j)$ (OEIS); write “Hypothesis T2” and “target T-relative” in full |
| 10 | “cap” | $\mathrm{cap}_3(\mathbb{Z}_n)$ for a cyclic group (A304884); cap sets in $\mathbb{F}_3^n$ | $r_3(\mathbb{Z}/n\mathbb{Z})$; “cap” only for $\mathbb{F}_3^n$ |
| 11 | $[\,\cdot\,]$ | the ground set $[N]$; the constrained-step set in $\beta_k([D])$ (`CLAIMS.md`, `BOUND_ZOO.csv`, `AUDIT_DOC_MAP.md`); a real interval $[1,N]$ | $\beta_k(D)$; $\beta_k(S)$ for a set; $[N]$ only for the ground set |
| 12 | $s$ | the saturation number $s_k(N)$; the size $s$ of a maximal set (`README.md` line 44); proposed $s=\lceil\log_2k\rceil$ | $s_k(N)$ only; sizes are $\lvert A\rvert$; use $m$ for the integer $\lceil\log_2k\rceil$ |
| 13 | $L$ | $L_D=(k-1)D+1$; Lasserre $L_2(n)$; Bloom–Sisask’s $\mathcal L(\alpha)$ | Lasserre value → $\Lambda_2(N)$ |
| 14 | “window” | the exponent window $[1/6,1/2]$; “a window of length $m\le2D+1$” (P1 proof); the “cutoff window” | “window” only for the exponent window; use “block” for a substring |
| 15 | “frontier” | the file `FRONTIER.md`; “the frontier” as the best known bounds; “frontier lists” (families of certificates) | always “as of DATE”; “frontier lists” → “boundary lists” |
| 16 | “flow” | N-, D-, $k$-flows; a workflow | only the three defined flows |
| 17 | “verified” | register label meaning “checked against a primary source” (P2 §1.2); prose “verified” meaning “proved” or “computed” | §5.2 |
| 18 | “defect” / “deficit” | the same object (`ATLAS.md` 5 and 8 uses; white paper 34 and 12 uses) | “defect” |

### 3.3 How to write asymptotic statements

1. **Quantify the constants first.** “There is an absolute constant $c>0$ such that for all $N\ge16$, $r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$.” Never “$r_3(N)\le N\exp(-(\log N)^{1/6-o(1)})$” without saying the $o(1)$ is as $N\to\infty$.
2. **Parenthesize powers of logarithms.** $(\log N)^{1/6}$, $(\log\log N)^{-1/6}$, $\exp\bigl(-c(\log N)^{1/12}\bigr)$. The forms `\log(N)^{1/6}` and `\log\log(N)^{-1/6}` are ambiguous (§2.2, item 9).
3. **State equivalences with their domain.** $f\sim g$ presupposes $g(N)\ne0$ for large $N$; for $r_k$ this holds ($r_k(N)\ge1$ for $N\ge1$) and an equivalent candidate inherits positivity.
4. **Compare numerical constants as numbers.** “For every $C>2\sqrt{\log(250/73)}$ and all sufficiently large $N$, $r_3(N)\ge N\exp(-C\sqrt{\log N})$” is a statement about a specific number (a preprint-level result of an external author, replayed locally); it is not “a better constant”.
5. **Name the order of limits** in any iterated limit, and say “at fixed $k$” when comparing the three flows.
6. **Finite statements say their range**: “for $D\le51$”, “at $N=17$”. “Exact” without a range is banned.
7. **Raghavan’s bound has two printed forms.** The arXiv abstract (v3) prints `\exp(-c\log(N)^{1/6}\log\log(N)^{-1})N`, which reads as $(\log N)^{1/6}/\log\log N$; Theorem 1.4, as extracted by a query tool, prints `\exp(-\Omega(\log(N)^{1/6}\log\log(N)^{-1/6}))N`, which reads as $(\log N/\log\log N)^{1/6}$. The second is stronger. The repository uses the second (`README.md` line 15, `ATLAS.md` line 17, P1 line 18), and P5 already says “the abstract form is weaker”. Until a human has read Theorem 1.4 in the PDF, write the second form with the words “Theorem 1.4 as printed, unrefereed preprint”. Label: reported, unverified by a full read (finding F07).

### 3.4 How to state a result on a variant so that it cannot be read as progress on #142

A result about the bounded-difference model, a relaxation, a finite range, a group, a counting variant or an analogue has five slots. A sentence that fills all five cannot be mistaken for a statement about $r_k(N)$.

1. **Object.** The function by its symbol: $f_{k,D}$, $\beta_k(D)$, $\mathrm{SA}_1(N)$, $s_k(N)$, $r_3(\mathbb{Z}/n\mathbb{Z})$, $I_k(N)$. Never “the AP problem”, “Roth’s problem” or “the density of progression-free sets” for these.
2. **Regime.** Finite range, fixed parameter, every $D$, along a set of $N$, off an exceptional set, or as $N\to\infty$.
3. **Direction and strength.** Upper, lower, exact, or an interval; and which target of §3.1 row 15 it reaches, if any.
4. **Status.** One of the six words of §5.2.
5. **Non-implication.** One sentence: either “this is not a bound on $r_k(N)$” or the exact transfer theorem with its loss (for the sandwich: the loss factor $1+D/L_D$, and only at the scales $L_D$).

The test: replace the result’s symbol by $r_k(N)$. If the sentence is then false or unproved, the original sentence is about a variant and must say so.

**Template.** “For every cutoff $D$ with $39\le D\le51$, $\beta_3(D)=3/13$ (certificate-checked by two independent programs). This is a statement about the bounded-difference density, not about $r_3(N)$, and it does not change the defect-exponent window $[1/6,1/2]$.”

**Banned wordings** (the lint reports the first two): “solves”, “resolves”, “settles”, “progress on Erdős #142” for anything but a bound on $r_k(N)$ or a proof about the defect exponent; “the true density” for a finite computation; “new bound for Roth” for a relaxation; “exact” without a range; “for all $N$” where the data are finite.

## 4. Typography

### 4.1 Where mathematics goes

| situation | write | never write |
|---|---|---|
| a symbol with an argument, a second index, a fraction, a sum, a set-builder or an exponent with structure | GitHub math: `$r_k(N)\ge N\exp(-C\sqrt{\log N})$` | the same text in a code span; a raw `r_k(N)` or `x^{1/6}` in prose |
| a single symbol or a short relation in running text | Unicode: `k ≥ 3`, `α`, `θ`, `r₃(N)` (single-digit subscript only) | `k>=3`, `k≥3` without spaces in prose |
| a displayed formula | `$$…$$` with blank lines around it, or a `` ```math `` block | a display inside a table cell |
| a file, command, identifier, literal data | code span | mathematics in a code span (rule ST-T29: 963 hits in 7 documents) |
| a table cell | short Unicode, or `$…$` for anything with a subscript pair | a formula that needs a pipe character |
| a document generated from a register | the generator renders typeset forms (`STYLE-R1` in the lint spec) | ASCII storage forms such as `beta_3([27])` in a rendered view |

Pandoc-generated Markdown uses the GitHub backtick form `` $`…`$ ``; the lint treats it as math. Source Markdown written by hand uses `$…$`. Do not mix the two forms in one file.

**Unicode subscripts and superscripts.** Digits only: ₀–₉, ⁰–⁹, ², ³. Never the subscript letters (ₖ, ₙ, U+2096 occurs 8 times and is missing from many fonts). Never two subscript digits in a row (`r₆₅` reads as $r_{65}$ or as $r_6\cdot5$; the white paper uses it once at line 1984).

### 4.2 The LaTeX macro set (PDF build only)

GitHub’s MathJax cannot expand project macros, so Markdown sources never contain them (lint rule ST-T31). The set below is for the generated `amsart` sources (`papers/suite/tex`, `white-paper`). It is loaded with `pandoc -H` or from a `.sty`, and it fixes the spelling of the standard’s objects.

```latex
% e142-macros.sty -- PDF build only; Markdown sources must not use these.
\usepackage{amsmath,amssymb,amsthm,mathtools}
\newcommand{\NN}{\mathbb{N}}\newcommand{\ZZ}{\mathbb{Z}}
\newcommand{\RR}{\mathbb{R}}\newcommand{\FF}{\mathbb{F}}
\newcommand{\intN}[1]{[#1]}                          % [N] = {1,...,N}
\newcommand{\rk}[2][k]{r_{#1}(#2)}                   % \rk{N} = r_k(N), \rk[3]{N} = r_3(N)
\newcommand{\dens}[2][k]{\alpha_{#1}(#2)}            % extremal density
\newcommand{\defect}[2][k]{G_{#1}(#2)}               % G_k(N) = log(N/r_k(N))
\newcommand{\bdens}[2][k]{\beta_{#1}(#2)}            % beta_k(D)
\newcommand{\fkD}[3][k]{f_{#1,#2}(#3)}               % f_{k,D}(n)
\newcommand{\AP}{\mathrm{AP}}                        % k-\AP only inside math
\newcommand{\eps}{\varepsilon}
\DeclareMathOperator{\lcm}{lcm}
\DeclarePairedDelimiter{\abs}{\lvert}{\rvert}
\DeclarePairedDelimiter{\floor}{\lfloor}{\rfloor}
\DeclarePairedDelimiter{\ceil}{\lceil}{\rceil}
```

The current preamble defines four macros and none of these (`papers/suite/tex/*.tex` come from pandoc with `newunicodechar` entries for subscript digits). Standard LaTeX operators are used unchanged: `\log`, `\exp`, `\max`, `\min`, `\gcd`, `\lim`, `\liminf`, `\limsup` (the last two need `\DeclareMathOperator` in some classes). Iterated logarithms are written `\log\log N`, not by a macro.

### 4.3 Symbols and spacing

- **Relations.** In prose: ≤ ≥ ≠ ≈ ≡ → ⇒ with a normal space on each side (rule ST-T12). In math: `\le \ge \ne \approx \equiv \to \Rightarrow`. Never `<=`, `>=`, `!=`, `->`, `=>` outside code (ST-T03, an error), never `\leq`/`\geq` (ST-T17), never `\<=` (ST-T04).
- **Minus.** In prose a true minus U+2212 (`−0.5`, `N − 1`). In math, code and data the ASCII hyphen. The hyphen is for compounds only (`k-term`, `bounded-difference`).
- **Dashes.** En dash U+2013, no spaces, for numeric ranges (23–26) and for joint authors and two-person compounds (Kelley–Meka, Salem–Spencer, Sherali–Adams, Erdős–Turán); a single hyphenated surname keeps the hyphen (Heath-Brown). Em dash U+2014, no spaces, for a break in a sentence, at most one per 150 words. A spaced hyphen or `--` is never a dash (ST-T07, ST-T08).
- **Multiplication.** `×` U+00D7 in prose, `\times` in math, `\cdot` for a product of terms in a display. Never `x` or `*` between numbers (ST-T13).
- **Ellipsis.** `\dots` in math (ST-T22), `…` in prose (ST-T22b).
- **Units and symbols.** A space before `%` is not used; write 5%; times as ISO 8601 with a zone (`2026-12-01 10:47 PT`).
- **No-break spaces.** Only deliberate ones, before units and in `k ≥ 3`; never as indentation (the P3 table uses 192 of them, finding F14). In LaTeX use `~` and `\,`.

### 4.4 Numbers and rounding

- **Digits.** Thousands commas in prose and tables (10,000); in math write `10{,}000` because a bare comma gets a following space (ST-T30). Decimal point for decimals. Integers of 15 digits or more: scientific notation with an exact statement (“5,559,060,566,555,523 = 27¹¹”) or `5.56 \times 10^{15}` with a rounding word.
- **Exact versus decimal.** Print an exact integer or a reduced fraction. A decimal beside it is rounded to nearest and marked with ≈. (This is `docs/NOTATION.md` §4, kept.)
- **Bounds.** Round in the direction that **weakens** the claim: lower endpoints down, upper endpoints up; a threshold in “for every $C>t$” up; the bound “$r\ge\dots$” with a constant $C$ in “$\exp(-C\sqrt{\log N})$” up.
- **Worked example (computed for this note).** $2\sqrt{\log(250/73)}=2.2190101187\ldots$ and $2\sqrt{\log(24/7)}=2.2200393521\ldots$. Printing the first as “2.219010” with ≈ is correct. Using “2.219010” as the threshold in “for every $C>2.219010$” would be false for $C\in(2.219010,\,2.2190101187]$; the safe form is “for every $C>2.219011$”, or the exact expression. P1 line 18 (“a further Lean-checked improvement to $2.219010$”) and the README row must keep ≈ or the expression (finding F22). Behrend’s constant is $2\sqrt{2\log2}=2.3548200450\ldots$ (checked against Elkin’s $2^{2\sqrt2\sqrt{\log_2n}}$).
- **Percentages and ratios.** One decimal at most unless a bound is being stated.

### 4.5 Names and diacritics

Prose and titles use the correct Unicode; URLs, file names, BibTeX keys and `erdosproblems.com` stay ASCII. BibTeX uses TeX accents (the existing `refs.bib` does: `Szemer{\'e}di`, `Csajb{\'o}k`).

| name | prose (Unicode) | BibTeX | wrong forms found |
|---|---|---|---|
| Erdős | Erdős (o with double acute, U+0151) | `Erd{\H o}s` | Erdos (15 hits in 16 documents), Erdös (U+00F6), Erdõs |
| Szemerédi | Szemerédi | `Szemer{\'e}di` | Szemeredi (4, e.g. report line 679) |
| Turán | Turán | `Tur{\'a}n` | Turan (1) |
| Sárközy | Sárközy | `S{\'a}rk{\"o}zy` | Sarkozy |
| Csajbók | Csajbók | `Csajb{\'o}k` | Csajbok (4: P5 line 181, `CLAIMS.md`) |
| Kıral | Kıral (dotless ı, U+0131) | `K{\i}ral` | Kiral (10: `CLAIMS.md`, P5, the dossier report) |
| Łaba | Łaba | `{\L}aba` | — |
| Lovász | Lovász | `Lov{\'a}sz` | Lovasz |
| Gödel, Möbius, Hölder | as written | `G{\"o}del` etc. | — |

### 4.6 Quotation marks, apostrophes

Curly quotes “ ” and ’ in prose (ST-T09, ST-T10, ST-T25). Straight quotes only in code, JSON and HTML attributes. A quotation from a source is short, attributed and in quotation marks; a paraphrase is not.

### 4.7 Glyph coverage: what was found

- The six PDFs (`papers/suite/E142-P1…P5.pdf`, `white-paper/ERDOS_142_ATLAS.pdf`) embed every font they use (5 to 10 fonts each); no private-use code point and no replacement character appears in their extracted text. The 11 occurrences of □ in P1 are end-of-proof marks (context checked), not missing glyphs. The suite PDFs are typeset by XeTeX (`xdvipdfmx`) with TeX Gyre Pagella, TeX Gyre Pagella Math, AMS symbols (MSAM10) and DejaVu Sans Mono. The white-paper PDF is **not** LaTeX: its producer is Skia/PDF (a browser print of the HTML edition) and its fonts are Segoe UI, Georgia, Consolas, Cambria Math and Times New Roman, which exist on Windows only, so its look changes on any other machine (finding F12).
- The source Markdown of the ten headline documents contains 113 distinct non-ASCII characters. The characters outside the Latin, Greek, punctuation, arrow, mathematical-operator, super/subscript-digit and letterlike blocks are: ▶ (U+25B6, 12 uses, diagrams), ⟨ ⟩ (U+27E8, U+27E9, 3 each), ᶜ (U+1D9C, 1), 𝔽 (U+1D53D, 26, in the dossier report), ₖ (U+2096, 8), and the box-drawing ─ (U+2500, 48). None is shown to fail; none is shown to render either, because the TeX engine was not run (§1.2). They are listed so that the build owner can test them.
- The white-paper PDF contains 135 raw carets, 245 raw `x_{…}`/`x_y` subscript patterns and 1 dollar sign in its extracted text: its formulas are printed as source text (finding F12). P1’s PDF contains 0 carets.
- `papers/suite/E142-P4-Atlas.md` carries raw MathML (`<math display="inline" …>`) in 6 lines (finding F13).
- ~192 no-break spaces indent the table of contents in P3 (finding F14).

## 5. English

### 5.1 Register

A mathematical paper in plain, precise English.

- One claim per sentence; define a term before using it; no rhetorical questions outside a list of open problems.
- Present tense for mathematics (“$r_3(N)\le\dots$ holds for $N\ge16$”), past tense for what was done on a date (“computed on 2026-11-30”). Every statement about the state of knowledge carries “as of DATE”.
- “We” means the authors of this repository’s text. A result of someone else is attributed by name and source. No “it is well known” and no “folklore” without a citation, or the word “unverified”.
- Quantifiers are explicit: “for all $N\ge16$”, “for every $D\le51$”. “All”, “every” and “exact” always have a domain.
- No promotional adjectives, no intensifiers (§5.3), no humour, no second person, no exclamation marks. A figure or table caption names its source file and the number of independent implementations.
- Numbers appear once, from the generator; prose does not retype counts that a register already holds.
- Avoid the passive where the agent matters: write “Lean accepted the statement” not “the statement was verified”.

### 5.2 The claim-status vocabulary and its crosswalk

Six words say what has been established. They are the only status words allowed in prose and in captions. A seventh, “derived here”, covers the argument that this repository wrote but nobody has reviewed. Each word is followed by the agent when the agent is not obvious.

| prose status | what it asserts, exactly | P1 tag | register label (`AGENTS.md`) | must name | never say instead |
|---|---|---|---|---|---|
| **proved** (peer-reviewed) | a theorem in a refereed journal or a standard text, cited and not re-derived here | R | `reported`; add `verified` when a seat checked the citation against the primary source | the reference | “verified”, “confirmed”, “established” alone |
| **preprint** (unrefereed) | stated in an arXiv, Zenodo or similar document that has not been refereed; the argument has not been checked here | R | `reported`, and `paper-only` if nobody here checked the argument | the identifier and version (e.g. arXiv:2603.27045v3) | “theorem”, “proof”, “proved”, “published” |
| **kernel-checked** | a Lean 4 file whose statement the kernel accepted, with the standard axioms only | K | `proof-checked` | toolchain, Mathlib revision, file, theorem name, `#print axioms` | “Lean-checked” (ambiguous between kernel and tactic output), “formally verified” (reserved below) |
| **certificate-checked** | an exact certificate (rational dual, periodic witness, potential, DRAT/LRAT proof) accepted by independent programs in exact arithmetic | C | `computer-assisted` | the number of independent programs and the commands | “certified” alone, “verified”, “machine-checked” |
| **computed** | a computation without a certificate: one implementation, or floating point | C with “single implementation”, or N | `unverified` (and `derived` if a derivation is attached) | the program and the input | “verified”, “proved” |
| **conjectured** | open | X | `conjecture`, `speculation` | who conjectured it, if known | “expected” without a source |
| derived here | a paper argument in this repository, unreviewed | P | `derived` | the section | “proved” unless a Lean file backs it |

Rules that follow:

1. **“Verified” never stands alone.** Write “verified by X” (rule ST-L09). In a register cell the label `verified` is allowed and means “checked against its primary source” (P2 §1.2); in prose that sense is spelled “checked against the source”.
2. **“Formally verified” is reserved** for a tool that has its own formal proof of correctness, such as the SAT-proof checker `cake_lpr`.
3. **“Certified”** is used only for K and C (P2 already says this); never for a decimal or a table.
4. **“Theorem” and “proof”** are for arguments in the paper or kernel-checked statements (`docs/NOTATION.md` §5). A preprint states a *claim* or a *bound*, and is cited as “Raghavan (preprint)”.
5. **A finite computation is not an asymptotic** (`docs/NOTATION.md` §3): the sentence gives its range.
6. **Nothing here solves #142.** No sentence may say that anything solves, resolves, proves or settles it (ST-L07); statements about refuted myths are exempt by quotation.

### 5.3 Words and forms to avoid

| avoid (quoted) | because | write |
|---|---|---|
| `breakthrough`, `groundbreaking`, `revolutionary`, `game-changing`, `world-class`, `bleeding-edge`, `SOTA` (ST-L06a) | a rank claim, not a fact | the checkable fact, with its date |
| `cutting-edge`, `state of the art`, `unprecedented`, `spectacular`, `stunning`, `remarkable` (ST-L06b) | same | the same |
| `novel`, `first`, `record`, `new` (ST-L08) | `docs/NOVELTY_GATE.md` requires a prior-art search | “new as far as we can tell (search log: …)” or “priority unverified” |
| `solves`, `resolves`, `settles`, “progress on #142” (ST-L07) | the problem is open | what was proved, about which object |
| `verified` alone (ST-L09) | does not say by what | §5.2 |
| `proven` as a verb | participle misuse | “proved” |
| `obviously`, `clearly`, `of course`, `basically`, `essentially`, `simply`, `very`, `really`, `in order to` (ST-L10) | padding | delete |
| `folklore`, `well known`, `standard` | needs a source | a citation |
| “the true value”, “the exact density” for a finite computation | overclaims the regime | “exact for $D\le51$” |
| `allowable differences` (ST-L12) | ambiguous direction | “constrained differences” |
| `deficit`, `gap` as a name for $G_k$ | collides with register classes | “defect” |
| `Opus dossier` (ST-L13) | the dossier is multi-AI | “Erdős #142 Research Dossier” |
| `nonconstant`, `non-trivial` (ST-L01) | one spelling | “nontrivial” |

### 5.4 Sentence templates

- Literature: “Raghavan (arXiv:2603.27045v3, unrefereed, as of 2026-11-30) proves $r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$ for an absolute constant $c>0$ (Theorem 1.4 as printed).”
- Own computation: “$\beta_3(D)=3/13$ for $39\le D\le51$ (certificate-checked by two independent programs; `lab/astra_prefix_crosscheck/cutoff39.md`). This concerns the bounded-difference density, not $r_3(N)$.”
- Lean: “The statement `GrokStmt.thm5_3` is kernel-checked (Lean 4.35.0, Mathlib `0df444a`; axioms: `propext`, `Classical.choice`, `Quot.sound`).”
- Open: “Whether $\theta_3$ exists is open; the known window is $1/6\le\underline\theta_3\le\overline\theta_3\le1/2$.”
- Correction: keep the old text visible, add “Corrects: ID” in a new row (`docs/NOTATION.md` §3).

### 5.5 Terms of art defined in one place

Where each term of art is defined, and where it is not: *site*, *occupied site*, *cutoff*, *plateau*, *saturation number*, *exponent window* and *D-flow* appear in the notation tables; *N-flow* and *$k$-flow* are defined only in `ATLAS.md` §2.2 and the white paper; *defect exponent* and the four targets are defined only in `ATLAS.md` §1; *ladder* and *Roth escape* are used in file names and findings but defined nowhere in the symbol table. `papers/suite/common/notation.md` (the single source of P1 and P3) should receive these rows (finding F30).

## 6. Audit of the current texts

### 6.1 Method

- **Snapshot.** `git archive c2aa10b` of `README.md`, `ATLAS.md`, `FRONTIER.md`, `ERDOS_142.md`, `CLAIMS.md`, `MEGA_REPORT.md`, `FORMALIZATION.md`, `HYPOTHESES.md`, `MYTHS.md`, `docs/NOTATION.md`, `docs/glossary.md`, `papers/suite/`, `white-paper/` and `reports/`, unpacked into a scratch folder; the working tree was not touched and no state-changing git command was run.
- **Engine.** `reconciled/tools/style_lint.py` with the rules of `reconciled/STYLE_lint_spec.md` (59 rules; 122 self-tests, 0 failures). Each document is split into prose, math, code and url before any prose rule runs.
- **Documents.** Sixteen: the ten headline documents (`README.md`, the white paper, P1–P5, the frontier addendum, `ATLAS.md`, the dossier report) and six others (`CLAIMS.md`, `MEGA_REPORT.md`, `FORMALIZATION.md`, `FRONTIER.md`, `ERDOS_142.md`, `docs/NOTATION.md`). Profiles: `CLAIMS.md` under *register*, `docs/NOTATION.md` under *glyph-guide*.
- **Reading.** About 40 passages were read in full context before they were quoted, and every “before” text in §6.5 was checked mechanically as a verbatim fragment of its file and line.
- **PDF checks.** `pdftotext` and `pypdf` over the six PDFs (§4.7).

### 6.2 Counts per document

“Per 1,000 lines” counts error and warning hits only. The white paper’s line count is that of its Markdown source.

| document | lines | error | warning | info | per 1,000 lines (error+warning) | most frequent rules (id: count) |
|---|---:|---:|---:|---:|---:|---|
| `README.md` | 203 | 3 | 27 | 9 | 147.8 | T29: 20, T09: 6, T03: 3, T10: 3 |
| `white-paper/ERDOS_142_ATLAS.md` | 2695 | 0 | 710 | 390 | 263.5 | T29: 516, T09: 170, T10: 139, T11: 108 |
| `papers/suite/E142-P1-Main-White-Paper.md` | 1817 | 0 | 10 | 81 | 5.5 | T19: 44, N01: 15, N10: 9, L09: 8 |
| `papers/suite/E142-P2-Methods-Verification-Audit.md` | 727 | 0 | 10 | 8 | 13.8 | L09: 9, T09: 2, T14: 2, N01: 2 |
| `papers/suite/E142-P3-Navigator.md` | 463 | 0 | 3 | 202 | 6.5 | T28: 192, N10: 5, T19: 4, N02: 1 |
| `papers/suite/E142-P4-Atlas.md` | 594 | 0 | 5 | 25 | 8.4 | T09: 24, L09: 3, T06: 2, P01: 1 |
| `papers/suite/E142-P5-Open-Problems-Risk-Register.md` | 414 | 0 | 24 | 16 | 58.0 | T21: 9, T02: 5, T12: 5, T01: 3 |
| `papers/suite/FRONTIER-ADDENDUM.md` | 179 | 0 | 9 | 27 | 50.3 | T10: 19, L09: 8, T19: 5, N01: 2 |
| `ATLAS.md` | 580 | 0 | 367 | 108 | 632.8 | T29: 283, T11: 66, T09: 48, T10: 37 |
| `reports/Erdős 142 Opus research dossier.md` | 1351 | 6 | 589 | 1095 | 440.4 | T09: 563, T10: 489, T02: 261, T01: 239 |
| `CLAIMS.md` | 725 | 0 | 122 | 2 | 168.3 | T21: 77, L05: 23, L09: 16, L13: 4 |
| `MEGA_REPORT.md` | 230 | 0 | 141 | 73 | 613.0 | T29: 115, T09: 28, T10: 24, T12: 21 |
| `FORMALIZATION.md` | 186 | 0 | 29 | 9 | 155.9 | T29: 24, T10: 5, T11: 5, T09: 2 |
| `FRONTIER.md` | 46 | 0 | 1 | 19 | 21.7 | T10: 16, T19: 2, N01: 1, L09: 1 |
| `ERDOS_142.md` | 78 | 0 | 0 | 17 | 0.0 | T10: 9, T09: 6, T14: 1, N01: 1 |
| `docs/NOTATION.md` | 57 | 0 | 0 | 0 | 0.0 |  |

Reading the table: `E142-P1` is the model (5.5 per 1,000 lines) because it was generated from math-aware Markdown. `ATLAS.md`, `MEGA_REPORT.md` and the white paper are high because their formulas are typed in code spans (rule ST-T29). The dossier report is high because it was written with ASCII subscripts and carets, straight quotes and British spelling. `CLAIMS.md` is low only because its profile disables the ASCII-storage rules; its raw count is 1,618 (398 ASCII relations, 470 raw subscripts, 233 raw carets).

Selected rules by document:

| document | T01 | T02 | T03 | T29 | T06 | T21 | L05 | L09 | L13 | N10 | T19 | T16b |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `README.md` | 0 | 0 | 3 | 20 | 0 | 0 | 1 | 2 | 0 | 0 | 0 | 0 |
| `ERDOS_142_ATLAS.md` | 31 | 11 | 0 | 516 | 3 | 0 | 0 | 31 | 2 | 3 | 5 | 5 |
| `E142-P1-Main-White-Paper.md` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 | 0 | 9 | 44 | 0 |
| `E142-P2-Methods-Verification-Audit.md` | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 0 |
| `E142-P3-Navigator.md` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 5 | 4 | 0 |
| `E142-P4-Atlas.md` | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 3 | 0 | 0 | 0 | 0 |
| `E142-P5-Open-Problems-Risk-Register.md` | 3 | 5 | 0 | 0 | 1 | 9 | 2 | 2 | 1 | 1 | 2 | 0 |
| `FRONTIER-ADDENDUM.md` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 | 1 | 0 | 5 | 0 |
| `ATLAS.md` | 8 | 1 | 0 | 283 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 1 |
| `Erdős 142 Opus research dossier.md` | 239 | 261 | 6 | 4 | 3 | 7 | 8 | 17 | 0 | 0 | 0 | 44 |
| `CLAIMS.md` | 0 | 0 | 0 | 0 | 0 | 77 | 23 | 16 | 4 | 0 | 0 | 0 |
| `MEGA_REPORT.md` | 2 | 1 | 0 | 115 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 2 |
| `FORMALIZATION.md` | 0 | 0 | 0 | 24 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `FRONTIER.md` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 2 | 0 |
| `ERDOS_142.md` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `NOTATION.md` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Mixed conventions inside one document (a document is flagged when two or more variants of one concept occur and at least one is not canonical):

| document | T17 | T22 | T23 | T24 | T25 | L01 | L02 | L03 | L04 | L15 | L19 | C01 | flagged |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---:|
| `README.md` |  |  | yes |  | yes |  |  |  |  |  | yes | yes | 4 |
| `ERDOS_142_ATLAS.md` | yes | yes | yes | yes | yes | yes |  | yes |  | yes | yes | yes | 10 |
| `E142-P1-Main-White-Paper.md` |  | yes |  | yes | yes |  |  |  |  |  | yes | yes | 5 |
| `E142-P2-Methods-Verification-Audit.md` |  |  | yes |  | yes |  |  |  |  |  | yes | yes | 4 |
| `E142-P3-Navigator.md` |  |  |  |  |  |  |  |  |  |  | yes | yes | 2 |
| `E142-P4-Atlas.md` |  |  |  |  | yes |  |  |  |  |  | yes | yes | 3 |
| `E142-P5-Open-Problems-Risk-Register.md` |  |  |  | yes | yes |  |  | yes |  |  | yes | yes | 5 |
| `FRONTIER-ADDENDUM.md` |  |  |  |  | yes |  |  |  |  |  |  | yes | 2 |
| `ATLAS.md` |  |  | yes | yes | yes |  |  |  |  |  | yes | yes | 5 |
| `Erdős 142 Opus research dossier.md` |  |  | yes | yes | yes |  | yes | yes |  | yes | yes | yes | 8 |
| `CLAIMS.md` |  |  |  | yes |  | yes | yes | yes |  | yes | yes | yes | 7 |

Columns: T17 `\le`/`\leq`; T22 `\dots`/`\ldots`; T23 dash styles; T24 date formats; T25 quote styles; L01 nontrivial; L02 $k$-AP phrases; L03 free-set names; L04 problem name; L15 proved/proven; L19 US/British spelling; C01 status words.

### 6.3 PDF checks

| PDF | pages | fonts (all embedded) | producer | raw carets | raw `$` | missing-glyph evidence |
|---|---:|---:|---|---:|---:|---|
| `papers/suite/E142-P1-Main-White-Paper.pdf` | 29 | 6 | XeTeX (`xdvipdfmx`) | 0 | 3 | none; 11 × □ are end-of-proof marks |
| `papers/suite/E142-P2-Methods-Verification-Audit.pdf` | 14 | 5 | XeTeX | 0 | 0 | none |
| `papers/suite/E142-P3-Navigator.pdf` | 8 | 5 | XeTeX | 0 | 0 | none |
| `papers/suite/E142-P4-Atlas.pdf` | 16 | 5 | XeTeX | 0 | 0 | none; “What is the whole landscape?” repeats 4 times in the PDF and 4 times in the Markdown (not a build duplication) |
| `papers/suite/E142-P5-Open-Problems-Risk-Register.pdf` | 12 | 5 | XeTeX | 5 | 0 | none |
| `white-paper/ERDOS_142_ATLAS.pdf` | 98 | 10 | Skia/PDF (browser print of the HTML edition) | 135 | 1 | none; formulas printed as source text |

### 6.4 Findings

Each finding has exactly one class from the ten of `AGENTS.md`. Labels use the nine of `AGENTS.md`. “Fix” is the action for an improvement wave; nothing was changed.

| id | class | where | finding | evidence | fix | label |
|---|---|---|---|---|---|---|
| F01 | conflict | `ATLAS.md` §1 table; white paper lines 102, 649–651, 760 | $\theta_k$ is the defect exponent in one place and the log-power exponent of hypothesis T2 in another | the two definitions are incompatible: T2 implies $G_k=(\theta_k+o(1))\log\log N$, i.e. defect exponent 0 | $\kappa_k$ for T2 (§3.2 row 1) | verified (read) |
| F02 | conflict | `ATLAS.md` lines 102, 251; P1 §5 | $\alpha$ names the density, the bounded-difference density, the staircase exponent and a fit exponent | 15 uses of $\alpha_{k,D}$ in the audited texts | §3.2 row 2 | verified (read) |
| F03 | conflict | P1 symbol table, claim 17; P3; P5 | $H_3(N)$ is a hypergraph and $H_m$, $H_4$ the Heisenberg groups | same symbol in one table | $\mathcal H_3(N)$ | verified (read) |
| F04 | conflict | `CLAIMS.md`, `BOUND_ZOO.csv`, `AUDIT_DOC_MAP.md` | $\beta_k([D])$ uses brackets for a set of steps while $[N]$ is the ground set; the same objects appear as $\beta_k(D)$ elsewhere | 16 hits in `CLAIMS.md` | $\beta_k(D)$, $\beta_k(S)$ | verified (read) |
| F05 | error | `README.md` lines 11, 15, 97 | an unrefereed preprint is labelled “proof (literature)” and “theorem”, while line 11 defines a proof as “published or Lean-checked” | P1 line 18 calls the same result an unrefereed preprint | “preprint (unrefereed)”, §5.2 | verified (read) |
| F06 | conflict | P1 line 18 | “the best published bounds” includes an unrefereed preprint in the same sentence | same sentence | “the best bounds known to us” | verified (read) |
| F07 | concern | Raghavan 2026; `README.md` line 15, `ATLAS.md` line 17, P1 line 18, P5 | the arXiv abstract and Theorem 1.4 print different exponents ($(\log N)^{1/6}/\log\log N$ versus $(\log N/\log\log N)^{1/6}$); the repository uses the stronger | abstract page read; Theorem 1.4 by query tool; P5 already notes the difference | a human reads Theorem 1.4 in the PDF; until then write the form with “as printed” | unverified |
| F08 | problem | `README.md` line 7 | “the allowable differences are restricted” can be read as the opposite of the model | the model forbids progressions with $d\le D$ | §5.3 | verified (read) |
| F09 | issue | `ATLAS.md` (8 uses), white paper (12 uses) | “deficit” and “defect” name the same object | counts by `grep` | “defect” | verified (computed) |
| F10 | issue | `README.md`, `ATLAS.md`, white paper | “nonconstant”, “non-trivial” and “nontrivial” are mixed; the white paper uses all three (and “nondegenerate”) | rule ST-L01 | “nontrivial” with the distinct-terms definition | verified (computed) |
| F11 | problem | `ATLAS.md` (283), white paper (516), `MEGA_REPORT.md` (115), `FORMALIZATION.md` (24), `README.md` (20) | mathematics typed in code spans: not typeset, cannot wrap, Unicode glyphs fall back to another font | rule ST-T29, 963 hits in 7 documents | `$…$` | verified (computed) |
| F12 | bug | `white-paper/ERDOS_142_ATLAS.pdf` | the PDF is a browser print: formulas appear as source text (135 raw carets, 245 raw subscript patterns); fonts (Segoe UI, Georgia, Consolas, Cambria Math) exist only on Windows | text extraction and font listing of the PDF | typeset the math in the HTML (MathJax or KaTeX) before printing, or build the PDF from the LaTeX path used by the suite; embed free fonts | verified (computed) |
| F13 | bug | `papers/suite/E142-P4-Atlas.md` | raw MathML in 6 lines of a Markdown file | line 464 and five more | `$…$` | verified (computed) |
| F14 | issue | `papers/suite/E142-P3-Navigator.md` | 192 no-break spaces used as indentation in the contents table | rule ST-T28 | a depth column or a nested list | verified (computed) |
| F15 | issue | the dossier report (65 British words against 17 American), P1 (“licence”), white paper, P3, P5 | US and British spelling are mixed | rule ST-L19 flags 10 of 11 documents | US spelling | verified (computed) |
| F16 | issue | all 11 documents of the mix table | eight words for four guarantees: “Lean-checked”, “Lean kernel”, “kernel-checked”, “machine-checked”, “formally verified”, “certified”, “certificate-checked”, “computer-assisted” | rule ST-C01 | §5.2 | verified (computed) |
| F17 | issue | `README.md` lines 88–89; dossier report (6) | ASCII `->` and `<=` in prose | rule ST-T03: 9 error hits in total | `→`, `≤` | verified (computed) |
| F18 | issue | white paper (5), dossier report (44), `CLAIMS.md` (41 without the register profile) | `ln` for the natural logarithm while the repository defines `log` as natural | rule ST-T16b | `log` | verified (computed) |
| F19 | problem | the dossier report (this lane) | fails its own standard: 239 raw subscripts, 261 raw carets, 1,052 straight quotes, British spelling, 8 un-accented names, 6 ASCII relations | rules ST-T01, T02, T09, T10, L19, L05, T03 | one rewrite pass by this lane, mechanical | verified (computed) |
| F20 | issue | white paper, `FRONTIER-ADDENDUM.md`, P5, `CLAIMS.md` (8 hits) | “the Opus dossier” brands the dossier against the owner’s instruction | rule ST-L13 | §3.1 row 30 | verified (computed) |
| F21 | gap | `README.md` (9 uses), white paper (140 uses) | “site” is used for an integer of an interval without a definition in the README or the glossary | counts by `grep` | define at first use (§3.1 row 2) | verified (computed) |
| F22 | error | dossier report line 8; P1 line 18; white paper | a decimal printed without “≈” and rounded the wrong way: 2.220039 for $2\sqrt{\log(24/7)}=2.2200393521\ldots$ in a “$+o(1)$” lower bound; “2.219010” as a threshold | computed with 30-digit arithmetic for this note | round in the weakening direction (§4.4) | verified (computed) |
| F23 | conflict | P1 §5 ($r_3(n)$, $L_2(n)$), `f_{k,D}(n)`, the report (O’Bryant’s $n$) | $n$ is a word length, a generic interval length and an integer $\lceil\log_2k\rceil$ | 24 hits of rule ST-N01 | §3.2 row 6 | verified (computed) |
| F24 | conflict | `README.md` T1 row; `ATLAS.md` $k$-flow | $p_k$ for the staircase exponent while $p$ is a prime and $p/q$ a certificate density | `README.md` line 154 | $\xi_k$ | verified (read) |
| F25 | conflict | OEIS alias `cap_3(Z_n)` in P1 and the symbol table | “cap” for a cyclic group collides with cap sets in $\mathbb{F}_3^n$ | A304884 | $r_3(\mathbb{Z}/n\mathbb{Z})$ | verified (read) |
| F26 | blindspot | the problem statement, formal-conjectures, the dossier report line 590 | for $k\le2$ the value depends on a convention: formal-conjectures gives $r_0=r_1=N$, $r_2=1$; “no $k$-term progression” read literally gives $r_1=0$; a quotation in the report says $r_1=0$ | `maxCard_zero`, `maxCard_one` read | restrict to $k\ge3$ and say so | verified (read) |
| F27 | issue | any text citing “Erdős’s $r_k(n)$” | Er80’s $r_k(n)$ is the maximum size plus one | note 01 (read from the scan) | state the shift when citing | reported |
| F28 | gap | upstream: Mathlib docstring of `rothNumberNat`; formal-conjectures `erdos_142.variants.lower` | the docstring omits Kelley–Meka; a variant named “lower” states an upper bound | files read | report upstream (owner action; not done) | verified (read) |
| F29 | issue | `ATLAS.md` §2, white paper | “flow” is a metaphor for three sequences and is defined only there; “the three flows commute” is true only at fixed $k$ | `ATLAS.md` line 122 | §3.1 row 24 | verified (read) |
| F30 | hole | `papers/suite/common/notation.md` (the single symbol table of P1 and P3) | missing: $\theta_k$, $e_k(N)$, the targets, $\kappa_k$, $\xi_k$, $\beta_k(S)$, cutoff, plateau, $L_D$, $N$-flow, $k$-flow, site, the ground-set convention | the table read in full | add the rows of §3.1 | verified (read) |
| F31 | issue | white paper line 1984; 8 uses of ₖ | multi-digit and letter Unicode subscripts (`r₆₅`, `ₖ`) | rule check by character inventory | math | verified (computed) |
| F32 | concern | ▶ ⟨ ⟩ ᶜ 𝔽 ─ in sources | glyphs outside the covered blocks; no test that the PDF fonts have them | character inventory; TeX engine not run | test with the suite build; replace if missing | unverified |
| F33 | issue | 9 of 11 documents | straight and curly quotes mixed in the same file | rule ST-T25 flags 9 of 11 | curly | verified (computed) |
| F34 | issue | 5 of 11 documents | dash styles mixed; the white paper has 187 spaced em dashes | rule ST-T23 | unspaced em dash, sparingly | verified (computed) |
| F35 | concern | `docs/NOTATION.md` §1 and `papers/suite/common/notation.md` | the first allows `r_3` in backticks and `r₃` “but do not mix” while the audited texts use five forms ($r_3$, `r_3`, r₃, r_3, $`r_3`$) | rule ST-T18 and counts | adopt §4.1 | verified (read) |
| F36 | conflict | `README.md` line 22; `papers/suite/tools/lint_text.py`; `AGENTS.md` rule 5 | the README says the checks are what “the required Grok workflows run”; `lint_text.py` exits 1 on any finding; AGENTS.md rule 5 says there are no required checks and CI never gates | the three texts read | decide which statement governs; give `lint_text.py` a report-only mode or move it to the spec’s rule ids | verified (read) |
| F37 | gap | `scripts/lint_math_prose.py`, `papers/suite/tools/lint_text.py` | the existing linters do not scan `README.md`, `CLAIMS.md`, `FRONTIER*.md`, `reports/` or `research_notes/`; neither has a rule for formulas typed in code spans (963 found) | their target lists read | add those paths (spec §1.1) | verified (read) |

### 6.5 The 50 worst passages and their corrections

The selection takes the lines with the most and the most serious violations in the headline documents (two to four per rule family so that every family is represented), then adds hand-picked passages whose defect the lint cannot see (status wording, collisions, rounding). Every “before” fragment was checked verbatim against the snapshot. Quotation, spelling and spacing follow the standard in the “after” text; the “after” texts for results (a status, a rounding) are proposals for the file’s owner, not edits.

**01** · problem · ST-L12 · `README.md:7`
- Before: `This atlas studies what happens when the allowable differences are restricted, computes finite extrema, and records which arguments extend to every interval length.`
- After: `This atlas studies the bounded-difference version, in which only progressions with common difference at most $D$ are forbidden. It computes finite extrema and records which arguments extend to every interval length.`

**02** · error · status wording · `README.md:15`
- Before: `proof (literature); window $[1/6,1/2]$, open`
- After: `upper bound: unrefereed preprint (arXiv:2603.27045v3); lower bound: proved (Behrend 1946); window $[1/6,1/2]$, open`

**03** · issue · ST-T29, ST-T16b · `README.md:53`
- Before: `` confirms 555tery’s lower-bound coefficient `2√ln(250/73)` while the exponent window remains `[1/6,1/2]`. ``
- After: `confirms 555tery’s lower-bound coefficient $2\sqrt{\log(250/73)}\approx2.219010$ while the exponent window remains $[1/6,\,1/2]$.`

**04** · issue · ST-T29 · `README.md:53`
- Before: `` dilates of `{1,3}`, with exact density `4/7` ``
- After: `dilates of $\{1,3\}$, with exact density $4/7$`

**05** · issue · ST-T03 · `README.md:88`
- Before: `` **Reading order:** `AGENTS.md` (canonical agent entry point) -> `ATLAS.md` (the long ``
- After: `` **Reading order:** `AGENTS.md` (canonical agent entry point) → `ATLAS.md` (the long ``

**06** · issue · ST-L01 · `README.md:5`
- Before: `containing no nonconstant $k$-term arithmetic progression`
- After: `containing no nontrivial $k$-term arithmetic progression (one whose $k$ terms are distinct)`

**07** · gap · lexicon (site) · `README.md:44`
- Before: `in an $N$-site interval satisfies $N\le s(s-1)+1$`
- After: `in the interval $[N]$ satisfies $N\le s(s-1)+1$ (the integers of $[N]$ are its “sites”, defined at first use)`

**08** · problem · ST-L05 · `README.md:3`
- Before: `[![Erdos #142](`
- After: `[![Erdős #142](`

**09** · issue · ST-L09 · `README.md:144`
- Before: `Verified finite-range certificates and the 54/202 lattice.`
- After: `Certificate-checked finite-range computations and the 54/202 lattice.`

**10** · error · status wording · `README.md:97`
- Before: `` Raghavan's May 2026 theorem gives `r_3(N) ≤ N exp(−c (log N / log log N)^{1/6})` ``
- After: `Raghavan’s preprint (arXiv:2603.27045v3, May 2026, unrefereed) gives $r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$`

**11** · conflict · status wording · `papers/suite/E142-P1-Main-White-Paper.md:18`
- Before: `For $k=3$ the best published bounds are … and the upper bound from Raghavan's unrefereed 2026 preprint.`
- After: `For $k=3$ the best bounds known to us are … and the upper bound from Raghavan’s unrefereed 2026 preprint.`

**12** · issue · ST-T14 · `papers/suite/E142-P1-Main-White-Paper.md:69`
- Before: `prize \$10000`
- After: `prize \$10,000`

**13** · conflict · ST-N10 · `papers/suite/E142-P1-Main-White-Paper.md:191`
- Before: `` $`H_3(N)`$ … 3-uniform hypergraph on $`[N]`$ whose edges are the 3-APs ``
- After: `` $`\mathcal H_3(N)`$ … 3-uniform hypergraph on $`[N]`$ whose edges are the 3-APs (the Heisenberg group keeps $`H_m`$) ``

**14** · issue · ST-T19 · `papers/suite/E142-P1-Main-White-Paper.md:58`
- Before: `` $`(\mathbb Z/4)^3`$ … $`\mathbb Z_2^2\times\mathbb Z_{16}`$ ``
- After: `` $`(\mathbb{Z}/4)^3`$ … $`\mathbb{Z}_2^2\times\mathbb{Z}_{16}`$ ``

**15** · issue · ST-T05 · `papers/suite/E142-P1-Main-White-Paper.md:1787`
- Before: `**Tables 1-2 (beta ladders).**`
- After: `**Tables 1–2 (β ladders).**`

**16** · bug · ST-T02, ST-T15, ST-T21 · `papers/suite/E142-P5-Open-Problems-Risk-Register.md:191`
- Before: `Salem-Spencer limit-point set \[1, 2^(log_3 2)\] stated`
- After: `Salem–Spencer limit-point set $[1,\,2^{\log_3 2}]$ stated`

**17** · issue · ST-T21 · `papers/suite/E142-P5-Open-Problems-Risk-Register.md:134`
- Before: `treat Bloom-Sisask 1/9 (arXiv 2309.02353) as refereed`
- After: `treat Bloom–Sisask 1/9 (arXiv:2309.02353) as refereed`

**18** · issue · ST-L05, ST-T21, ST-L19 · `papers/suite/E142-P5-Open-Problems-Risk-Register.md:181`
- Before: `Csajbok-Nagy theorem no longer labelled a new resolution`
- After: `Csajbók–Nagy theorem no longer labeled a new resolution`

**19** · issue · ST-L13 · `papers/suite/E142-P5-Open-Problems-Risk-Register.md:137`
- Before: `(including Opus dossier edits)`
- After: `(including edits to the Erdős #142 Research Dossier)`

**20** · issue · ST-L13 · `papers/suite/FRONTIER-ADDENDUM.md:170`
- Before: `The Opus dossier develops the AP predicate audit`
- After: `` The Claude-lane dossier (`opus-dossier/`) develops the AP predicate audit ``

**21** · issue · raw ASCII math, sqrt · `papers/suite/E142-P5-Open-Problems-Risk-Register.md:132`
- Before: `Neon C18 states s₃(N) ≤ 4 sqrt(N); the Lean theorem it cites proves \|A\|^2 ≤ 4N, that is s₃(N) ≤ 2 sqrt(N).`
- After: `Neon C18 states $s_3(N)\le4\sqrt N$; the Lean theorem it cites proves $\lvert A\rvert^2\le4N$, that is $s_3(N)\le2\sqrt N$.`

**22** · issue · ST-T29 · `ATLAS.md:17`
- Before: `` `r_3(N) ≤ N exp(−c (log N/log log N)^{1/6})`. The 1/9 of Bloom–Sisask 2023 is superseded. ``
- After: `$r_3(N)\le N\exp\!\bigl(-c(\log N/\log\log N)^{1/6}\bigr)$ (Theorem 1.4 as printed; the arXiv abstract prints the weaker $(\log N)^{1/6}/\log\log N$). The $1/9$ of Bloom–Sisask 2023 is superseded for $k=3$ by that preprint.`

**23** · conflict · α collision, ST-T07 · `ATLAS.md:251`
- Before: `` `alpha_{3,14..16} = 6/19` agrees with B043 … has 8 ones - an independent agreement ``
- After: `$\beta_3(D)=6/19$ for $14\le D\le16$ agrees with B043 … has 8 ones—an independent agreement`

**24** · issue · ST-L01, ST-T29 · `ATLAS.md:156`
- Before: `` Let `f_{k,D}(n)` be the largest size of `A⊆[n]` with no nonconstant `k`-AP of common difference `≤D`. ``
- After: `Let $f_{k,D}(n)$ be the largest size of $A\subseteq[n]$ with no nontrivial $k$-AP of common difference at most $D$.`

**25** · issue · defect/deficit, ST-T29 · `ATLAS.md:62`
- Before: `` **Lower bound on the deficit (upper bound on r):** Raghavan, Theorem 1.4: `G_3(N) ≥ c (log N/log log N)^{1/6}`. ``
- After: `**Lower bound on the defect (upper bound on $r_3$):** Raghavan, Theorem 1.4: $G_3(N)\ge c\,(\log N/\log\log N)^{1/6}$.`

**26** · issue · ST-T02 · `ATLAS.md:499`
- Before: `fit log(1/β) vs (log D)^{1/2}`
- After: `fit $\log(1/\beta)$ against $(\log D)^{1/2}$`

**27** · issue · ST-T12 · `ATLAS.md:67`
- Before: `### 1.3 The k≥4 window`
- After: `### 1.3 The $k\ge4$ window`

**28** · issue · ST-T29 · `ATLAS.md:187`
- Before: `` For every fixed k≥3, `log(1/β_k(D)) = (c_k+o(1))(log D)^{1/⌈log₂ k⌉}`. ``
- After: `For every fixed $k\ge3$, $\log(1/\beta_k(D))=(c_k+o(1))(\log D)^{1/\lceil\log_2k\rceil}$.`

**29** · gap · ST-L09 · `ATLAS.md:196`
- Before: `(codex certificates, verified 24/24)`
- After: `(codex certificates; name the checker that accepted all 24)`

**30** · conflict · θ_k collision · `white-paper/ERDOS_142_ATLAS.md:649`
- Before: `` **Statement.** `r_k(N) = N/(log N)^{θ_k+o(1)}` with `θ_k>0`; for k=3, θ≈1. ``
- After: `**Statement.** $r_k(N)=N/(\log N)^{\kappa_k+o(1)}$ with $\kappa_k>0$; for $k=3$, $\kappa_3\approx1$.`

**31** · conflict · θ_k collision · `white-paper/ERDOS_142_ATLAS.md:651`
- Before: `` T2 requires `G_3(N)=(θ_3+o(1))log log N`, contradicting Theorem 1.4. ``
- After: `T2 requires $G_3(N)=(\kappa_3+o(1))\log\log N$, contradicting Theorem 1.4.`

**32** · issue · defect/deficit · `white-paper/ERDOS_142_ATLAS.md:102`
- Before: `the power of log N in the deficit`
- After: `the power of $\log N$ in the defect`

**33** · issue · ST-T29, ST-T11 · `white-paper/ERDOS_142_ATLAS.md:1984`
- Before: `` At `m=65`, `⌈log₂ 65⌉ = 7`, so `r₆₅(N) ≥ N exp(−C (log N)^{1/7})`. ``
- After: `At $m=65$, $\lceil\log_2 65\rceil=7$, so $r_{65}(N)\ge N\exp(-C(\log N)^{1/7})$.`

**34** · issue · ST-L09 · `white-paper/ERDOS_142_ATLAS.md:2289`
- Before: `The atlas verified the external theorem with its quantifiers.`
- After: `` The atlas replayed the external theorem, with its quantifiers, in Lean (status and axioms: `seats/astra-constant-replay.md`). ``

**35** · issue · ST-T16b · `white-paper/ERDOS_142_ATLAS.md:2295`
- Before: `Writing G(N)=ln(N/r₃(N)) shows the required accuracy succinctly.`
- After: `Writing $G_3(N)=\log(N/r_3(N))$ shows the required accuracy succinctly.`

**36** · issue · ST-T02 · `white-paper/ERDOS_142_ATLAS.md:971`
- Before: `Uncanny bounds at N=10^10..10^10000 (mpmath)`
- After: `Uncanny bounds at $N=10^{10},\dots,10^{10000}$ (mpmath)`

**37** · issue · ST-T18 · `white-paper/ERDOS_142_ATLAS.md:2309`
- Before: `β₄(11)=27/56, β₄(12)=β₄(13)=33/70, β₄(D)=8/17 for 14 ≤ D ≤ 16`
- After: `$\beta_4(11)=27/56$, $\beta_4(12)=\beta_4(13)=33/70$, $\beta_4(D)=8/17$ for $14\le D\le16$`

**38** · issue · ST-L10 · `white-paper/ERDOS_142_ATLAS.md:1961`
- Before: `Several consecutive cutoffs represent the very same extremal value.`
- After: `Several consecutive cutoffs have the same extremal value.`

**39** · bug · PDF text mode · `white-paper/ERDOS_142_ATLAS.pdf (extracted text)`
- Before: `gives a deficit of order (log N / log log N)^{1/6} , so the exponent window is`
- After: `gives a defect of order $(\log N/\log\log N)^{1/6}$, so the exponent window is  [typeset as math]`

**40** · bug · raw MathML · `papers/suite/E142-P4-Atlas.md:464`
- Before: `<math display="inline" xmlns="http://www.w3.org/1998/Math/MathML"><semantics><mrow><mi>ρ</mi> … \rho(N)=T(N,r-1)^2/(T(N,r-2)T(N,r))`
- After: `$\rho(N)=T(N,r-1)^2/(T(N,r-2)T(N,r))$`

**41** · issue · ST-T28 · `papers/suite/E142-P3-Navigator.md:131`
- Before: `Problems with the methods`
- After: `Problems with the methods  [the cell currently starts with three U+00A0 characters; drop them and show depth by the section number 11.2 or by a nested list]`

**42** · issue · ST-T03, ST-T01 · `reports/Erdős 142 Opus research dossier.md:584`
- Before: `The multiplicative upper bound r_3(mn) <= r_3(m) r_3(n) is false`
- After: `The multiplicative upper bound r₃(mn) ≤ r₃(m) r₃(n) is false`

**43** · conflict · k ≤ 2 convention · `reports/Erdős 142 Opus research dossier.md:590`
- Before: `'k <= 2: r_2 = 1 and r_1 = 0. The Lean main theorem includes these degenerate k.'`
- After: `` 'k <= 2: r_2 = 1 and r_1 = 0. The Lean main theorem includes these degenerate k.' [correction row, quotation left intact: formal-conjectures `maxCard_zero` and `maxCard_one` give r₀(N) = r₁(N) = N, and r₂(N) = 1; the value for k ≤ 1 depends on whether a one-term progression counts as nontrivial] ``

**44** · issue · raw math, n collision · `reports/Erdős 142 Opus research dossier.md:147`
- Before: `give r_k(N) > C·N·2^{−n·2^{(n−1)/2}(log₂N)^{1/n} + (1/(2n))log₂log₂N} with **n = ⌈log₂ k⌉**`
- After: `give $r_k(N)>C\,N\,2^{-m2^{(m-1)/2}(\log_2N)^{1/m}+\frac1{2m}\log_2\log_2N}$ with $m=\lceil\log_2k\rceil$`

**45** · error · rounding direction, ST-T16b · `reports/Erdős 142 Opus research dossier.md:8`
- Before: `N·exp(−(2.220039+o(1))√ln N)`
- After: `$N\exp\bigl(-(2\sqrt{\log(24/7)}+o(1))\sqrt{\log N}\bigr)$, with $2\sqrt{\log(24/7)}=2.2200393521\ldots$ (the printed 2.220039 is rounded down and states a slightly stronger bound)`

**46** · issue · ST-L09 · `reports/Erdős 142 Opus research dossier.md:221`
- Before: `is starred on Tao's optimization-constants table as minimally verified`
- After: `is starred on Tao’s optimization-constants table with the table’s own status “minimally verified”`

**47** · problem · ST-L05 · `reports/Erdős 142 Opus research dossier.md:679`
- Before: `Heath-Brown versus Szemeredi ordering`
- After: `Heath-Brown versus Szemerédi ordering`

**48** · issue · register view, ST-N03 · `CLAIMS.md:347`
- Before: `Cutoff 27 has beta_3([27]) = 2/7 exactly, strictly below the 8/27 plateau.`
- After: `Cutoff 27 has $\beta_3(27)=2/7$ exactly, strictly below the $8/27$ plateau.`

**49** · issue · register view, ST-N04 · `CLAIMS.md:57`
- Before: `1/6 <= liminf log G_3/loglog N <= limsup <= 1/2`
- After: `$1/6\le\underline\theta_3\le\overline\theta_3\le1/2$, where $\underline\theta_3,\overline\theta_3$ are the liminf and limsup of $\log G_3(N)/\log\log N$`

**50** · issue · register view, ST-T13 · `CLAIMS.md:525`
- Before: `N = 4.7 x 10^22`
- After: `$N=4.7\times10^{22}$`

## 7. Plan for the improvement waves

| wave | action | files | method | risk |
|---|---|---|---|---|
| S1 | adopt the notation rows and decisions D1–D13 | `papers/suite/common/notation.md`, `docs/NOTATION.md` (owner: GLM lane for the root documents, Grok for the suite) | edit tables; regenerate P1 and P3 | low |
| S2 | rename collided symbols | `ATLAS.md`, the white paper, P1, P5, `HYPOTHESES.md` | targeted edits: $\theta_k\to\kappa_k$ in hypothesis T2; $\alpha_{k,D}\to\beta_k(D)$; $\delta(L_D)\to\alpha_k(L_D)$; $H_3\to\mathcal H_3$; $p_k\to\xi_k$; $L_2\to\Lambda_2$ | medium: several seats own these files; edit by pathspec |
| S3 | status wording | `README.md` lines 11, 15, 97; P1 line 18; P5 | follow §5.2 | low |
| S4 | formulas out of code spans | `ATLAS.md`, white-paper source, `MEGA_REPORT.md`, `FORMALIZATION.md`, `README.md` | a converter that maps a code span containing math glyphs to `$…$` (the lint finds the 963 spans); human review of each file; `just papers` before and after | medium: about 1,000 edits; review needed for spans that really are code |
| S5 | the white-paper PDF | `white-paper/` build | typeset math in the HTML or build from the LaTeX path; replace Windows-only fonts | medium |
| S6 | generators emit typeset forms | `scripts/gen_tables.py` and the register renderers (`STYLE-R1`) | a renderer map ASCII to Unicode and math; then drop the *register* profile | medium |
| S7 | this lane’s own files | `reports/`, `research_notes/…` | mechanical: US spelling, math, curly quotes, accents | low |
| S8 | adopt the lint | `scripts/style_lint.py`, `just style`, a CI step that reports and never gates | copy the runner and the spec; follow `AGENTS.md` rule 5 | low |
| S9 | upstream notes | Mathlib `rothNumberNat` docstring; formal-conjectures `variants.lower` | the owner decides whether to file them | low |

Order: S1, S3 and S7 first (cheap, no conflicts); S2 next; S4 and S5 in parallel by different seats; S6 and S8 last, because they depend on S1.

## 8. What could not be done, and what is uncertain

- The TeX engine and the HTML-to-PDF path were not run (no network permission for the `tectonic` bundle; the white-paper build tool was not located). Glyph coverage is therefore inferred from text extraction and font lists only.
- Kelley–Meka, Bloom–Sisask, Green–Tao, Leng–Sah–Sawhney, Raghavan Theorem 1.4 and the Peluse survey were read through a query tool, not line by line; Er80 and the Erdős–Turán paper were not re-read.
- The lint cannot judge truth. The mathematical statements in §3.1 (definitions, the defect-exponent window, the sandwich) were checked against the repository’s own statements and against the sources of §1.1; they were not re-proved.
- The notes folder, `seats/`, `lab/` READMEs, Lean sources, `FINDINGS.tsv`, `BOUND_ZOO.csv` and the HTML dossier were not scanned. The register-level checks of the spec (STYLE-REG1 to REG7) are specified but not implemented.
- The repository head moved from `c2aa10b` to `fb4c61df10fec974eada50f6298da4b9dd494da7` during the pass; later edits by other lanes are not reflected.
- Hits are counts of patterns, not of errors. The false-positive families are listed per rule in the spec.

## Appendix A. Sources used

- B. Green, *100 open problems* (Oxford, preprint), Problem 9; B. Green, “Arithmetic progressions”, J. London Math. Soc. 2026 (search excerpt).
- Elkin, arXiv:0801.4310; O’Bryant, arXiv:0811.3057 (Electron. J. Combin. 18 (2011), P59); Elsholtz–Hunter–Proske–Sauermann, arXiv:2406.12290; Green–Tao, arXiv:1705.01703; Kelley–Meka, arXiv:2302.05537; Bloom–Sisask, arXiv:2309.02353; Leng–Sah–Sawhney, arXiv:2402.17995; Peluse, arXiv:2509.22962; Raghavan, arXiv:2603.27045v3.
- Mathlib, `Mathlib/Combinatorics/Additive/AP/Three/Defs.lean` (revision `0df444a360eaa60ab8c11dca51a86af692955474`); formal-conjectures, `FormalConjectures/ErdosProblems/142.lean` and `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` (revision `72c0a4648ab62d881b1d133312509813a348d6fd`).
- This dossier’s note `01_primary_sources_history.md` for Er80’s notation.
- Repository documents named in §6.1, at commit `c2aa10bf7735549c4288f9a298005f264be1a764`.
- Computation: 30-digit decimal arithmetic for $2\sqrt{\log(250/73)}$, $2\sqrt{\log(24/7)}$ and $2\sqrt{2\log2}$; `pdftotext` and `pypdf` for the PDFs; the lint of this note for the counts.
