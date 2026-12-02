# Terminology and typography

The canonical spellings, symbols and conventions of the atlas, with the check
that holds each one in place. This is the register the papers, the site and
the white-paper pack are written against.

## The canonical objects

| Object | Canonical form | Not | Meaning |
|---|---|---|---|
| the extremal function | $r_k(N)$ | $r(k)$, $R_k(N)$ | the largest size of a subset of $\{1,\dots,N\}$ with no non-constant $k$-term progression |
| the bounded-difference density | $\beta_k(D)$ | $\alpha_{k,D}$, $f(D)$, $\delta_k(D)$ | the limiting density when the common difference is restricted to $1..D$ |
| the defect | $G_k(N)=\log(N/r_k(N))$ | the deficit | the shortfall of the extremal function from $N$ |
| the defect exponent window | $1/6 \le \liminf \frac{\log G_3(N)}{\log\log N} \le \limsup \frac{\log G_3(N)}{\log\log N} \le 1/2$ | "the shape is pinned down" | open; the bounds allow the limit not to exist |
| the finite interval bound | $f_{k,D}(N)$ | $\beta_k(D)$ | the maximum on one interval of length $N$ with differences at most $D$; a different quantity from $\beta_k(D)$ |
| the cutoffs | $D$ | the cutoff $d$ | the largest forbidden common difference |
| the levels | $k$ | $K$ | the number of terms in the forbidden progression |

Subscripts are set in prose with a subscript in HTML and with a subscript in
LaTeX. The Unicode subscript forms are used only in prose, never inside
math: write $\beta_3$, not the Unicode subscript form, wherever a LaTeX
renderer or a math parser will see it.

## Logarithms

Every logarithm states its base. The repository writes $\log N$ for the
natural logarithm and $\log_2 N$ for base 2, and the registers follow the
same rule.

The lower-bound constants are the place this matters most, because the two
conventions differ by a factor of $1/\sqrt{\ln 2} \approx 1.20112$: the
base-2 coefficient is the natural-log coefficient multiplied by that factor.

| construction | natural log | base 2 |
|---|---|---|
| Behrend 1946 | $2\sqrt{2\ln 2} = 2.354820$ | $2\sqrt{2} = 2.828427$ |
| Elsholtz–Hunter–Proske–Sauermann 2024 | $2\sqrt{\ln(24/7)} = 2.220039$ | $2\sqrt{\log_2(24/7)} = 2.666539$ |
| 555tery 2026 | $2\sqrt{\ln(250/73)} = 2.219010$ | $2.665303$ |

A constant quoted without its base is wrong, not merely unclear. Enforced by
`papers/suite/tools/check_constants.py`, which recomputes all of them and
scans for the Behrend pairing mistakes that have occurred in this project.

## Terms that collide

These are different objects that share a name. The distinction is preserved
deliberately; do not unify them.

| the term | means here | must not be confused with |
|---|---|---|
| $r_{k,D}$ | O'Bryant's quantity: sets with no $k$-term *polynomial* progression of degree at most $D$ (arXiv:0811.3057) | the atlas's difference-bounded $\beta_k(D)$; the two coincide only at $D=1$ |
| "asymptotic formula" | an explicit $g_k$ with $r_k(N)/g_k(N)\to1$ | "asymptotic equivalence", which the formal conjecture does not fix |
| "exact" | an exact rational density | "exact rational", which the phrase usually carries in the registers |
| "proved" | a published argument | "proof-checked", which means the Lean kernel accepted it |
| "certified" | a finite certificate accepted by an independent program | "verified", which the atlas reserves for statements it checked itself |
| "asymptotic" | a statement about $N$ growing | the finite values at $N\le211$, which are not an asymptotic |
| "witness" | a set that attains a bound | "certificate", which proves the bound rather than attaining it |

## House style

- Quotation marks are typographic in prose: curly double and single quotes.
  Straight quotes appear only inside code spans.
- Dashes: an en dash for ranges and a minus sign for arithmetic. A Unicode
  minus inside a math span is written as a LaTeX minus.
- Spacing around binary operators follows the surrounding convention:
  $k \ge 3$, not an ASCII comparison operator. ASCII comparison operators
  inside prose are a lint finding.
- Headings are sentence case.
- Numbers in running prose keep the decimal precision the source supports;
  a rounded figure is labelled as an approximation.
- The label vocabulary is exactly nine: verified, proof-checked, paper-only,
  computer-assisted, conjecture, speculation, reported, derived, unverified.
  The finding vocabulary is exactly ten: bug, error, issue, problem, concern,
  dilemma, conflict, gap, hole, blindspot.
- Every paper and page states that Erdős #142 remains open.

## The typography audit

A scan of the canonical tree found no mojibake, no unbalanced math
delimiter and no stray non-printing byte. The apparent exceptions are
legitimate: a money amount, a shell variable such as `$out` or `$python`,
and one deliberate mention of the character Â in another lane's evidence log.

The prose gate is `scripts/lint_math_prose.py --check`, which runs against
the recorded baseline in `scripts/lint_baseline.json`. The baseline records
the findings that are deliberately kept: third-party trees, another lane's
evidence, and the generated mirrors of register rows that quote source text
verbatim. Update the baseline only when the change is intended.

## Checking a document against this register

    python -B papers/suite/tools/lint_text.py --repo
    python -B papers/suite/tools/check_numbers.py
    python -B papers/suite/tools/check_constants.py
    python -B scripts/lint_math_prose.py --check
    python -B scripts/check_front_door.py

The first three are typography, number and constant checks; the fourth is the
prose gate; the fifth is the front-door consistency check, which recomputes
the counts and the ladder reach that every front door quotes.
