AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, notation, terminology and style standard), 2026-12-01 PT.

# Style lint specification for the Erdős #142 repository

Version 1.0.0, 2026-12-01 (Pacific Time). Written from commit `c2aa10bf7735549c4288f9a298005f264be1a764`. Companion of `research_notes/Erdős 142 Opus research dossier/37_notation_terminology_style.md` (the standard); this file is the machine-checkable form of that standard. The lint is **report-only**: it informs and never gates a commit, a push or a release (AGENTS.md, hard rule 5).

## 1. What this file is

A rule set (59 rules: 46 pattern rules, 12 document-level mix rules, 1 paragraph-level mix rule; 6 error, 26 warning, 27 info) plus the contract of the reference runner. The patterns are data in the fenced block `json e142-style-rules` at the end of this file; the table in §5 is generated from the same data, so the two cannot diverge. Every rule carries its rationale, its fix, its known false positives and at least one positive and one negative test (122 test cases in all). A later pass can run the lint on every document with one command (§2) and triage by severity.

The reference runner is `research_notes/Erdős 142 Opus research dossier/reconciled/tools/style_lint.py` (standard library only, Python 3.10 or later, about 300 lines). Any other implementation that passes the self-tests of §8 is equally valid.

### 1.1 Relation to the linters already in the repository

Three tools already check text. This specification is a superset in vocabulary, notation and wording rules and does not replace their link and path checks.

| existing tool | behavior | exit status | overlap with this spec | not covered by this spec |
|---|---|---|---|---|
| `scripts/lint_math_prose.py` | informational counts of replacement character, `??`, ASCII `Erdos`, ASCII operators, odd number of dollar signs, over `ATLAS.md`, `HYPOTHESES.md`, `MEGA_REPORT.md`, `AGENTS.md`, `papers/suite`, `white-paper`, `docs`, `lean/README.md`, `tsotchke/REPO_MAP.md` | always 0 | ST-T27, ST-T33, ST-L05, ST-T03 | odd dollar signs; it does not scan `README.md`, `CLAIMS.md`, `FRONTIER.md`, `reports/` or `research_notes/` |
| `papers/suite/tools/lint_text.py` | strict check of the paper sources and `common/`: Erdős spelling, ASCII operators, spaced hyphen, subscripts outside math, ASCII Greek, Unicode inside math, bare function names in math, `\ln`, multi-digit log base, repeated words, hyphen before a digit, Unicode subscripts, odd dollar signs, broken relative links, missing repository paths | **1 when anything is found** | ST-L05, ST-T03, ST-T07, ST-T01, ST-T15, ST-T16a, ST-T32, ST-T34, ST-T06 | odd dollar signs, broken links, missing paths (these stay there). Its exit status 1 is in tension with AGENTS.md rule 5 (CI informs, never gates) wherever a workflow treats it as required |
| `papers/suite/tools/verify_glyphs.py` | text layer of the five suite PDFs: U+FFFD, U+FFFE, U+FFFF and the survival of ≤ ≥ | raises | the source-side ST-T27 | the PDF-side checks of the standard (raw carets, dollar signs, font list, producer) |
| `scripts/novelty_gate.py` | rows that say first, new, novel, record | informational | ST-L08 (text), STYLE-REG5 (registers) | the register-level gate stays there |

Recommendation: keep this specification as the single registry of rule ids; let the three tools cite its ids in their messages, or call the runner with `--only`; keep the link and path checks in `lint_text.py`.

## 2. How to run

```
py -3.12 "research_notes/Erdős 142 Opus research dossier/reconciled/tools/style_lint.py" --spec "research_notes/Erdős 142 Opus research dossier/reconciled/STYLE_lint_spec.md" --selftest
py -3.12 "research_notes/Erdős 142 Opus research dossier/reconciled/tools/style_lint.py" --spec "research_notes/Erdős 142 Opus research dossier/reconciled/STYLE_lint_spec.md" --root . --files README.md ATLAS.md "papers/suite/*.md" "white-paper/*.md" --out lint_out
```

Outputs in `--out` (UTF-8): `hits.csv` (file, rule, line, column, match, line text), `counts.csv` (rule counts per file), `mix.csv` (variant counts per mix rule and file, the non-canonical variants used, and a column `mixed` that is True when the document is flagged), `summary.json`. `--only ST-T03 ST-L05` runs selected rules; `--no-profiles` ignores the profile table (§4); `--strict` makes the exit status 1 when an `error` hit exists (for local use only; CI must not use it as a gate). The matching text of rule ST-P01 (personal identifiers) is redacted in every output on purpose.

## 3. The model of a document

The runner splits a Markdown document into four classes of character before any prose rule runs, so that mathematics and code are never judged as prose:

| class | what belongs to it | how recognized |
|---|---|---|
| code | fenced code blocks (backtick or tilde fences, except those whose info string starts with `math`), inline code spans | CommonMark fences; backtick runs of equal length |
| math | `` ```math `` blocks, `$$…$$`, GitHub `` $`…`$ `` spans, inline `$…$` (pandoc rule: the opening dollar is not followed by a space; the closing dollar is not preceded by a space and not followed by a digit; an escaped dollar never opens) | regular expressions in the runner |
| url | HTML comments, HTML tags, bare URLs, link targets `](…)`, reference definitions, repository paths ending in a known extension or a slash, bare file names with a known extension | regular expressions in the runner |
| prose | everything else | |

Each rule names the view it reads: `prose` (code, math and url replaced by placeholder letters or symbols, so word boundaries survive), `math` (only math spans), `code` (only code spans and blocks) or `raw` (the whole text). A rule reports line and column of the first character of the match in the original text.

Limits of the model, each of which can cause a false positive or a false negative: indented code blocks are not recognized; `\(…\)` and `\[…\]` are treated as escaped characters, as GitHub does; a currency amount with two dollar signs on one line can pair them as math only if the pandoc rule allows; HTML tables with Markdown inside are read as prose with url-class tags; text inside a link label is prose (so a DOI typed as a link label is seen as prose).

## 4. Profiles

A profile disables rules for a class of files. The assignment table is in the JSON block (`assign`, first match wins).

| profile | files | disabled rules | reason |
|---|---|---|---|
| register | `CLAIMS.md` and other generated register views | ST-T01, ST-T02, ST-T03, ST-T05, ST-T06, ST-T07, ST-T09, ST-T10, ST-T13, ST-T14, ST-T16b, ST-T22b, ST-N03, ST-N04, ST-T25, ST-T23 | The source of truth is ASCII CSV or TSV, where ASCII storage forms are legal. Recommendation STYLE-R1 (below) is that the generators emit typeset forms in rendered views, after which the profile can be dropped. |
| standard-docs | the standard (`37_notation_terminology_style.md`) and this file | ST-T01, ST-T02, ST-T03, ST-T08, ST-T10, ST-T11, ST-T12, ST-T16a, ST-T16b, ST-T19, ST-T20, ST-T29, ST-T32, ST-T09, ST-T14, ST-T13, ST-T05, ST-T06, ST-T07, ST-T22b, ST-N01, ST-N01b, ST-N02, ST-N03, ST-N04, ST-N10, ST-L05, ST-L06a, ST-L06b, ST-L07, ST-L08, ST-L09, ST-L10, ST-L12, ST-L13 | They mention banned forms by design; only the rules that detect mentions are off, every other rule stays on. |
| glyph-guide | `docs/NOTATION.md`, `papers/suite/common/notation.md`, the standard and this file | ST-T29, ST-T11, ST-T03, ST-T12, ST-N01, ST-N01b, ST-N02, ST-N03, ST-N10 | They list glyphs and macros on purpose. |

## 5. Rule index

Kinds: `regex` reports every match; `mix` reports the variants of one concept used in one document and flags the document when two or more variants occur and at least one is not canonical; `para_mix` reports a paragraph in which two patterns co-occur. Tests are in the JSON block.

| id | name | kind/scope | severity | what it flags and why | fix | known false positives |
|---|---|---|---|---|---|---|
| ST-T01 | raw-subscript-in-prose | regex/prose | warning | A raw ASCII subscript outside code and math renders as literal underscores, or as accidental emphasis, in GitHub, in pandoc and in the PDF. | Wrap the symbol in math ($r_3(N)$), or use Unicode subscript digits for a single digit (r₃(N)), or put it in a code span if it names a file or identifier. | Identifiers and file names written without backticks and without an extension (seat_2, run_1); table cells that quote ASCII register text. |
| ST-T02 | raw-caret-in-prose | regex/prose | warning | A raw caret outside math is not a superscript in any renderer. | Use math ($2^t$), or a Unicode superscript for a single digit (m²), or a code span. | Regular-expression or shell text written without backticks. |
| ST-T03 | ascii-relation-in-prose | regex/prose | error | ASCII relations and arrows in running text break the typography and, in HTML, may be swallowed as tags. | Use ≤ ≥ ≠ → ← ⇒ ≈ in prose, or $\le$ $\ge$ $\ne$ $\to$ in math. ASCII forms stay legal only in code spans, code blocks and CSV/TSV cells. | Quoted program output typed without backticks; prose arrows that the author deliberately wants ASCII (rare). |
| ST-T04 | backslash-relation-in-math | regex/math | error | \<= and \>= are not LaTeX relations; they typeset a spacing command and a symbol (docs/NOTATION.md already bans them). | Use \le and \ge. | None expected. |
| ST-T05 | hyphen-for-numeric-range | regex/prose | info | A numeric range takes an en dash; the hyphen reads as a minus or as part of an identifier. | Write 23–26 (U+2013), or “23 to 26” in a sentence that already uses a dash. | Identifiers such as 0-1 knapsack, phone-like IDs, part numbers. ISO dates are excluded by construction. |
| ST-T06 | hyphen-minus-as-minus-in-prose | regex/prose | warning | A hyphen-minus before a numeral or after a one-letter variable in running text is a minus sign typed as a hyphen; it can break across lines and is shorter than a minus. | Write − (U+2212): −0.5, N−1, or put the expression in math ($N-1$). | Identifiers of the form letter-digit (Q-3, R-1, K-4) and command-line flags written without backticks. |
| ST-T07 | spaced-hyphen-as-dash | regex/prose | warning | A spaced hyphen used as a dash is a typewriter habit. | Use an en dash with spaces (–) or, preferred, an unspaced em dash (—), or recast with a comma, colon or parentheses. | Bullet markers and table separator cells (skipped by construction). |
| ST-T08 | double-hyphen-as-dash | regex/prose | warning | -- and --- are LaTeX or plain-text conventions and are not converted by GitHub Markdown. | Use – for ranges and — for a break in a sentence. | Command-line flags (--strict) are not matched because they follow a space and precede a letter. |
| ST-T09 | straight-double-quote | regex/prose | info | Straight double quotes in prose mix with curly quotes elsewhere (see ST-T25) and cannot nest correctly. | Use “ ” in prose. Keep " in code, JSON and HTML attributes. | Inch marks; quoted literal strings typed without backticks. |
| ST-T10 | straight-apostrophe | regex/prose | info | A straight apostrophe in a contraction or possessive is a typewriter form. | Use ’ (U+2019). Avoid contractions in a paper. | Names with a straight apostrophe in a source title (O'Bryant) that the author copied; prefer ’. |
| ST-T11 | unicode-minus-in-code | regex/code | warning | Code, shell and data cells must use ASCII hyphen-minus; U+2212 breaks parsers and copy-paste. | Replace − by - inside code spans and blocks. | A code span that quotes typeset output on purpose. |
| ST-T12 | unspaced-relation-in-prose | regex/prose | info | A Unicode relation glued to its operands is hard to read and prevents line breaking. | Write k ≥ 3 with spaces, or $k\ge3$ in math. | Compact table cells where width is scarce. |
| ST-T13 | ascii-times | regex/prose | info | An ASCII x or asterisk between numbers is not a multiplication sign. | Use × (U+00D7) in prose, \times in math. | Dimensions in file names or code (masked). |
| ST-T14 | unspaced-large-integer | regex/prose | info | A five-digit or longer integer without separators is hard to read. | Use a comma in running prose and tables (10,000), or a thin space in LaTeX ($10\,000$ or \num{10000}); raw digits stay in code. | Identifiers (arXiv numbers, seeds, hashes of digits only, DOIs) typed without backticks. |
| ST-T15 | bare-function-name-in-math | regex/math | error | log, exp, max and similar words typed bare inside math are italic variable products (l·o·g) with wrong spacing. | Use \log, \exp, \max, \min, \sup, \inf, \lim, \gcd, or \operatorname{lcm} in math. | Words inside \text{}, \mathrm{} or \operatorname{} braces are not matched; a variable named in or max is not expected. |
| ST-T16a | natural-log-spelled-ln-in-math | regex/math | warning | This repository’s log is the natural logarithm (docs/NOTATION.md); a second symbol for the same function invites mismatched constants. | Write \log, and say once that log is natural. Write \log_2 when base 2 is meant. | Quotations of sources that use ln. |
| ST-T16b | natural-log-spelled-ln-in-prose | regex/prose | warning | As ST-T16a, in running text and in formulas typed without math. | Write log (natural) and keep ln only in a quotation. | A Latin or French word spelled ln is not expected. |
| ST-T17 | le-leq-leqslant-mix | mix/math | info | Mixed spellings of the same relation hinder search and diffs; the repository convention is \le and \ge (docs/NOTATION.md). | Use \le and \ge everywhere in math. | Imported LaTeX that must stay verbatim. |
| ST-T18 | unicode-subscript-and-latex-subscript-in-one-paragraph | para_mix/prose+math | info | docs/NOTATION.md: do not mix r₃ and $r_3$ inside one paragraph; the two glyph sets differ in size, baseline and font. | Choose one form per paragraph. Prefer math for any symbol that has an argument or a second index. | A paragraph that quotes a table cell in Unicode next to a displayed formula. |
| ST-T19 | mathbb-without-braces | regex/math | info | \mathbb Z relies on a space; \mathbb{Z} survives macro expansion and conversion tools. | Write \mathbb{Z}, \mathbb{N}, \mathbb{R}, \mathbb{F}_p, or define \ZZ in the macro set. | None. |
| ST-T20 | ambiguous-log-power | regex/math | info | \log(N)^{1/6} can be read as \log(N^{1/6}); the printed abstract of arXiv:2603.27045 uses this form and differs from its Theorem 1.4. | Write (\log N)^{1/6} and (\log\log N)^{-1/6} with explicit outer parentheses. | A genuine log of a power, e.g. \log(N)^2 meaning \log(N^2), is not expected. |
| ST-T21 | hyphenated-joint-author-compound | regex/prose | warning | Joint-author and two-person compounds take an en dash (Kelley–Meka), a hyphen is for a single hyphenated surname (Heath-Brown). | Replace the hyphen by U+2013. | Maker-Breaker style game names; a surname that is itself hyphenated. |
| ST-T22 | dots-mix | mix/math | info | amsmath chooses the correct vertical position for \dots from context; \ldots and \cdots hard-code it. | Write \dots. | \cdots is legitimate for a centered operator run when \dots would guess wrongly. |
| ST-T22b | three-ascii-dots-in-prose | regex/prose | info | Three ASCII dots are not an ellipsis character. | Use … (U+2026) in prose. | Ranges written 1..D are not matched. |
| ST-T23 | dash-style-mix | mix/prose | info | Two or three dash styles in one document read as inconsistent; spaced em dashes are also the commonest stylistic tell of machine drafting. | Use the unspaced em dash for a break (sparingly) and the en dash, unspaced, for ranges and for joint authors. | Quoted sources. |
| ST-T24 | date-format-mix | mix/prose | info | Month-day-year and abbreviated forms are ambiguous across locales. | ISO 8601 (2026-12-01) in tables, registers, file names and metadata; 1 December 2026 in running prose; name the time zone (PT or UTC) once per document. | Quoted dates. |
| ST-T25 | quote-style-mix | mix/prose | info | Straight and curly quotes in the same document show up as two different glyph shapes. | Use curly quotes in prose throughout. | Code and JSON, which are masked. |
| ST-T26 | invisible-or-bidi-character | regex/raw | warning | Zero-width characters, BOMs inside a file and bidirectional controls are invisible and survive copy-paste into LaTeX and code. | Delete them. Keep one BOM only at byte 0 if a tool needs it (the repository does not). | None. |
| ST-T27 | replacement-character | regex/raw | error | U+FFFD is the product of a failed decode: some text was lost. | Recover the original text from the source or from git history. | None. |
| ST-T28 | special-space-character | regex/raw | info | No-break and thin spaces are legitimate but invisible in Markdown source; they should be deliberate. | Use them only before units, in § 5 and in k ≥ 3 where a break is harmful; in LaTeX use ~ and \,. | Deliberate no-break spaces. |
| ST-T30 | thousands-comma-inside-math | regex/math | info | Inside math mode a comma is punctuation and gets a following space: $10,000$ prints as 10, 000. | Write 10{,}000 in math, or move the number out of math (10,000). | A list of two numbers such as (3,100) written without braces. |
| ST-T31 | project-macro-in-markdown | regex/math | error | GitHub’s MathJax cannot expand project macros; they exist only in the PDF build preamble. | In Markdown sources write plain LaTeX (r_k(N), \mathbb{Z}, \varepsilon). | A fenced LaTeX example that documents the macros (code, not math). |
| ST-T32 | unicode-symbol-inside-math | regex/math | warning | Unicode operators and Greek letters inside $…$ render in a text font, are not spaced as relations, and are not found by TeX-aware tools (the repository’s papers/suite/tools/lint_text.py already enforces this). | Write \le, \ge, \ne, \approx, \to, -, \times, \cdot, \dots, \beta, \alpha, \delta, \theta, \sigma, \pi, \infty, \sum, \sqrt inside math. | A Unicode glyph inside \text{} of an MathJax-only page; none expected. |
| ST-T33 | double-question-mark | regex/prose | warning | A doubled question mark in prose usually marks a lost character (an encoding failure) or an unfinished sentence (scripts/lint_math_prose.py already reports it). | Recover the lost character from the source, or finish the sentence. | Quoted text that contains the sequence. |
| ST-T34 | repeated-word | regex/prose | warning | A repeated function word (“the the”) is a copy-edit slip (papers/suite/tools/lint_text.py already reports it). | Delete one of the two. | A deliberate repetition in a quotation. |
| ST-N01 | extremal-function-lowercase-argument | regex/math | info | The extremal function of Erdős #142 takes the interval length N. A lowercase argument is legitimate only after the text says that n is a generic length (word length, in the bounded-difference model). | Write r_k(N) for the problem; write r_k(n) only inside a statement that begins “for every length n”. | Sandwich statements r_3(n)/(n+D) that deliberately range over lengths; f_{k,D}(n) (not matched) is correct. |
| ST-N01b | extremal-function-lowercase-argument-unicode | regex/prose | info | As ST-N01 for the Unicode-subscript form. | As ST-N01. | As ST-N01. |
| ST-N02 | legacy-psd-lift-G-of-N | regex/math | warning | G(N) was the pre-0.5.0 name of the first PSD lift; G_k(N) is the defect log(N/r_k(N)). Leaving G(N) in a text creates a collision. | Write SA_1^+(N) for the PSD lift and G_k(N) for the defect. | Historic quotations of v0.4.x text. |
| ST-N03 | bracket-argument-of-beta | regex/raw | info | beta_k([D]) uses [D] for the SET {1,...,D} of constrained steps, but [N] elsewhere is the ground set of positions. Two roles for one bracket. | Write beta_k(D) for the cutoff D. Reserve beta_k(S) with S a set of constrained steps for non-initial-segment sets such as [19] ∪ {27}. | Register cells in BOUND_ZOO.csv and CLAIMS.md, where ASCII is the storage form. |
| ST-N10 | H3-name-collision | regex/math | info | H_3(N) (3-uniform hypergraph of 3-APs in [N]) and H_m (Heisenberg group of order m^3) coincide at the symbol H_3. | Rename the hypergraph \mathcal{H}_3(N) or \mathscr{H}_3(N) and keep H_m for the group (or write \mathrm{Heis}_m). | A text that uses only one of the two meanings. |
| ST-L01 | nontrivial-mix | mix/prose | warning | The sources split (Kelley–Meka, Bloom–Sisask, Mathlib: non-trivial; Green, Raghavan: nontrivial). One repository needs one spelling, and one definition: d ≠ 0. | Write nontrivial (AMS closed form). Define once: a k-AP a, a+d, …, a+(k−1)d is nontrivial if d ≠ 0, equivalently if its k terms are distinct; in [N] take d ≥ 1. | Quotations. |
| ST-L02 | k-AP-phrase-mix | mix/prose | warning | The object is one thing; the phrase should be one of two: the full phrase at first use and the abbreviation after it is defined. | Define “k-term arithmetic progression (k-AP)” once. Use “k-AP” afterwards. Write three-term only in prose for k = 3. | Mathlib/formal-conjectures names (IsAPOfLength) quoted in prose. |
| ST-L03 | AP-free-naming-mix | mix/prose | info | Names for the same property proliferate: AP-free, progression-free, 3AP-free (Mathlib), cap set (a F_3^n term). | k-AP-free as the canonical adjective; progression-free when k is fixed by context; Salem–Spencer set for a 3-AP-free subset of the integers; cap set only for F_3^n. | Mathlib identifier ThreeAPFree in code (masked). |
| ST-L04 | problem-name-mix | mix/prose | info | The problem has an established name; the repository uses two short forms. | Erdős Problem #142 at first use, Erdős #142 afterwards, never Problem 142 or Erdos 142 in prose. | Titles quoted from other sources. |
| ST-L05 | name-without-diacritic | regex/prose | warning | Misspelled or de-accented names appear in the PDFs and defeat searches. Erdős has an o with double acute (U+0151), not ö, õ or ô. | Erdős, Szemerédi, Turán, Sárközy, Csajbók, Kıral (dotless i), Lovász. ASCII spellings stay legal only in URLs, file names, BibTeX keys and erdosproblems.com. | A person who actually writes the name without diacritic. |
| ST-L06a | banned-hype-word | regex/prose | error | AGENTS and the repository rules ban hype; a status claim must be a status, not an adjective. | Replace by the checkable fact: “improves the exponent from 1/9 to 1/6 (preprint)”. | A quotation (Green’s 2024 update on Kelley–Meka uses the word) that is clearly attributed. |
| ST-L06b | discouraged-intensifier | regex/prose | warning | These are promotional claims of rank rather than facts. | State the date and the quantity: “as of 2026-11-30, the best published upper bound is …”. | Attributed quotations. |
| ST-L07 | claims-to-solve-142 | regex/prose | warning | Erdős #142 is open; no text may say that anything solves, proves, resolves or settles it. | Rewrite as a statement about what is proved: “This bound does not solve Erdős #142; it narrows the exponent window.” | Negated sentences are skipped by the line filter; a sentence about another problem number is not matched. |
| ST-L08 | novelty-claim-without-prior-art | regex/prose | warning | docs/NOVELTY_GATE.md: a row that says new, novel, first or record must cite prior art or say priority: unverified. | Add the search log or write “priority unverified”; prefer “new as far as we can tell (search log: …)”. | A line that already cites OEIS, an arXiv number or RZ 2009 is skipped. |
| ST-L09 | verified-without-agent | regex/prose | warning | “Verified” without an agent does not say what was checked (a kernel, a certificate checker, a replay, a human). | Say “kernel-checked (Lean 4.35)”, “certificate-checked by two independent programs”, “replayed by …”, or “computed”. | The label word `verified` in the nine-label vocabulary of AGENTS.md when it stands alone in a table cell (skipped). |
| ST-L10 | filler-or-hedge | regex/prose | info | Padding and intensifiers, a standard mark of machine-drafted text; they carry no claim. | Delete, or replace by the fact that earned the adverb. | “Clearly” inside a quoted source; “in order to” before a long infinitive is sometimes needed. |
| ST-L12 | ambiguous-allowable-differences | regex/prose | warning | In the bounded-difference model the differences d ≤ D are FORBIDDEN as progression steps; “allowable differences are restricted” can be read as the opposite. | Write “progressions with common difference at most D are forbidden” or “constrained differences”. | None expected. |
| ST-L15 | proved-proven-mix | mix/prose | info | Use proved as the past participle in mathematical prose; proven only as an attributive adjective. | has been proved; a proven bound. | Attributive adjective use of proven. |
| ST-L19 | spelling-variety-mix | mix/prose | warning | The repository mixes formalization/formalisation and license/licence. | US spelling throughout (the owner works in Pacific Time): normalize, formalize, license, neighbor. | Quoted British sources; the noun “analyses” is plural of analysis and is not matched. |
| ST-C01 | claim-status-vocabulary-mix | mix/prose | info | Eight words are in use for four or five different guarantees. | proved (peer-reviewed) / preprint / kernel-checked (Lean kernel accepted the statement) / certificate-checked (independent exact-arithmetic checker) / computed / conjectured. Use “formally verified” only for a checker with its own formal proof, such as cake_lpr. | Table cells whose header already says Label. |
| ST-T29 | math-typed-in-code-span | regex/code | warning | A code span that contains subscript braces or math glyphs is mathematics set in a monospaced font: it is not typeset, cannot wrap, and Unicode math glyphs often fall back to another font in PDF. | Put the formula in math ($r_k(N)\ge N\exp(-C\sqrt{\log N})$). Keep code spans for file names, commands, identifiers and literal data. | Quoted program output and Lean source with Unicode identifiers; both belong in a code span. |
| ST-N04 | iterated-log-spelled-loglog | regex/prose | warning | loglog without a space reads as one word. | Write log log N in prose, $\log\log N$ in math. | Source titles. |
| ST-L13 | dossier-branded-opus | regex/prose | warning | The owner’s instruction: the dossier is a multi-AI product; it is not branded Opus. The public name is Erdős #142 Research Dossier. | Write Erdős #142 Research Dossier; keep the folder name (a path) as it is. | A historical reference to the lane name, which is a path and is masked. |
| ST-P01 | personal-identifier-in-document | regex/raw | info | The repository is public; ORCID numbers and e-mail addresses in documents are the owner’s decision, and agents must not copy them into new text or requests. | Leave as is unless the owner decides; never copy into notes, issues or web requests. | Contact lines the owner placed deliberately. |

## 6. Register-level checks (specified, not yet implemented in the runner)

Tabular registers (`FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv`, the per-seat TSV and CSV files, `research_notes/**/9?_*.csv`) are data, not prose. A later pass should check them column by column. Each check is report-only.

| id | check | pattern or set |
|---|---|---|
| STYLE-REG1 | `class` is exactly one of the ten finding classes | bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot |
| STYLE-REG2 | `status` is exactly one of five | open, fixed, accepted, refuted, unknown |
| STYLE-REG3 | `label` is exactly one of nine | verified, proof-checked, paper-only, computer-assisted, conjecture, speculation, reported, derived, unverified |
| STYLE-REG4 | register ids are unique and never reused; a correction row has the writer's prefix and says `Corrects: ID` | per-file uniqueness; regular expression `Corrects: [A-Z]+[0-9]+` |
| STYLE-REG5 | a row that says first, new, novel, record or extends cites prior art or says `priority: unverified` | already enforced by `scripts/novelty_gate.py`; this lint adds no second gate |
| STYLE-REG6 | date columns are ISO 8601 | `^\d{4}-\d{2}-\d{2}(T[0-9:]+(Z\|[+-]\d{2}:\d{2}))?$` |
| STYLE-REG7 | decimal approximations of bounds name the rounding direction or use `≈` | the rounding rule of the standard, §4.5 |
| STYLE-R1 | renderer map for generated views (recommendation to the generators): `<=`→`≤`, `>=`→`≥`, `!=`→`≠`, `->`→`→`, ` x ` between digits→` × `, `beta_k(D)`→`β_k(D)`, `loglog`→`log log`, `[D]` as a bare argument of β→`D`, straight quotes→curly quotes | to be implemented in `scripts/gen_tables.py` |

## 7. Triage guide

1. Run with the default profiles. Fix **error** hits first: each is a defect a reader will see (ASCII relation in prose, bare `log` in math, replacement character).
2. Then **warning** hits in documents that become PDF or are linked from README.md (`README.md`, `ATLAS.md`, `white-paper/`, `papers/suite/`). The dominant family is ST-T29 (mathematics typed in code spans): fix it by converting the span to `$…$`, mechanically, one file at a time, and re-run `just papers` to see the typeset result.
3. **info** hits are for new text and for documents already being edited; do not mass-edit for them.
4. A hit that is a deliberate quotation stays; mark it with the standard's quotation convention (curly quotes and a citation), and add the file and line to the false-positive log kept next to the run output.
5. When a rule produces more than 20 percent false positives in a document class, add a profile; do not weaken the rule globally.

## 8. Self-test record

Run on 2026-12-01 against this file:

```
selftest: 122 cases, 0 failures, 59 rules
```

## 9. Maintenance protocol

- Adding a rule: new id (never reuse a retired id), `kind`, `scope`, `severity`, `pattern`, `why`, `fix`, `fp`, at least one test with expect ≥ 1 and one with expect 0; bump the minor version.
- Changing a pattern: re-run the self-test and re-run the lint on the six headline documents; record the change in the standard's changelog.
- Retiring a rule: set `"severity": "retired"` and keep the entry (the repository never deletes a row).
- Never copy matched personal identifiers into reports or requests: ST-P01 redacts them, and a rule that matches names must do the same.

## 10. Machine-readable rules

```json e142-style-rules
{
 "id": "e142-style-rules",
 "version": "1.0.0",
 "date": "2026-12-01",
 "note": "report-only; CI informs, never gates (AGENTS.md rule 5). Masking classes: code, math, url.",
 "profiles": {
  "register": {
   "note": "Generated register views whose source of truth is ASCII CSV/TSV. ASCII storage forms are legal there; the recommendation is that the generator emits typeset forms in rendered views (STYLE-R1).",
   "disable": [
    "ST-T01",
    "ST-T02",
    "ST-T03",
    "ST-T05",
    "ST-T06",
    "ST-T07",
    "ST-T09",
    "ST-T10",
    "ST-T13",
    "ST-T14",
    "ST-T16b",
    "ST-T22b",
    "ST-N03",
    "ST-N04",
    "ST-T25",
    "ST-T23"
   ]
  },
  "standard-docs": {
   "note": "The standard and this specification mention banned forms on purpose (word lists, retired symbols, ASCII examples). The rules that only detect such mentions are off; every other rule stays on.",
   "disable": [
    "ST-T01",
    "ST-T02",
    "ST-T03",
    "ST-T08",
    "ST-T10",
    "ST-T11",
    "ST-T12",
    "ST-T16a",
    "ST-T16b",
    "ST-T19",
    "ST-T20",
    "ST-T29",
    "ST-T32",
    "ST-T09",
    "ST-T14",
    "ST-T13",
    "ST-T05",
    "ST-T06",
    "ST-T07",
    "ST-T22b",
    "ST-N01",
    "ST-N01b",
    "ST-N02",
    "ST-N03",
    "ST-N04",
    "ST-N10",
    "ST-L05",
    "ST-L06a",
    "ST-L06b",
    "ST-L07",
    "ST-L08",
    "ST-L09",
    "ST-L10",
    "ST-L12",
    "ST-L13"
   ]
  },
  "glyph-guide": {
   "note": "Documents that list glyphs and macros on purpose (docs/NOTATION.md, papers/suite/common/notation.md).",
   "disable": [
    "ST-T29",
    "ST-T11",
    "ST-T03",
    "ST-T12",
    "ST-N01",
    "ST-N01b",
    "ST-N02",
    "ST-N03",
    "ST-N10"
   ]
  }
 },
 "assign": [
  [
   "CLAIMS.md",
   "register"
  ],
  [
   "FINDINGS.md",
   "register"
  ],
  [
   "**/*_register*.md",
   "register"
  ],
  [
   "docs/NOTATION.md",
   "glyph-guide"
  ],
  [
   "papers/suite/common/notation.md",
   "glyph-guide"
  ],
  [
   "research_notes/**/37_notation_terminology_style.md",
   "standard-docs"
  ],
  [
   "research_notes/**/reconciled/STYLE_lint_spec.md",
   "standard-docs"
  ]
 ],
 "rules": [
  {
   "id": "ST-T01",
   "name": "raw-subscript-in-prose",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "(?<![\\w/\\\\.\\-])(?:[A-Za-z\\u0391-\\u03C9]|alpha|beta|gamma|delta|epsilon|theta|sigma|rho|lambda)_(?:\\{[^}\\n]{1,14}\\}|\\d{1,3}|[kDNnjmpqstlr])(?![A-Za-z0-9_])",
   "why": "A raw ASCII subscript outside code and math renders as literal underscores, or as accidental emphasis, in GitHub, in pandoc and in the PDF.",
   "fix": "Wrap the symbol in math ($r_3(N)$), or use Unicode subscript digits for a single digit (r\u2083(N)), or put it in a code span if it names a file or identifier.",
   "fp": "Identifiers and file names written without backticks and without an extension (seat_2, run_1); table cells that quote ASCII register text.",
   "tests": [
    {
     "text": "Let r_3(N) be the largest set.\n",
     "expect": 1
    },
    {
     "text": "`r_3(N)` and $r_3(N)$ and r\u2083(N).\n",
     "expect": 0
    },
    {
     "text": "see run_all and beta_ladder and lab/astra_step27/x.md\n",
     "expect": 0
    },
    {
     "text": "prize $10,000 and r_3(N) costs $5\n",
     "expect": 1
    }
   ]
  },
  {
   "id": "ST-T02",
   "name": "raw-caret-in-prose",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "(?<=[\\w\\)\\]])\\^(?=[\\w\\{\\(\\u2212\\-])",
   "why": "A raw caret outside math is not a superscript in any renderer.",
   "fix": "Use math ($2^t$), or a Unicode superscript for a single digit (m\u00b2), or a code span.",
   "fp": "Regular-expression or shell text written without backticks.",
   "tests": [
    {
     "text": "about 2^t points\n",
     "expect": 1
    },
    {
     "text": "`2^t` and $2^t$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T03",
   "name": "ascii-relation-in-prose",
   "kind": "regex",
   "scope": "prose",
   "severity": "error",
   "pattern": "(?<![<>=!\\-|])(?:<->|<=|>=|!=|->|<-|=>|~=)(?![>=\\-])",
   "why": "ASCII relations and arrows in running text break the typography and, in HTML, may be swallowed as tags.",
   "fix": "Use \u2264 \u2265 \u2260 \u2192 \u2190 \u21d2 \u2248 in prose, or $\\le$ $\\ge$ $\\ne$ $\\to$ in math. ASCII forms stay legal only in code spans, code blocks and CSV/TSV cells.",
   "fp": "Quoted program output typed without backticks; prose arrows that the author deliberately wants ASCII (rare).",
   "tests": [
    {
     "text": "if N <= 5 then a -> b\n",
     "expect": 2
    },
    {
     "text": "`N <= 5` and $N\\le5$ and a \u2192 b\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T04",
   "name": "backslash-relation-in-math",
   "kind": "regex",
   "scope": "math",
   "severity": "error",
   "pattern": "\\\\(?:<=|>=)",
   "why": "\\<= and \\>= are not LaTeX relations; they typeset a spacing command and a symbol (docs/NOTATION.md already bans them).",
   "fix": "Use \\le and \\ge.",
   "fp": "None expected.",
   "tests": [
    {
     "text": "$a \\<= b$\n",
     "expect": 1
    },
    {
     "text": "$a \\le b$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T05",
   "name": "hyphen-for-numeric-range",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "(?<![\\w.\\-/])(?!(?:19|20)\\d\\d-\\d\\d(?![\\d\\-]))\\d{1,5}-\\d{1,5}(?![\\w.\\-/])",
   "why": "A numeric range takes an en dash; the hyphen reads as a minus or as part of an identifier.",
   "fix": "Write 23\u201326 (U+2013), or \u201c23 to 26\u201d in a sentence that already uses a dash.",
   "fp": "Identifiers such as 0-1 knapsack, phone-like IDs, part numbers. ISO dates are excluded by construction.",
   "tests": [
    {
     "text": "cutoffs 23-26 hold\n",
     "expect": 1
    },
    {
     "text": "on 2026-12-01 and k-term and 23\u201326\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T06",
   "name": "hyphen-minus-as-minus-in-prose",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "(?<![\\w.\\-\\u2212\\u2013\\u2014/])-(?=\\d)|(?<![\\w\\-])(?:[a-z]|[NDKM])-\\d+(?![\\w.\\-])",
   "why": "A hyphen-minus before a numeral or after a one-letter variable in running text is a minus sign typed as a hyphen; it can break across lines and is shorter than a minus.",
   "fix": "Write \u2212 (U+2212): \u22120.5, N\u22121, or put the expression in math ($N-1$).",
   "fp": "Identifiers of the form letter-digit (Q-3, R-1, K-4) and command-line flags written without backticks.",
   "tests": [
    {
     "text": "the value -0.5 and N-1\n",
     "expect": 2
    },
    {
     "text": "a k-term set and - 5 items\n- 5 items\n",
     "expect": 0
    }
   ],
   "skip_line": "^\\s*(?:[-*+]\\s|\\|[\\s:\\-|]*\\|?\\s*$)"
  },
  {
   "id": "ST-T07",
   "name": "spaced-hyphen-as-dash",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "(?<=[\\w\\)\\]\\u2133\\u212D\\u2127\\.,;:?!\\u201D\\\"\\u2019'])[ \\t]-[ \\t](?=[\\w\\(\\[\\u201C\\\"\\u2018\\u2133\\u212D\\u2127])",
   "why": "A spaced hyphen used as a dash is a typewriter habit.",
   "fix": "Use an en dash with spaces (\u2013) or, preferred, an unspaced em dash (\u2014), or recast with a comma, colon or parentheses.",
   "fp": "Bullet markers and table separator cells (skipped by construction).",
   "tests": [
    {
     "text": "one thing - another thing\n",
     "expect": 1
    },
    {
     "text": "- an item\n|---|---|\n",
     "expect": 0
    }
   ],
   "skip_line": "^\\s*(?:[-*+]\\s|\\|[\\s:\\-|]*\\|?\\s*$)"
  },
  {
   "id": "ST-T08",
   "name": "double-hyphen-as-dash",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "(?<=\\w)-{2,3}(?=\\w)|(?<=\\S) -{2,3} (?=\\S)",
   "why": "-- and --- are LaTeX or plain-text conventions and are not converted by GitHub Markdown.",
   "fix": "Use \u2013 for ranges and \u2014 for a break in a sentence.",
   "fp": "Command-line flags (--strict) are not matched because they follow a space and precede a letter.",
   "tests": [
    {
     "text": "range 3--5 and a --- b\n",
     "expect": 2
    },
    {
     "text": "---\n\nuse --strict now\n",
     "expect": 0
    }
   ],
   "skip_line": "^\\s*\\|?[\\s:\\-|]+\\|?\\s*$"
  },
  {
   "id": "ST-T09",
   "name": "straight-double-quote",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "\"",
   "why": "Straight double quotes in prose mix with curly quotes elsewhere (see ST-T25) and cannot nest correctly.",
   "fix": "Use \u201c \u201d in prose. Keep \" in code, JSON and HTML attributes.",
   "fp": "Inch marks; quoted literal strings typed without backticks.",
   "tests": [
    {
     "text": "he said \"yes\" here\n",
     "expect": 2
    },
    {
     "text": "`\"yes\"` and \u201cyes\u201d\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T10",
   "name": "straight-apostrophe",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "(?<=[A-Za-z])'(?=[A-Za-z])",
   "why": "A straight apostrophe in a contraction or possessive is a typewriter form.",
   "fix": "Use \u2019 (U+2019). Avoid contractions in a paper.",
   "fp": "Names with a straight apostrophe in a source title (O'Bryant) that the author copied; prefer \u2019.",
   "tests": [
    {
     "text": "don't do it\n",
     "expect": 1
    },
    {
     "text": "don\u2019t\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T11",
   "name": "unicode-minus-in-code",
   "kind": "regex",
   "scope": "code",
   "severity": "warning",
   "pattern": "\\u2212",
   "why": "Code, shell and data cells must use ASCII hyphen-minus; U+2212 breaks parsers and copy-paste.",
   "fix": "Replace \u2212 by - inside code spans and blocks.",
   "fp": "A code span that quotes typeset output on purpose.",
   "tests": [
    {
     "text": "`a \u2212 b`\n",
     "expect": 1
    },
    {
     "text": "a \u2212 b prose\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T12",
   "name": "unspaced-relation-in-prose",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "(?<=[\\w\\)\\]\\u2133])[\\u2264\\u2265\\u2260\\u2248\\u224D\\u226A\\u226B\\u2208\\u2209\\u2286\\u2282\\u2192\\u21A6\\u2261\\u223C](?=[\\w\\(\\[\\u2133\\-\\u2212])",
   "why": "A Unicode relation glued to its operands is hard to read and prevents line breaking.",
   "fix": "Write k \u2265 3 with spaces, or $k\\ge3$ in math.",
   "fp": "Compact table cells where width is scarce.",
   "tests": [
    {
     "text": "for k\u22653 we have\n",
     "expect": 1
    },
    {
     "text": "for k \u2265 3 and $k\\ge3$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T13",
   "name": "ascii-times",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "(?<=\\d) [xX*] (?=\\d)",
   "why": "An ASCII x or asterisk between numbers is not a multiplication sign.",
   "fix": "Use \u00d7 (U+00D7) in prose, \\times in math.",
   "fp": "Dimensions in file names or code (masked).",
   "tests": [
    {
     "text": "a 2 x 3 grid\n",
     "expect": 1
    },
    {
     "text": "a 2 \u00d7 3 grid\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T14",
   "name": "unspaced-large-integer",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "(?<![\\w.,#/$\\-\\u2212])\\d{5,}(?![\\w,]|\\.\\d)",
   "why": "A five-digit or longer integer without separators is hard to read.",
   "fix": "Use a comma in running prose and tables (10,000), or a thin space in LaTeX ($10\\,000$ or \\num{10000}); raw digits stay in code.",
   "fp": "Identifiers (arXiv numbers, seeds, hashes of digits only, DOIs) typed without backticks.",
   "tests": [
    {
     "text": "a prize of 10000 dollars\n",
     "expect": 1
    },
    {
     "text": "10,000 and 2026 and arXiv 2603.27045\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T15",
   "name": "bare-function-name-in-math",
   "kind": "regex",
   "scope": "math",
   "severity": "error",
   "pattern": "(?<![\\\\A-Za-z{])(?:log|ln|exp|sin|cos|tan|max|min|sup|inf|lim|gcd|lcm|deg|det|dim|arg)(?![A-Za-z])",
   "why": "log, exp, max and similar words typed bare inside math are italic variable products (l\u00b7o\u00b7g) with wrong spacing.",
   "fix": "Use \\log, \\exp, \\max, \\min, \\sup, \\inf, \\lim, \\gcd, or \\operatorname{lcm} in math.",
   "fp": "Words inside \\text{}, \\mathrm{} or \\operatorname{} braces are not matched; a variable named in or max is not expected.",
   "tests": [
    {
     "text": "$log N$ and $\\max_k x$\n",
     "expect": 1
    },
    {
     "text": "$\\log N$ and $\\operatorname{lcm}(a,b)$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T16a",
   "name": "natural-log-spelled-ln-in-math",
   "kind": "regex",
   "scope": "math",
   "severity": "warning",
   "pattern": "\\\\ln(?![A-Za-z])|\\\\log_e\\b",
   "why": "This repository\u2019s log is the natural logarithm (docs/NOTATION.md); a second symbol for the same function invites mismatched constants.",
   "fix": "Write \\log, and say once that log is natural. Write \\log_2 when base 2 is meant.",
   "fp": "Quotations of sources that use ln.",
   "tests": [
    {
     "text": "$\\ln N$\n",
     "expect": 1
    },
    {
     "text": "$\\log N$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T16b",
   "name": "natural-log-spelled-ln-in-prose",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\bln\\b",
   "why": "As ST-T16a, in running text and in formulas typed without math.",
   "fix": "Write log (natural) and keep ln only in a quotation.",
   "fp": "A Latin or French word spelled ln is not expected.",
   "tests": [
    {
     "text": "so 2\u221aln(250/73)\n",
     "expect": 1
    },
    {
     "text": "so 2\u221alog(250/73) and `ln`\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T17",
   "name": "le-leq-leqslant-mix",
   "kind": "mix",
   "scope": "math",
   "severity": "info",
   "variants": {
    "le": "\\\\(?:le|ge)(?![A-Za-z])",
    "leq": "\\\\(?:leq|geq)(?![A-Za-z])",
    "leqslant": "\\\\(?:leqslant|geqslant)(?![A-Za-z])"
   },
   "canonical": [
    "le"
   ],
   "why": "Mixed spellings of the same relation hinder search and diffs; the repository convention is \\le and \\ge (docs/NOTATION.md).",
   "fix": "Use \\le and \\ge everywhere in math.",
   "fp": "Imported LaTeX that must stay verbatim.",
   "tests": [
    {
     "text": "$a\\le b$ and $c\\leq d$\n",
     "expect": 1
    },
    {
     "text": "$a\\le b$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T18",
   "name": "unicode-subscript-and-latex-subscript-in-one-paragraph",
   "kind": "para_mix",
   "severity": "info",
   "scope_a": "prose",
   "pattern_a": "[A-Za-z\\u03B1-\\u03C9][\\u2080-\\u2089\\u2090-\\u209C]",
   "scope_b": "math",
   "pattern_b": "[A-Za-z\\}]_[\\{\\dA-Za-z]",
   "why": "docs/NOTATION.md: do not mix r\u2083 and $r_3$ inside one paragraph; the two glyph sets differ in size, baseline and font.",
   "fix": "Choose one form per paragraph. Prefer math for any symbol that has an argument or a second index.",
   "fp": "A paragraph that quotes a table cell in Unicode next to a displayed formula.",
   "tests": [
    {
     "text": "We have r\u2083(N) and $f_{k,D}(n)$ here.\n",
     "expect": 1
    },
    {
     "text": "We have r\u2083(N) only.\n",
     "expect": 0
    },
    {
     "text": "We have $r_3(N)$ only.\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T19",
   "name": "mathbb-without-braces",
   "kind": "regex",
   "scope": "math",
   "severity": "info",
   "pattern": "\\\\mathbb [A-Z]",
   "why": "\\mathbb Z relies on a space; \\mathbb{Z} survives macro expansion and conversion tools.",
   "fix": "Write \\mathbb{Z}, \\mathbb{N}, \\mathbb{R}, \\mathbb{F}_p, or define \\ZZ in the macro set.",
   "fp": "None.",
   "tests": [
    {
     "text": "$\\mathbb Z/n\\mathbb Z$\n",
     "expect": 2
    },
    {
     "text": "$\\mathbb{Z}/n\\mathbb{Z}$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T20",
   "name": "ambiguous-log-power",
   "kind": "regex",
   "scope": "math",
   "severity": "info",
   "pattern": "\\\\log\\s*\\([^)]{1,12}\\)\\s*\\^",
   "why": "\\log(N)^{1/6} can be read as \\log(N^{1/6}); the printed abstract of arXiv:2603.27045 uses this form and differs from its Theorem 1.4.",
   "fix": "Write (\\log N)^{1/6} and (\\log\\log N)^{-1/6} with explicit outer parentheses.",
   "fp": "A genuine log of a power, e.g. \\log(N)^2 meaning \\log(N^2), is not expected.",
   "tests": [
    {
     "text": "$\\exp(-c\\log(N)^{1/6})$\n",
     "expect": 1
    },
    {
     "text": "$\\exp(-c(\\log N)^{1/6})$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T21",
   "name": "hyphenated-joint-author-compound",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\b(?:Erd\u0151s|Erdos|Tur\u00e1n|Turan|Szemer\u00e9di|Szemeredi|Roth|Behrend|Elkin|Salem|Spencer|Kelley|Meka|Bloom|Sisask|Leng|Sah|Sawhney|Green|Tao|Elsholtz|Hunter|Proske|Sauermann|Raff|Zeilberger|Sherali|Adams|Lasserre|Croot|Csajb\u00f3k|Nagy|Raghavan|Gowers|Sanders|Rankin|Wolf|Ruzsa|S\u00e1rk\u00f6zy|Bourgain|Peluse|Hales|Jewett|Furstenberg|Katznelson|Fekete|Heath|Kelley|Lov\u00e1sz)-(?:Erd\u0151s|Erdos|Tur\u00e1n|Turan|Szemer\u00e9di|Szemeredi|Roth|Behrend|Elkin|Salem|Spencer|Kelley|Meka|Bloom|Sisask|Leng|Sah|Sawhney|Green|Tao|Elsholtz|Hunter|Proske|Sauermann|Raff|Zeilberger|Sherali|Adams|Lasserre|Croot|Csajb\u00f3k|Nagy|Raghavan|Gowers|Sanders|Rankin|Wolf|Ruzsa|S\u00e1rk\u00f6zy|Bourgain|Peluse|Hales|Jewett|Furstenberg|Katznelson|Fekete|Kelley|Lov\u00e1sz)\\b",
   "why": "Joint-author and two-person compounds take an en dash (Kelley\u2013Meka), a hyphen is for a single hyphenated surname (Heath-Brown).",
   "fix": "Replace the hyphen by U+2013.",
   "fp": "Maker-Breaker style game names; a surname that is itself hyphenated.",
   "tests": [
    {
     "text": "the Kelley-Meka bound\n",
     "expect": 1
    },
    {
     "text": "Kelley\u2013Meka and Heath-Brown\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T22",
   "name": "dots-mix",
   "kind": "mix",
   "scope": "math",
   "severity": "info",
   "variants": {
    "dots": "\\\\dots\\b",
    "ldots": "\\\\ldots\\b",
    "cdots": "\\\\cdots\\b"
   },
   "canonical": [
    "dots"
   ],
   "why": "amsmath chooses the correct vertical position for \\dots from context; \\ldots and \\cdots hard-code it.",
   "fix": "Write \\dots.",
   "fp": "\\cdots is legitimate for a centered operator run when \\dots would guess wrongly.",
   "tests": [
    {
     "text": "$a,\\dots,b$ and $c,\\ldots,d$\n",
     "expect": 1
    },
    {
     "text": "$a,\\dots,b$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T22b",
   "name": "three-ascii-dots-in-prose",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "(?<![.\\w])\\.\\.\\.(?![.\\w])|(?<=\\w)\\.\\.\\.(?=\\s)",
   "why": "Three ASCII dots are not an ellipsis character.",
   "fix": "Use \u2026 (U+2026) in prose.",
   "fp": "Ranges written 1..D are not matched.",
   "tests": [
    {
     "text": "wait... what\n",
     "expect": 1
    },
    {
     "text": "wait\u2026 and 1..D\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T23",
   "name": "dash-style-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "info",
   "variants": {
    "unspaced_em": "(?<=\\S)\\u2014(?=\\S)",
    "spaced_em": " \\u2014 ",
    "spaced_en": " \\u2013 ",
    "spaced_hyphen": "(?<=\\S) - (?=\\S)"
   },
   "canonical": [
    "unspaced_em"
   ],
   "why": "Two or three dash styles in one document read as inconsistent; spaced em dashes are also the commonest stylistic tell of machine drafting.",
   "fix": "Use the unspaced em dash for a break (sparingly) and the en dash, unspaced, for ranges and for joint authors.",
   "fp": "Quoted sources.",
   "tests": [
    {
     "text": "a \u2014 b and c\u2014d\n",
     "expect": 1
    },
    {
     "text": "a\u2014b and c\u2014d\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T24",
   "name": "date-format-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "info",
   "variants": {
    "iso": "\\b\\d{4}-\\d{2}-\\d{2}\\b",
    "dmy": "\\b\\d{1,2} (?:January|February|March|April|May|June|July|August|September|October|November|December) \\d{4}\\b",
    "mdy": "\\b(?:January|February|March|April|May|June|July|August|September|October|November|December) \\d{1,2}, \\d{4}\\b",
    "abbr": "\\b\\d{1,2} (?:Jan|Feb|Mar|Apr|Jun|Jul|Aug|Sep|Sept|Oct|Nov|Dec)\\.? \\d{4}\\b"
   },
   "canonical": [
    "iso",
    "dmy"
   ],
   "why": "Month-day-year and abbreviated forms are ambiguous across locales.",
   "fix": "ISO 8601 (2026-12-01) in tables, registers, file names and metadata; 1 December 2026 in running prose; name the time zone (PT or UTC) once per document.",
   "fp": "Quoted dates.",
   "tests": [
    {
     "text": "on 2026-12-01 and 1 December 2026\n",
     "expect": 0
    },
    {
     "text": "on December 1, 2026 and 2026-12-01\n",
     "expect": 1
    }
   ]
  },
  {
   "id": "ST-T25",
   "name": "quote-style-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "info",
   "variants": {
    "curly_double": "[\\u201C\\u201D]",
    "straight_double": "\"",
    "curly_apos": "[\\u2018\\u2019]",
    "straight_apos": "(?<=[A-Za-z])'(?=[A-Za-z])"
   },
   "canonical": [
    "curly_double",
    "curly_apos"
   ],
   "why": "Straight and curly quotes in the same document show up as two different glyph shapes.",
   "fix": "Use curly quotes in prose throughout.",
   "fp": "Code and JSON, which are masked.",
   "tests": [
    {
     "text": "\u201ca\u201d and \"b\"\n",
     "expect": 1
    },
    {
     "text": "\u201ca\u201d and \u201cb\u201d\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T26",
   "name": "invisible-or-bidi-character",
   "kind": "regex",
   "scope": "raw",
   "severity": "warning",
   "pattern": "[\\u200B-\\u200D\\u2060\\uFEFF\\u202A-\\u202E\\u2066-\\u2069]",
   "why": "Zero-width characters, BOMs inside a file and bidirectional controls are invisible and survive copy-paste into LaTeX and code.",
   "fix": "Delete them. Keep one BOM only at byte 0 if a tool needs it (the repository does not).",
   "fp": "None.",
   "tests": [
    {
     "text": "a\u200bb\n",
     "expect": 1
    },
    {
     "text": "ab\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T27",
   "name": "replacement-character",
   "kind": "regex",
   "scope": "raw",
   "severity": "error",
   "pattern": "\\uFFFD",
   "why": "U+FFFD is the product of a failed decode: some text was lost.",
   "fix": "Recover the original text from the source or from git history.",
   "fp": "None.",
   "tests": [
    {
     "text": "a\ufffdb\n",
     "expect": 1
    },
    {
     "text": "ab\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T28",
   "name": "special-space-character",
   "kind": "regex",
   "scope": "raw",
   "severity": "info",
   "pattern": "[\\u00A0\\u2007\\u2009\\u202F]",
   "why": "No-break and thin spaces are legitimate but invisible in Markdown source; they should be deliberate.",
   "fix": "Use them only before units, in \u00a7 5 and in k \u2265 3 where a break is harmful; in LaTeX use ~ and \\,.",
   "fp": "Deliberate no-break spaces.",
   "tests": [
    {
     "text": "a\u00a0b\n",
     "expect": 1
    },
    {
     "text": "a b\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T30",
   "name": "thousands-comma-inside-math",
   "kind": "regex",
   "scope": "math",
   "severity": "info",
   "pattern": "(?<![\\d{},.])\\d{1,3},\\d{3}(?!\\d)",
   "why": "Inside math mode a comma is punctuation and gets a following space: $10,000$ prints as 10, 000.",
   "fix": "Write 10{,}000 in math, or move the number out of math (10,000).",
   "fp": "A list of two numbers such as (3,100) written without braces.",
   "tests": [
    {
     "text": "$N=10,000$\n",
     "expect": 1
    },
    {
     "text": "$N=10{,}000$ and $f_{3,100}$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T31",
   "name": "project-macro-in-markdown",
   "kind": "regex",
   "scope": "math",
   "severity": "error",
   "pattern": "\\\\(?:rk|dens|defect|bdens|fkD|intN|ZZ|NN|RR|FF|eps|AP)(?![A-Za-z])",
   "why": "GitHub\u2019s MathJax cannot expand project macros; they exist only in the PDF build preamble.",
   "fix": "In Markdown sources write plain LaTeX (r_k(N), \\mathbb{Z}, \\varepsilon).",
   "fp": "A fenced LaTeX example that documents the macros (code, not math).",
   "tests": [
    {
     "text": "$\\rk{N}$ and $\\ZZ$\n",
     "expect": 2
    },
    {
     "text": "$r_k(N)$ and $\\mathbb{Z}$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T32",
   "name": "unicode-symbol-inside-math",
   "kind": "regex",
   "scope": "math",
   "severity": "warning",
   "pattern": "[\u2264\u2265\u2260\u2248\u2192\u2190\u2212\u00d7\u00b7\u2026\u03b2\u03b1\u03b4\u03b8\u03c3\u03c0\u221e\u2211\u221a]",
   "why": "Unicode operators and Greek letters inside $\u2026$ render in a text font, are not spaced as relations, and are not found by TeX-aware tools (the repository\u2019s papers/suite/tools/lint_text.py already enforces this).",
   "fix": "Write \\le, \\ge, \\ne, \\approx, \\to, -, \\times, \\cdot, \\dots, \\beta, \\alpha, \\delta, \\theta, \\sigma, \\pi, \\infty, \\sum, \\sqrt inside math.",
   "fp": "A Unicode glyph inside \\text{} of an MathJax-only page; none expected.",
   "tests": [
    {
     "text": "$k \u2265 3$ and $x\u2212y$\n",
     "expect": 2
    },
    {
     "text": "$k \\ge 3$ and $x-y$ and k \u2265 3\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T33",
   "name": "double-question-mark",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\?\\?",
   "why": "A doubled question mark in prose usually marks a lost character (an encoding failure) or an unfinished sentence (scripts/lint_math_prose.py already reports it).",
   "fix": "Recover the lost character from the source, or finish the sentence.",
   "fp": "Quoted text that contains the sequence.",
   "tests": [
    {
     "text": "the value is ?? here\n",
     "expect": 1
    },
    {
     "text": "Is it open?\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-T34",
   "name": "repeated-word",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\b(the|a|an|of|to|in|is|and|for)\\s+\\1\\b",
   "why": "A repeated function word (\u201cthe the\u201d) is a copy-edit slip (papers/suite/tools/lint_text.py already reports it).",
   "fix": "Delete one of the two.",
   "fp": "A deliberate repetition in a quotation.",
   "tests": [
    {
     "text": "Report the the result\n",
     "expect": 1
    },
    {
     "text": "Report the result in a table\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-N01",
   "name": "extremal-function-lowercase-argument",
   "kind": "regex",
   "scope": "math",
   "severity": "info",
   "pattern": "\\br_\\{?(?:[3-9]|k|j)\\}?\\((?:n|m|x)\\)",
   "why": "The extremal function of Erd\u0151s #142 takes the interval length N. A lowercase argument is legitimate only after the text says that n is a generic length (word length, in the bounded-difference model).",
   "fix": "Write r_k(N) for the problem; write r_k(n) only inside a statement that begins \u201cfor every length n\u201d.",
   "fp": "Sandwich statements r_3(n)/(n+D) that deliberately range over lengths; f_{k,D}(n) (not matched) is correct.",
   "tests": [
    {
     "text": "$r_3(n)$\n",
     "expect": 1
    },
    {
     "text": "$r_3(N)$ and $f_{3,D}(n)$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-N01b",
   "name": "extremal-function-lowercase-argument-unicode",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "\\br[\\u2083-\\u2089\\u2096]\\((?:n|m|x)\\)",
   "why": "As ST-N01 for the Unicode-subscript form.",
   "fix": "As ST-N01.",
   "fp": "As ST-N01.",
   "tests": [
    {
     "text": "r\u2083(n) here\n",
     "expect": 1
    },
    {
     "text": "r\u2083(N) here\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-N02",
   "name": "legacy-psd-lift-G-of-N",
   "kind": "regex",
   "scope": "math",
   "severity": "warning",
   "pattern": "(?<![A-Za-z_\\\\{])G\\(N\\)",
   "why": "G(N) was the pre-0.5.0 name of the first PSD lift; G_k(N) is the defect log(N/r_k(N)). Leaving G(N) in a text creates a collision.",
   "fix": "Write SA_1^+(N) for the PSD lift and G_k(N) for the defect.",
   "fp": "Historic quotations of v0.4.x text.",
   "tests": [
    {
     "text": "$G(N)$\n",
     "expect": 1
    },
    {
     "text": "$G_k(N)$ and $\\mathrm{SA}_1^{+}(N)$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-N03",
   "name": "bracket-argument-of-beta",
   "kind": "regex",
   "scope": "raw",
   "severity": "info",
   "pattern": "(?:\\\\beta_\\{?[0-9kK]\\}?|\\u03B2[\\u2080-\\u2089_{}0-9k]*|\\bbeta_[0-9k])\\(\\[",
   "why": "beta_k([D]) uses [D] for the SET {1,...,D} of constrained steps, but [N] elsewhere is the ground set of positions. Two roles for one bracket.",
   "fix": "Write beta_k(D) for the cutoff D. Reserve beta_k(S) with S a set of constrained steps for non-initial-segment sets such as [19] \u222a {27}.",
   "fp": "Register cells in BOUND_ZOO.csv and CLAIMS.md, where ASCII is the storage form.",
   "tests": [
    {
     "text": "$\\beta_3([27])$ and \u03b2\u2083([D])\n",
     "expect": 2
    },
    {
     "text": "$\\beta_3(27)$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-N10",
   "name": "H3-name-collision",
   "kind": "regex",
   "scope": "math",
   "severity": "info",
   "pattern": "\\bH_\\{?3\\}?(?![A-Za-z0-9])",
   "why": "H_3(N) (3-uniform hypergraph of 3-APs in [N]) and H_m (Heisenberg group of order m^3) coincide at the symbol H_3.",
   "fix": "Rename the hypergraph \\mathcal{H}_3(N) or \\mathscr{H}_3(N) and keep H_m for the group (or write \\mathrm{Heis}_m).",
   "fp": "A text that uses only one of the two meanings.",
   "tests": [
    {
     "text": "$H_3(N)$\n",
     "expect": 1
    },
    {
     "text": "$\\mathcal{H}_3(N)$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-L01",
   "name": "nontrivial-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "warning",
   "variants": {
    "nontrivial": "\\bnontrivial(?:ly)?\\b",
    "non-trivial": "\\bnon-trivial(?:ly)?\\b",
    "nonconstant": "\\bnon-?constant\\b",
    "nondegenerate": "\\bnon-?degenerate\\b"
   },
   "canonical": [
    "nontrivial"
   ],
   "why": "The sources split (Kelley\u2013Meka, Bloom\u2013Sisask, Mathlib: non-trivial; Green, Raghavan: nontrivial). One repository needs one spelling, and one definition: d \u2260 0.",
   "fix": "Write nontrivial (AMS closed form). Define once: a k-AP a, a+d, \u2026, a+(k\u22121)d is nontrivial if d \u2260 0, equivalently if its k terms are distinct; in [N] take d \u2265 1.",
   "fp": "Quotations.",
   "tests": [
    {
     "text": "a nontrivial and a non-trivial one\n",
     "expect": 1
    },
    {
     "text": "a nontrivial one\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-L02",
   "name": "k-AP-phrase-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "warning",
   "variants": {
    "k-term arithmetic progression": "\\b(?:[a-z]|\\d+)-term arithmetic progressions?\\b",
    "k-AP": "\\b(?:k|\\d+)-APs?\\b",
    "k-term AP": "\\b(?:[a-z]|\\d+)-term APs?\\b",
    "spelled": "\\b(?:three|four|five|six|seven)-term (?:arithmetic )?progressions?\\b",
    "AP of length": "\\b(?:arithmetic progressions?|APs?) of length\\b",
    "k-element": "\\b(?:[a-z]|\\d+)-element (?:AP|arithmetic progression)",
    "k-length": "\\b[a-z]-length (?:AP|arithmetic progression|progression)"
   },
   "canonical": [
    "k-term arithmetic progression",
    "k-AP",
    "spelled"
   ],
   "why": "The object is one thing; the phrase should be one of two: the full phrase at first use and the abbreviation after it is defined.",
   "fix": "Define \u201ck-term arithmetic progression (k-AP)\u201d once. Use \u201ck-AP\u201d afterwards. Write three-term only in prose for k = 3.",
   "fp": "Mathlib/formal-conjectures names (IsAPOfLength) quoted in prose.",
   "tests": [
    {
     "text": "a k-term arithmetic progression and a k-element AP\n",
     "expect": 1
    },
    {
     "text": "a k-AP and a 3-AP\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-L03",
   "name": "AP-free-naming-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "info",
   "variants": {
    "AP-free": "\\b(?:[a-z]-|\\d-)?AP-free\\b",
    "progression-free": "\\bprogression-free\\b",
    "3AP-free": "\\b3AP-free\\b",
    "AP free": "\\bAP free\\b",
    "Salem-Spencer (hyphen)": "\\bSalem-Spencer\\b",
    "Salem\u2013Spencer": "\\bSalem\\u2013Spencer\\b",
    "cap set": "\\bcap sets?\\b"
   },
   "canonical": [
    "AP-free",
    "progression-free",
    "Salem\u2013Spencer"
   ],
   "why": "Names for the same property proliferate: AP-free, progression-free, 3AP-free (Mathlib), cap set (a F_3^n term).",
   "fix": "k-AP-free as the canonical adjective; progression-free when k is fixed by context; Salem\u2013Spencer set for a 3-AP-free subset of the integers; cap set only for F_3^n.",
   "fp": "Mathlib identifier ThreeAPFree in code (masked).",
   "tests": [
    {
     "text": "AP-free and progression-free and Salem-Spencer\n",
     "expect": 1
    },
    {
     "text": "AP-free and progression-free\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-L04",
   "name": "problem-name-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "info",
   "variants": {
    "Erd\u0151s Problem #142": "Erd[\\u0151o]s Problem \\\\?#142",
    "Erd\u0151s #142": "Erd[\\u0151o]s \\\\?#142",
    "Erd\u0151s problem 142": "Erd[\\u0151o]s [Pp]roblem(?: number)? 142\\b",
    "Problem 142": "\\b[Pp]roblem 142\\b"
   },
   "canonical": [
    "Erd\u0151s Problem #142",
    "Erd\u0151s #142"
   ],
   "why": "The problem has an established name; the repository uses two short forms.",
   "fix": "Erd\u0151s Problem #142 at first use, Erd\u0151s #142 afterwards, never Problem 142 or Erdos 142 in prose.",
   "fp": "Titles quoted from other sources.",
   "tests": [
    {
     "text": "Erd\u0151s Problem #142 and Erd\u0151s problem 142\n",
     "expect": 1
    },
    {
     "text": "Erd\u0151s Problem #142 and Erd\u0151s #142\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-L05",
   "name": "name-without-diacritic",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\b(?:Erdos|Erd\\u00F6s|Erd\\u00F5s|Erd\\u00F4s|Erdoes|Szemeredi|Szemer\\u00E8di|Turan|Tur\\u00E0n|Sarkozy|Csajbok|Kiral|Lovasz)\\b",
   "why": "Misspelled or de-accented names appear in the PDFs and defeat searches. Erd\u0151s has an o with double acute (U+0151), not \u00f6, \u00f5 or \u00f4.",
   "fix": "Erd\u0151s, Szemer\u00e9di, Tur\u00e1n, S\u00e1rk\u00f6zy, Csajb\u00f3k, K\u0131ral (dotless i), Lov\u00e1sz. ASCII spellings stay legal only in URLs, file names, BibTeX keys and erdosproblems.com.",
   "fp": "A person who actually writes the name without diacritic.",
   "tests": [
    {
     "text": "Erdos and Szemeredi\n",
     "expect": 2
    },
    {
     "text": "Erd\u0151s and Szemer\u00e9di and `Erdos`\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-L06a",
   "name": "banned-hype-word",
   "kind": "regex",
   "scope": "prose",
   "severity": "error",
   "pattern": "\\b(?:breakthroughs?|groundbreaking|ground-breaking|revolutionary|game-chang(?:er|ing)|bleeding[- ]edge|world[- ]class|SOTA|\\w*maxx\\w*|maxxing)\\b",
   "why": "AGENTS and the repository rules ban hype; a status claim must be a status, not an adjective.",
   "fix": "Replace by the checkable fact: \u201cimproves the exponent from 1/9 to 1/6 (preprint)\u201d.",
   "fp": "A quotation (Green\u2019s 2024 update on Kelley\u2013Meka uses the word) that is clearly attributed.",
   "tests": [
    {
     "text": "a breakthrough result\n",
     "expect": 1
    },
    {
     "text": "a result of Kelley and Meka\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-L06b",
   "name": "discouraged-intensifier",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\b(?:cutting[- ]edge|state[- ]of[- ]the[- ]art|unprecedented|unparalleled|spectacular|stunning|astonishing|remarkabl[ey]|extraordinar(?:y|ily))\\b",
   "why": "These are promotional claims of rank rather than facts.",
   "fix": "State the date and the quantity: \u201cas of 2026-11-30, the best published upper bound is \u2026\u201d.",
   "fp": "Attributed quotations.",
   "tests": [
    {
     "text": "a cutting-edge idea\n",
     "expect": 1
    },
    {
     "text": "an idea\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-L07",
   "name": "claims-to-solve-142",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\b(?:solv(?:es|ed|ing)|prov(?:es|ed|ing)|resolv(?:es|ed|ing)|settl(?:es|ed|ing)|crack(?:s|ed|ing)|disprov(?:es|ed|ing))\\b[^.\\n]{0,70}?(?:#|[Pp]roblem )\\\\?#?142\\b",
   "why": "Erd\u0151s #142 is open; no text may say that anything solves, proves, resolves or settles it.",
   "fix": "Rewrite as a statement about what is proved: \u201cThis bound does not solve Erd\u0151s #142; it narrows the exponent window.\u201d",
   "fp": "Negated sentences are skipped by the line filter; a sentence about another problem number is not matched.",
   "tests": [
    {
     "text": "This solves Erd\u0151s Problem #142.\n",
     "expect": 1
    },
    {
     "text": "Nothing here solves Erd\u0151s #142.\n",
     "expect": 0
    }
   ],
   "skip_if_line": "(?i)\\b(?:not|no|nothing|neither|never|n.t|without|cannot|does not|do not|did not|myth|false|nonsense|misreading)\\b"
  },
  {
   "id": "ST-L08",
   "name": "novelty-claim-without-prior-art",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\b(?:novel|first[- ]ever|world[- ]record|new to the literature|previously unknown)\\b|(?<!\\w)1/1(?!\\d)",
   "why": "docs/NOVELTY_GATE.md: a row that says new, novel, first or record must cite prior art or say priority: unverified.",
   "fix": "Add the search log or write \u201cpriority unverified\u201d; prefer \u201cnew as far as we can tell (search log: \u2026)\u201d.",
   "fp": "A line that already cites OEIS, an arXiv number or RZ 2009 is skipped.",
   "tests": [
    {
     "text": "a novel construction\n",
     "expect": 1
    },
    {
     "text": "a novel construction (arXiv 2406.12290)\n",
     "expect": 0
    }
   ],
   "ignorecase": true,
   "skip_if_line": "(?i)prior art|priority:? unverified|as far as we can tell|OEIS|A\\d{6}|arXiv|RZ 2009"
  },
  {
   "id": "ST-L09",
   "name": "verified-without-agent",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "(?<!formally )(?<!independently )(?<!machine-)(?<!kernel-)\\bverif(?:ied|ies)\\b(?!\\s*\\(|\\s+(?:by|with|in|against|through|using|via|on|for|at|from|as|that|independently|numerically|exactly|formally|inside|checker|replay)\\b)",
   "why": "\u201cVerified\u201d without an agent does not say what was checked (a kernel, a certificate checker, a replay, a human).",
   "fix": "Say \u201ckernel-checked (Lean 4.35)\u201d, \u201ccertificate-checked by two independent programs\u201d, \u201creplayed by \u2026\u201d, or \u201ccomputed\u201d.",
   "fp": "The label word `verified` in the nine-label vocabulary of AGENTS.md when it stands alone in a table cell (skipped).",
   "tests": [
    {
     "text": "The bound is verified.\n",
     "expect": 1
    },
    {
     "text": "verified by two programs and a formally verified checker\n",
     "expect": 0
    },
    {
     "text": "verified (read) in the table\n",
     "expect": 0
    }
   ],
   "ignorecase": true,
   "skip_if_line": "\\|\\s*verified\\s*\\|"
  },
  {
   "id": "ST-L10",
   "name": "filler-or-hedge",
   "kind": "regex",
   "scope": "prose",
   "severity": "info",
   "pattern": "\\b(?:very|really|quite|essentially|basically|simply|obviously|clearly|of course|needless to say|it is worth noting|it should be noted|importantly|interestingly|in order to|crucial|crucially|delve|seamless(?:ly)?|leverag(?:e|es|ed|ing))\\b",
   "why": "Padding and intensifiers, a standard mark of machine-drafted text; they carry no claim.",
   "fix": "Delete, or replace by the fact that earned the adverb.",
   "fp": "\u201cClearly\u201d inside a quoted source; \u201cin order to\u201d before a long infinitive is sometimes needed.",
   "tests": [
    {
     "text": "This is clearly very simple.\n",
     "expect": 2
    },
    {
     "text": "This follows from Lemma 2.\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-L12",
   "name": "ambiguous-allowable-differences",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\b(?:allow(?:able|ed)|permitted|admissible) (?:common )?(?:differences|steps)\\b",
   "why": "In the bounded-difference model the differences d \u2264 D are FORBIDDEN as progression steps; \u201callowable differences are restricted\u201d can be read as the opposite.",
   "fix": "Write \u201cprogressions with common difference at most D are forbidden\u201d or \u201cconstrained differences\u201d.",
   "fp": "None expected.",
   "tests": [
    {
     "text": "the allowable differences are restricted\n",
     "expect": 1
    },
    {
     "text": "the constrained differences\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-L15",
   "name": "proved-proven-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "info",
   "variants": {
    "proved": "\\bproved\\b",
    "proven": "\\bproven\\b"
   },
   "canonical": [
    "proved"
   ],
   "why": "Use proved as the past participle in mathematical prose; proven only as an attributive adjective.",
   "fix": "has been proved; a proven bound.",
   "fp": "Attributive adjective use of proven.",
   "tests": [
    {
     "text": "it was proved and it was proven\n",
     "expect": 1
    },
    {
     "text": "it was proved\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-L19",
   "name": "spelling-variety-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "warning",
   "variants": {
    "american": "\\b(?:formaliz|normaliz|renormaliz|optimiz|minimiz|maximiz|generaliz|characteriz|organiz|recogniz|analyz|neighbor|behavior|color|center|license|modeling|labeling|favor)\\w*",
    "british": "\\b(?:formalis|normalis|renormalis|optimis|minimis|maximis|generalis|characteris|organis|recognis|analys(?:e|ed|ing)\\b|neighbour|behaviour|colour|centre|licence|modelling|labelling|favour)\\w*"
   },
   "canonical": [
    "american"
   ],
   "why": "The repository mixes formalization/formalisation and license/licence.",
   "fix": "US spelling throughout (the owner works in Pacific Time): normalize, formalize, license, neighbor.",
   "fp": "Quoted British sources; the noun \u201canalyses\u201d is plural of analysis and is not matched.",
   "tests": [
    {
     "text": "formalization and formalisation\n",
     "expect": 1
    },
    {
     "text": "formalization and license\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-C01",
   "name": "claim-status-vocabulary-mix",
   "kind": "mix",
   "scope": "prose",
   "severity": "info",
   "variants": {
    "kernel-checked": "\\bkernel[- ]checked\\b",
    "Lean-checked": "\\bLean[- ]checked\\b",
    "Lean kernel": "\\bLean kernel\\b",
    "machine-checked": "\\bmachine[- ]checked\\b",
    "formally verified": "\\bformally[- ]verified\\b",
    "certificate-checked": "\\bcertificate[- ]checked\\b",
    "certified": "\\bcertified\\b",
    "computer-assisted": "\\bcomputer[- ]assisted\\b",
    "peer-reviewed": "\\bpeer[- ]reviewed\\b",
    "unrefereed": "\\bunrefereed\\b|\\bunreviewed\\b|\\bnot peer[- ]reviewed\\b"
   },
   "canonical": [
    "kernel-checked",
    "certificate-checked",
    "computer-assisted",
    "peer-reviewed"
   ],
   "why": "Eight words are in use for four or five different guarantees.",
   "fix": "proved (peer-reviewed) / preprint / kernel-checked (Lean kernel accepted the statement) / certificate-checked (independent exact-arithmetic checker) / computed / conjectured. Use \u201cformally verified\u201d only for a checker with its own formal proof, such as cake_lpr.",
   "fp": "Table cells whose header already says Label.",
   "tests": [
    {
     "text": "kernel-checked and Lean-checked\n",
     "expect": 1
    },
    {
     "text": "kernel-checked and certificate-checked\n",
     "expect": 0
    }
   ],
   "ignorecase": true
  },
  {
   "id": "ST-T29",
   "name": "math-typed-in-code-span",
   "kind": "regex",
   "scope": "code",
   "severity": "warning",
   "pattern": "[_^]\\{|[\u2264\u2265\u2211\u2208\u226a\u226b\u03b8\u03b2\u03b1\u03b5\u2192\u221a\u2260\u2248\u221e\u2308\u2309\u230a\u230b\u2282\u2286\u2229\u222a\u2113\u03c6\u03c0]",
   "why": "A code span that contains subscript braces or math glyphs is mathematics set in a monospaced font: it is not typeset, cannot wrap, and Unicode math glyphs often fall back to another font in PDF.",
   "fix": "Put the formula in math ($r_k(N)\\ge N\\exp(-C\\sqrt{\\log N})$). Keep code spans for file names, commands, identifiers and literal data.",
   "fp": "Quoted program output and Lean source with Unicode identifiers; both belong in a code span.",
   "tests": [
    {
     "text": "`r_k(N) \u2265 N`\n",
     "expect": 1
    },
    {
     "text": "`lake build` and `GrokStmt.thm5_3`\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-N04",
   "name": "iterated-log-spelled-loglog",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\bloglog\\b",
   "why": "loglog without a space reads as one word.",
   "fix": "Write log log N in prose, $\\log\\log N$ in math.",
   "fp": "Source titles.",
   "tests": [
    {
     "text": "N/loglog N\n",
     "expect": 1
    },
    {
     "text": "N/log log N and $\\log\\log N$\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-L13",
   "name": "dossier-branded-opus",
   "kind": "regex",
   "scope": "prose",
   "severity": "warning",
   "pattern": "\\bOpus (?:research )?dossier\\b",
   "why": "The owner\u2019s instruction: the dossier is a multi-AI product; it is not branded Opus. The public name is Erd\u0151s #142 Research Dossier.",
   "fix": "Write Erd\u0151s #142 Research Dossier; keep the folder name (a path) as it is.",
   "fp": "A historical reference to the lane name, which is a path and is masked.",
   "tests": [
    {
     "text": "the Opus research dossier\n",
     "expect": 1
    },
    {
     "text": "the Erd\u0151s #142 Research Dossier\n",
     "expect": 0
    }
   ]
  },
  {
   "id": "ST-P01",
   "name": "personal-identifier-in-document",
   "kind": "regex",
   "scope": "raw",
   "severity": "info",
   "pattern": "\\b\\d{4}-\\d{4}-\\d{4}-\\d{3}[\\dX]\\b|[A-Za-z0-9._%+\\-]+@[A-Za-z0-9.\\-]+\\.[A-Za-z]{2,}",
   "why": "The repository is public; ORCID numbers and e-mail addresses in documents are the owner\u2019s decision, and agents must not copy them into new text or requests.",
   "fix": "Leave as is unless the owner decides; never copy into notes, issues or web requests.",
   "fp": "Contact lines the owner placed deliberately.",
   "tests": [
    {
     "text": "orcid 0000-0000-0000-0000\n",
     "expect": 1
    },
    {
     "text": "no id here\n",
     "expect": 0
    }
   ],
   "redact": true
  }
 ]
}
```
