# Verifying the academic edition

**December 1 erratum (bug, verified).** In the former Appendix R table, the unescaped bars around the cardinality of $A$ split a Markdown cell. The HTML and printed PDF lost the score, all three ten-site success probabilities and their citations. In the former Appendix C comparison, Pandoc's GitHub Flavored Markdown reader also split a code span containing the cardinality of the automaton state set. Both sources now use mathematical delimiters. The builder checks row widths before rendering and rejects ambiguous inline-code pipes. The verifier compares the complete HTML article and plain-text export with fresh conversions of the validated Markdown. It also checks the three success probabilities in the PDF. [Restored circuit, controls and receipt](../../lab/astra_moonlab/circuit/README.md) · [Comparison source](../../CROSS_MODEL.md) · [Regression controls](../../scripts/test_academic_pack.py)

Run `python -B scripts/verify_academic_pack.py . --require-zip` from a full-history clone. An edition with a research revision reads its registers, abstract, chapters, licence and attribution from Git blobs at that revision. The report lists input paths whose contents differ in the working tree. Add `--strict-current` to fail on that drift. The verifier rejects a missing commit, a short hash, and inconsistent Markdown, index and structured revision fields. A legacy edition without a revision uses the supplied checkout. Verifying it against its original checkout preserves its historical scope.

Commit the research inputs before building. `python -B scripts/build_white_paper.py --source-ref HEAD` records the full commit, builds the ten formats, and links relative chapter citations to that revision on GitHub. Passing a different reachable revision requires the checked-out publication inputs to match it. Regenerated exports can then be committed separately. The [research abstract](ATLAS_ABSTRACT.md) is among the checked source inputs.

The verifier also compares the ten file sizes and SHA-256 prefixes printed in the index to the files themselves. It checks that the detached edition includes the reader's guide, repository licence and third-party attribution notice from the checkout. Run `python -B scripts/test_academic_pack.py` for regression cases involving edition metadata, chapter text, citation targets, index digests, archive membership, and attribution.

The structured formats preserve both registers and section text. The verifier checks chapter passages in the PDF, HTML and text exports. A successful run establishes the stated publication checks. For a mathematical claim, follow its evidence link to its proof or certificate. The five-paper series carries its own build revision. [Paper series](../../papers/suite/README.md) · [Current repository checklist](../../repo-checklist/README.md)

The HTML edition typesets TeX expressions as static MathML, and Chromium prints the same markup to PDF. The Markdown and structured exports retain the author's TeX. The HTML verifier checks each expression tree against the Markdown, including fraction denominators and subscript positions. During printing, the builder also compares the mathematical signs and external links in the PDF with those in the HTML. The publication dependencies are pinned in the hash lock. [Dependency lock](../../requirements.lock) · [Markdown math delimiters](https://facelessuser.github.io/pymdown-extensions/extensions/arithmatex/) · [MathML converter](https://pypi.org/project/latex2mathml/)

The historical five-paper series and the specialist local-density edition each have a dedicated verification command. The five-paper check reads Git objects from the build revision printed inside the series and therefore requires that revision in the clone. The specialist check reads its own edition index, manifests and eleven published formats. Run these from the repository root. [Series erratum](../../papers/suite/ERRATA-v0.4.0.md) · [Specialist edition](../../papers/local-density/INDEX.md)

```sh
python -B papers/suite/tools/verify_appendices.py --pdf
python -B papers/local-density/_source/validate_erdos142.py
```

## Historical record for edition 0.3.1

The scientific review, Tsotchke inventory and contributor record appear as Appendices Q, R and S. To verify the release, use the committed Git revision and its manifests. Local copies of the November 30 checklist and the repository's audit-checks.tsv matched SHA-256 90f402c3206aec03a2cc32a98af265a8379b07f53316d84432e7e2d28d722677. The checklist comprises 45 repository criteria and 45 verification criteria.

| Check | Scope |
|---|---|
| Repository standard v1.2.0 on a main checkout | 66 pass, two partial, one fail, 21 inapplicable. The structure score is 98.6%, completion 95.7%, and core completion 93.3%. The A24 pattern match is documented in finding MC23. A credential-shaped substring occurs inside an embedded PNG and is quoted by the research register. B24 and B28 are declared partial. |
| Mathematical inputs | The cutoff proofs distinguish rational upper bounds, explicit periodic witnesses and ranges where equality has been established. The interval Lean theorem lists its two bounded computational premises explicitly. |
| Paper formats | The verifier compares findings to CSV and both registers to JSON, YAML, XML and XLSX. It validates XML against its schema, reconstructs workbook text and probes HTML, PDF and TXT. It also compares the three complete scientific source chapters to the paper and checks ZIP entries and inner hashes. |
| Historical evidence | The contributor appendix pins the scope of the test, SAT and Lean replays. A hash check and a fresh satisfiability-proof replay are counted separately. |

From the repository root run the following. The paper verifier uses PyYAML, pypdf and lxml. The mathematical certificate replays below need only Python's standard library. The standalone Lean file uses Lean 4.35.0.

```sh
python -B scripts/verify_academic_pack.py . --require-zip
python -B lab/atlas_review_20261130/verify_cutoff28_bits.py
python -B lab/atlas_review_20261130/verify_witnesses.py
python -B lab/atlas_review_20261130/verify_sa_blocks.py .
python -B lab/atlas_review_20261130/verify_cover22_26.py
lean +leanprover/lean4:v4.35.0 lab/atlas_review_20261130/StrictPrefix28.lean
```

[Academic publication](../../white-paper/INDEX.md) · [Repository audit](../BUILD_STANDARD_COMPLIANCE.md) · [Machine verification](../../scripts/verify_academic_pack.py)
## Five-volume verification benchmark

On Windows with Python 3.12.10, five alternating before-and-after pairs used the same five volumes from release `0fe7b432`. The 61 cited entries resolve to 50 distinct Git blobs totalling 2,144,742 bytes. Each successful run produced the same output. Times below are wall-clock medians for the verification command.

| Workload | Per-entry Git invocation | Batched Git reader | Speedup |
|---|---:|---:|---:|
| Markdown, source declarations and Git blobs | 2.531 s | 0.238 s | 10.64× |
| Same inputs plus PDF verification | 3.582 s | 0.593 s | 6.04× |

The PDF verifier checks each printed path together with its digest. Substituting the archived eight-page navigator for the current eight-page navigator used to pass the check. The revised verifier rejects it on its source revision. A separate negative control exchanges two path–digest associations. [Verifier](../../papers/suite/tools/verify_appendices.py) · [Regression tests](../../lab/tests/test_paper_appendices.py)
