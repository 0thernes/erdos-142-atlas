# Architecture of the Erdős #142 atlas

The atlas connects a mathematical statement to its hypotheses, input data, verifier and publication. Two parameters that look similar lead to different problems. The unrestricted interval maximum permits every positive difference. A cutoff calculation permits only a specified family of differences. A periodic witness supplies a lower bound for the latter and needs a separate argument for any upper bound. [Mathematical notation](NOTATION.md) · [Formal statements](../FORMALIZATION.md) · [System design diagrams](SYSTEM_DESIGN.md)

## From evidence to a published claim

```mermaid
flowchart TD
    inputs["Periodic words, graph certificates, finite witnesses"] --> replay["Exact computational checks"]
    formal["Lean definitions and theorem statements"] --> kernel["Pinned Lean build and axiom reports"]
    replay --> ledger["Evidence references in the finding and bound registers"]
    kernel --> ledger
    source["Seat reports and primary literature"] --> ledger
    ledger --> graph["Claim graph, conflicts and coverage"]
    ledger --> edition["Working academic edition"]
    chapters["Atlas and research chapters"] --> edition
    edition --> verify["Compare all publication formats with the sources"]
    pinned["Declared research commit"] --> suite["Five companion papers"]
    suite --> hashes["Compare printed digests with pinned Git blobs"]
```

| Layer | Inputs and outputs | Reproduction |
|---|---|---|
| Computational lab | Interval data, state graphs, periodic constructions and certificate files. Each experiment declares which differences and boundary convention it uses. | [Lab entry point](../lab/analysis.py) · [Independent MCode verifier](../mcode-lab/probe/mcode_verify.py) |
| Formal proofs | A Lean theorem quantifies over the objects in its type. Hypotheses and printed axiom reports identify any external inputs or open dependencies. | [Lean project](../lean/README.md) · [Frontier replay](../scripts/verify_frontier_lean.py) |
| Claim register and graph | The table generator writes the four root registers. The graph computes support relationships, conflicts and coverage. Distinct constraint families can have the same numerical value. | [Table generator](../scripts/gen_tables.py) · [Graph implementation](../lab/dedupe.py) · [Published claims](../CLAIMS.md) |
| Seat registers and the disposition ledger | A seat keeps its own evidence and its own register. The projection puts it in the canonical schema without editing the seat's files, and the ledger gives every recorded open row a move. A row that the canonical register also carries names that identifier, so the lanes stay visible side by side. | [Projection](../scripts/opus_register.py) · [Projected registers](../seats/opus/GAPS.tsv) · [Disposition ledger](../LEAN_WILLS.md) |
| Lean source index | A static scan reads every Lean file with the same lexer the fence audit uses, so the index and the CI gate cannot disagree about what counts as code. It reports what the tree contains; it does not re-run the kernel. | [Index generator](../scripts/lean_index.py) · [Index](../docs/LEAN_INDEX.md) · [Fence table](../docs/LEAN_FENCE.tsv) |
| Working edition | The builder combines the current registers and the chapters listed in its source manifest. The independent verifier checks structured exports, chapter text, equations and ZIP membership. | [Chapter manifest](../scripts/white_paper_sources.json) · [Edition verifier](../scripts/verify_academic_pack.py) |
| Companion papers | The five volumes declare the Git revision supplying their research inputs. Their printed artifact digests and page counts can be checked together. | [Series guide](../papers/suite/README.md) · [Appendix verifier](../papers/suite/tools/verify_appendices.py) |
| Whole-tree inventory | A pinned scan reads Git blobs. A working scan includes tracked paths and visible untracked files. Both identify the exact bytes and the type of check each file received. | [Audit results](../AUDIT_REVIEW.md) · [Per-file inventory](../AUDIT_INVENTORY.csv) · [Compiler and typesetting checks](research/LANGUAGE_CHECKS.md) |

## Running the checks

Run these commands from the root of a full-history checkout with Python 3.12. The paper tools use the packages in the repository's lockfile. The MCode solver has its own numerical dependencies. [Python lockfile](../requirements.lock) · [Solver requirements](../mcode-lab/probe/requirements.txt)

```sh
python -B scripts/gen_tables.py
python -B scripts/opus_register.py
python -B lab/dedupe.py
python -B scripts/make_standard_docs.py --claims-and-data
python -B scripts/lean_wills.py --check
python -B scripts/lean_index.py
python -B scripts/directory_counts.py --check
python -B -m unittest discover -s lab/tests
python -B site/build_site.py --check
python -B scripts/verify_academic_pack.py . --require-zip --strict-current
python -B papers/suite/tools/verify_appendices.py --pdf
python -B scripts/audit_inventory.py --ref HEAD --documents --out-dir .tmp/source-audit
```

A paper can match its archived bytes while citing an incorrect bound. A finite run can certify one interval length while leaving every larger length open. Review a claim by following its evidence link, comparing the theorem's hypotheses with the paper's wording and replaying the relevant check. [Evidence labels and limits](../LIMITATIONS.md) · [Release and repository checklist](../repo-checklist/README.md)
