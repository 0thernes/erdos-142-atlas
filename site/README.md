# Site

This folder is the GitHub Pages site of the Erdős #142 Atlas: <https://0thernes.github.io/erdos-142-atlas/>.

AI-assisted working material, not peer-reviewed. Erdős Problem #142 is open, and nothing here solves it.

## What is published

| URL path | Source in the repository |
|---|---|
| `/` | `site/index.html`, the Erdős #142 Research Dossier, with a status preamble generated from the live registers |
| `/papers.html` | paper PDFs index |
| `/lean.html` | Lean coverage table |
| `/certificates.html` | certificates inventory |
| `/atlas.html` | claims-atlas figures |
| `/diagrams.html` | system and evidence-flow diagrams |
| `/principles.html` | research and verification principles |
| `/papers/` | `papers/suite/E142-P*.pdf` |
| `/figures/` | `papers/suite/figures/fig_*.png` |
| `/white-paper/ERDOS_142_ATLAS.html` | browser edition of the academic pack, alongside its PDF and data files |

The `pages` workflow (`.github/workflows/pages.yml`) rebuilds the HTML from the report and the live registers, assembles these parts and deploys them. It runs when `site/`, `white-paper/`, `reports/`, the coverage and findings registers, or the paper PDFs change on `main`, and it can be started by hand from the Actions tab. It reports; it never blocks a commit.

Directed by Alexander S. Donahue (0thernes). A multi-AI collaboration, not the work of any single model.

## How the front page is built

`site/index.html` is generated. Change the registers, contributor records or generator, then rebuild. Preserve the historical report.

```bash
python -m pip install -r site/requirements.txt
python site/build_site.py
```

- Source of the historical narrative: `reports/Erdős 142 Opus research dossier.md`.
- Current-status numbers and the companion pages are generated from `BOUND_ZOO.csv`, `grok-dossier/lean-coverage/coverage.tsv`, `FINDINGS.tsv` and `grok-dossier/certs/inventory.tsv`.
- The 30 November 2026 narrative is not silently rewritten. Later results appear in a generated status preamble, in dated inline updates, and on the companion pages.
- `python site/build_site.py --check` exits with status 1 when the committed HTML is out of date. The `pages` workflow rebuilds at deploy time so the live site tracks the registers.
- The build asserts that every table, heading and link of the report reaches the page, so nothing is dropped silently.

To reproduce the deployment locally, choose a new output directory and run `python -B site/assemble_pages.py _site`.
The assembler renders the dossier, copies the downloadable papers and figures, and checks every HTML document in the deployed tree, including links inside the white-paper edition. It checks local image paths, file destinations, fragment identifiers, and links into the current GitHub source tree. Each SAT count comes from distinct archived certificate receipts with matching formula/proof hashes and both checker verdicts. `python -B -m unittest discover -s site` exercises missing assets and failed, duplicated or absent certificate receipts.

## What the builder does to the text

- Turns project-relative file links into links to the file on GitHub.
- Typesets plain-text subscripts and superscripts, such as `r_k` and `(log N)^{1/12}`, outside code.
- Adds the contents rail, the scrolling table boxes and the chart of the exponent window for k = 3.
- Adds a current-status preamble and companion pages from the live registers, and the director credit.

The builder does not silently rewrite the 30 November narrative or change a number inside it.

## Test the deploy artifact

`python -B site/build_site.py --assemble _site` builds the same artifact as CI into a new output directory. It copies every generated companion page from the builder's output map and checks all shipped HTML, including the academic edition, for missing local files or anchors. It also resolves links to files and directories on this repository’s main branch against the checkout. Do not re-use a previous output directory: stale files can hide missing pages. External citations, archived commit links and formal proof replay have independent verification procedures.

The source narrative is historical. The current workstream index links provenance, the claim register, and paper errata separately. An inventory entry without a checked SAT receipt is not displayed as a verification.
