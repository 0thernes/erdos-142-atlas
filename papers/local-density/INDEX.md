# Erdős #142 white paper · edition 2.1

**30 November 2026.** The local density table runs through D = 51. At D = 52 the strict drop is certified, and 14/65 to 11/48 bounds all cutoffs through 64. The four-term table is exact through D = 21. The parent asymptotic remains open. The local-density and companion atlas papers use separate edition numbers. The pure linear second-round relaxation now has certified limiting density at most 0.47450945.

## Read or download

[Research paper (PDF)](ERDOS_142_WHITE_PAPER.pdf) · [Web edition](ERDOS_142_WHITE_PAPER.html) · [Markdown](ERDOS_142_WHITE_PAPER.md) · [Plain text](ERDOS_142_WHITE_PAPER.txt) · [Eleven formats and content manifest (ZIP)](ERDOS_142_WHITE_PAPER.zip)

[Tables (CSV)](ERDOS_142_WHITE_PAPER.csv) · [Workbook](ERDOS_142_WHITE_PAPER.xlsx) · [JSON](ERDOS_142_WHITE_PAPER.json) · [YAML](ERDOS_142_WHITE_PAPER.yaml) · [XML](ERDOS_142_WHITE_PAPER.xml) · [XML schema](ERDOS_142_WHITE_PAPER.xsd) · [LaTeX](ERDOS_142_WHITE_PAPER.tex)

## Sources, changes and integrity

The [editable manuscript and build scripts](https://github.com/0thernes/erdos-142-atlas/tree/main/papers/local-density/_source) live in the repository. The maintainer’s White Papers collection preserves earlier editions and receives the final release files.

[Changes](CHANGELOG.md) · [Validation notes](HARDENING_LOG.md) · [Link checks](LINK_STATUS.tsv) · [Document hashes](MANIFEST.sha256) · [Whole-edition hashes including this index](RELEASE_MANIFEST.sha256)

Run Python 3.12 with PyYAML and openpyxl to build from the canonical Markdown. The PDF render uses Tectonic and Cambria. Install lxml and pypdf for validation. From the repository root run the following commands. On the owner’s machine the checkout and build directory are on Z:.

~~~text
python -B papers/local-density/_source/gen_erdos142.py
python -B papers/local-density/_source/finalize_erdos142.py
python -B papers/local-density/_source/validate_erdos142.py
~~~

Hashes identify actual emitted bytes. PDF metadata or ZIP timestamps can differ after a rebuild. The validator compares embedded payloads and mathematical anchors. The article and calculations give independent evidence conditions for each result.

The separately maintained Atlas editions folder has its own contents and integrity boundary. This package's manifests cover the local-density white paper and its publication notes. The external delivery folder may hold historical material alongside the finished exports.
