# Erdős #142 white paper · edition 2.0

**30 November 2026.** The local density table runs through D = 51. At D = 52 the strict drop is certified, and 14/65 to 11/48 bounds all cutoffs through 64. The four-term table is exact through D = 21. The parent asymptotic remains open. This I-drive edition and the repository's companion atlas paper use separate edition numbers.

## Read or download

[Research paper (PDF)](ERDOS_142_WHITE_PAPER.pdf) · [Web edition](ERDOS_142_WHITE_PAPER.html) · [Markdown](ERDOS_142_WHITE_PAPER.md) · [Plain text](ERDOS_142_WHITE_PAPER.txt) · [Eleven formats and content manifest (ZIP)](ERDOS_142_WHITE_PAPER.zip)

[Tables (CSV)](ERDOS_142_WHITE_PAPER.csv) · [Workbook](ERDOS_142_WHITE_PAPER.xlsx) · [JSON](ERDOS_142_WHITE_PAPER.json) · [YAML](ERDOS_142_WHITE_PAPER.yaml) · [XML](ERDOS_142_WHITE_PAPER.xml) · [XML schema](ERDOS_142_WHITE_PAPER.xsd) · [LaTeX](ERDOS_142_WHITE_PAPER.tex)

## Sources, changes and integrity

[Editable paper](./_source/ERDOS_142_LOCAL_DENSITY.md) · [Renderer](./_source/gen_erdos142.py) · [Packager](./_source/finalize_erdos142.py) · [Validator](./_source/validate_erdos142.py) · [Earliest untouched edition 1.0](editions/edition-1.0-complete.zip) · [Concurrent edition 1.0 including MCode’s full COMB-041 addition](editions/edition-1.0-COMB041-complete.zip) · [Group-line count checker](./_source/check_group_lines.py)

[Changes](CHANGELOG.md) · [Validation notes](HARDENING_LOG.md) · [Link checks](LINK_STATUS.tsv) · [Document hashes](MANIFEST.sha256) · [Whole-edition hashes including this index](RELEASE_MANIFEST.sha256)

Run Python 3.12 with PyYAML and openpyxl to build from the canonical Markdown. The PDF render uses Tectonic and Cambria. Install lxml and pypdf for validation. From the release folder execute the following commands.

~~~text
python -B _source/gen_erdos142.py
python -B _source/finalize_erdos142.py
python -B _source/validate_erdos142.py
~~~

Hashes identify actual emitted bytes. PDF metadata or ZIP timestamps can differ after a rebuild. The validator compares embedded payloads and mathematical anchors. The article and calculations give independent evidence conditions for each result.

The separately maintained Atlas editions folder has its own contents and integrity boundary. This package's manifests cover the local-density white paper and its two archived editions.
