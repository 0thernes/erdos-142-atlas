# Release verification

A complete per-file SHA-256 inventory of the 25 pre-revision files was taken before staging edition 2.0. Each preserved member of the historical archive was compared byte for byte with its original before installation. A second complete byte inventory caught a concurrent COMB-041 appendix. Its original 25-file tree is preserved separately in the second historical ZIP. The paper records the material mathematical corrections and identifies each finite or formal result by its evidence scope.

The validator reads the two manifests, checks their exact coverage, tests the release ZIP, checks the eleven formats, compares YAML and JSON, validates the XML against the XSD, equates the section headings and table rows across exports, reloads the workbook, and extracts the PDF text and link annotations. The TeX PDF includes the observed 11,503,082 inequalities, the 0.403162 rational relaxation cap and the donor results. Hyperlinks have separate audit entries in LINK_STATUS.tsv. A pinned repository file that checks locally can be verified independently of occasional public HTTP errors.

The JSON, YAML, XML, text, HTML, Markdown, PDF and TeX render the paper's narrative. CSV contains paragraphs and table rows. The workbook contains metadata and the mathematical tables. The original release and certificate-specific evidence are linked from the index. The release manifest hashes the eleven formats, download ZIP, content manifest and four publication notes. Editable sources are versioned in Git. An optional historical check verifies the two recorded first-edition archives by full SHA-256.

The PDF uses the host's Cambria font through Tectonic. Rendered PDF and workbook bytes can depend on font, software and timestamp metadata. The hashes identify this exact release.

The COMB-041 spin replay used a local libirrep binary with SHA-256 e8bcea66d3177f20da20f0a96fe5fe6eb6af5f9809a17e455d48a57dcbbe453b. Run python -B papers/local-density/_source/check_spin_gram.py LIBRARY from the repository root, supplying --runtime-dir for a Windows MinGW runtime when necessary. The checker evaluates four signed coefficients and both the shared-row and fixed-entry quadratures for j = 1, 2, 3.

The December 1 typesetting revision uses ragged-right table cells and repeats column headings when a table continues on another page. The mathematical text and the other nine publication formats are identical to edition 2.1 before this revision.
