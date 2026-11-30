# justfile - one-word commands for the Erdos #142 atlas.
# Local Python is not on PATH in this workspace; override with:
#   just py="C:\\Users\\Alexa\\AppData\\Local\\Programs\\Python\\Python312\\python.exe" lab
py := "python"

default:
    @just --list

# regenerate the four canonical tables
tables:
    {{py}} scripts/gen_tables.py

# run the lab (exact values, defect, D-flow, dedupe)
lab:
    {{py}} lab/analysis.py

# run the regression tests
test:
    {{py}} -m unittest discover -s lab/tests -v

# verify the prior finite-range certificates
verify:
    cd erdos142-codex-computation && {{py}} -B finite_range.py verify
    cd erdos142-codex-computation && {{py}} -B constraint_cores.py verify

# verify the half-extension experiment
halves:
    {{py}} -B verify_halves.py

# independent cross-check of the D-flow (different solver, three routes)
crosscheck:
    {{py}} mcode-lab/probe/mcode_verify.py --all

# regression evals (citation integrity, schema)
evals:
    {{py}} evals/citation_integrity.py --offline

# regenerate the standard document set (CLAIMS.md, LIMITATIONS.md, REPLICATION.md, docs/)
standard:
    {{py}} scripts/make_standard_docs.py

# rebuild the white-paper pack
pack:
    {{py}} scripts/build_white_paper.py

# refresh the SHA-256 manifests from the committed content
manifest:
    {{py}} scripts/make_manifest.py

# score this repo against the Build Standard for LLMs v1.2.0 (report only)
audit:
    pwsh scripts/Audit-Repo.ps1 -Path . -Json audit.json

# end-to-end reproduction from a clean clone
reproduce: tables standard lab test verify halves crosscheck pack manifest
    @echo "Reproduction complete. Erdos #142 remains open."

# all of the above
all: tables lab test verify halves

# clean generated outputs
clean:
    rm -rf lab/out
    rm -f BOUND_ZOO.csv ZONES.csv PORTALS.csv FINDINGS.tsv
