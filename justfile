# justfile — one-word commands for the Erdős #142 atlas.
# Local Python is not on PATH in this workspace; override with:
#   just py="C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe" lab
py := "python"

# list recipes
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

# all of the above
all: tables lab test verify halves

# clean generated outputs
clean:
    rm -rf lab/out
    rm -f BOUND_ZOO.csv ZONES.csv PORTALS.csv FINDINGS.tsv
