# justfile - one-word commands for the Erdos #142 atlas.
# Local Python is not on PATH in this workspace; override with:
#   just py="C:\\Users\\Alexa\\AppData\\Local\\Programs\\Python\\Python312\\python.exe" lab
py := "python"

default:
    @just --list

# regenerate registers and their version-sensitive derivatives in dependency order
tables:
    {{py}} -B scripts/gen_tables.py
    {{py}} -B scripts/make_standard_docs.py --claims-and-data
    {{py}} -B scripts/opus_register.py
    {{py}} -B scripts/lean_wills.py
    {{py}} -B grok-dossier/tools/make_open_issues.py

# regenerate the directory-count table behind the system-design diagram
counts:
    {{py}} -B scripts/directory_counts.py

# run the SAT starter kit: encoder, solver and independent cross-check
sat:
    {{py}} -B -m unittest discover -s lab/sat -v
    {{py}} -B lab/sat/smoke.py

# verify a staged or committed fixed point; runs generators, so use a clean worktree
verify-generated: tables
    {{py}} -B scripts/lean_wills.py --check
    {{py}} -B grok-dossier/tools/make_open_issues.py --check
    git diff --exit-code -- FINDINGS.tsv BOUND_ZOO.csv ZONES.csv PORTALS.csv CLAIMS.md LEAN_WILLS.md data/MANIFEST.sha256 lab/out/dedupe.json lab/out/coverage.csv grok-dossier/OPEN_ISSUES_REGISTER.md docs/ERRATA.md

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

# build, finalize and verify the canonical white-paper pack
pack: tables
    {{py}} scripts/build_white_paper.py

# check the published edition in place
verify-pack:
    {{py}} -B scripts/verify_academic_pack.py . --require-zip

# refresh the SHA-256 manifests from the committed content
manifest:
    {{py}} scripts/make_manifest.py

# score this repo against the Build Standard for LLMs v1.2.0 (report only)
audit:
    pwsh scripts/Audit-Repo.ps1 -Path . -Json audit.json

# end-to-end reproduction from a clean clone
reproduce: tables standard lab test verify halves crosscheck pack manifest
    @echo "Reproduction complete. Erdos #142 remains open."

# --- paper series, Lean and the Grok CI checks (added round 5, Grok seat) ---

# build the five papers (amsart LaTeX, needs pandoc + xelatex + bibtex) and verify their appendices
papers:
    {{py}} papers/suite/build.py

# fast text and number checks run by the grok-papers-check workflow (stdlib only, seconds)
check:
    {{py}} -B papers/suite/tools/lint_text.py --repo --quiet
    {{py}} -B papers/suite/tools/check_numbers.py
    {{py}} -B papers/suite/tools/check_constants.py
    {{py}} -B papers/suite/tools/check_cyclic_scope.py
    {{py}} -B grok-dossier/tools/no_sorry_gate.py
    {{py}} -B grok-dossier/lean-coverage/lean_coverage.py
    {{py}} -B scripts/novelty_gate.py
    {{py}} -B scripts/check_front_door.py
    {{py}} -B scripts/repo_map.py --check
    {{py}} -B scripts/lean_index.py
    git diff --exit-code -- docs/LEAN_INDEX.md docs/LEAN_FENCE.tsv

# core-Lean kernel checks (Lean 4.35.0 via elan; theorems checked in parallel shards)
lean-core:
    bash grok-dossier/lean-core/run.sh

# Mathlib-dependent Lean files, unmodified, in dependency waves (needs the cached Mathlib in grok-dossier/lean-ci)
lean-mathlib:
    cd grok-dossier/lean-ci && lake exe cache get && ./run_all.sh ../.. | tee results.txt && ./expect.sh < results.txt

# what the required Grok workflows run, locally
ci-local: check test lean-core
    @echo "Grok CI checks passed locally."

# Assemble exactly the GitHub Pages artifact (install site/requirements.txt first).
pages:
    {{py}} -B site/build_site.py --assemble _site

# regenerate the repository map and check that every top-level path is classified
map:
    {{py}} -B scripts/repo_map.py
    {{py}} -B scripts/repo_map.py --check

# run the SAT starter kit: the pinned r_k(N) instances, cross-checked two ways
sat-smoke:
    {{py}} -B lab/sat/smoke.py
    {{py}} -B -m unittest discover -s lab/sat

# cheap certificate inventory and SA_R2 dual-certificate replay (not the 312 LRAT traces)
certs:
    {{py}} -B grok-dossier/certs/inventory.py --check
    {{py}} -B grok-dossier/certs/verify_sa_certs.py

# all of the above
all: tables lab test verify halves

# clean generated outputs
# Non-destructive (v0.3.6, Grok, MERGE_LOG): lab/out, results and logs are evidence and the
# committed registers are regenerated by `just tables`, so clean removes caches only.
# `.tmp/` is untracked build scratch (whole-repo copies left by the CI and paper audits); it is
# pruned here too, because it is not evidence and it is not tracked.
clean:
    {{py}} -c "import pathlib, shutil; [shutil.rmtree(p, ignore_errors=True) for p in list(pathlib.Path('.').rglob('__pycache__'))]; shutil.rmtree('.pytest_cache', ignore_errors=True); shutil.rmtree('.tmp', ignore_errors=True)"
