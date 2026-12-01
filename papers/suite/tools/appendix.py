#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Write the reproducibility appendix (artifact SHA-256 digests) of P1, P2, P4 and P5.

Digests are of the working-tree bytes at build time; the release tag pins the same
bytes and MANIFEST.sha256 lists them again. Standard library only.
"""
import hashlib, pathlib, subprocess
ROOT = pathlib.Path(__file__).resolve().parents[3]
SUITE = ROOT / "papers/suite"
VERSION = (ROOT / "VERSION").read_text().strip()
g = lambda pat: sorted(str(p.relative_to(ROOT)) for p in ROOT.glob(pat))
ITEMS = {
 "p1": [("Table 5 (Grok certificates)", g("grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json")),
        ("Table 5 verifier", ["neon4-dossier/lab/verify_sa_round2_certs.py"]),
        ("Tables 1-2 (beta ladders)", ["grok-dossier/beta_ladder/ladder.json", "grok-dossier/beta_ladder/k_ladder.json"]),
        ("Table 6 (top coefficients)", ["papers/suite/data/lc_table.json", "grok-dossier/tsotchke-lab/results/c_lc_a.out", "grok-dossier/tsotchke-lab/results/c_lc_b.out", "grok-dossier/tsotchke-lab/results/c_lc_rerun_65_86.out", "neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv"]),
        ("References", ["papers/suite/tools/refs_verified.json", "papers/suite/common/refs.bib"])],
 "p2": [("Registers and generators", ["FINDINGS.tsv", "BOUND_ZOO.csv", "ZONES.csv", "PORTALS.csv", "scripts/gen_tables.py", "lab/dedupe.py", "lab/out/dedupe.json"]),
        ("Manifests", ["MANIFEST.sha256", "RELEASE_MANIFEST.sha256", "data/MANIFEST.sha256", "grok-dossier/MANIFEST.sha256", "grok-dossier/lab/MANIFEST.sha256"]),
        ("Verifiers", ["neon4-dossier/lab/verify_sa_round2_certs.py", "grok-dossier/beta_ladder/verify.py", "grok-dossier/beta_ladder/verify_k.py", "scripts/lean_sorry_fence_audit.py", "scripts/novelty_gate.py", "evals/citation_integrity.py", "lab/astra_audit/verify_grok_encoding.py"]),
        ("Audit", ["scripts/audit-repo.sh", "scripts/audit-checks.tsv", "repo.yaml", ".github/workflows/ci.yml"])],
 "p4": [("Register sources of every chart and table", ["FINDINGS.tsv", "BOUND_ZOO.csv", "ZONES.csv", "PORTALS.csv", "seats/CONFLICTS.tsv", "seats/grok-google-ai-conflicts.tsv", "lab/out/coverage.csv", "lab/out/dedupe.json", "grok-dossier/beta_ladder/ladder.json", "papers/suite/data/lc_table.json", "papers/suite/data/theorem_deps.tsv"]),
        ("Generator", ["papers/suite/tools/suite_data.py"])],
 "p5": [("Register inputs", ["grok-dossier/open_issues_sweep.tsv", "grok-dossier/errata_status.tsv", "grok-dossier/alex_only.tsv", "grok-dossier/resolutions.tsv", "seats/CONFLICTS.tsv", "FINDINGS.tsv"]),
        ("Generators", ["grok-dossier/tools/make_open_issues.py", "papers/suite/tools/suite_data.py"])],
}
def ver(cmd):
    try:
        return subprocess.run(cmd, capture_output=True, text=True).stdout.splitlines()[0].strip()
    except Exception:
        return "unavailable"
ENV = "; ".join([ver(["pandoc", "--version"]), ver(["xelatex", "--version"]), ver(["dot", "-V"]) or "graphviz", "Python " + ver(["python3", "--version"]).replace("Python ", "")])
for key, items in ITEMS.items():
    L = ["# Appendix A. Artifact digests {.unnumbered}", "",
         f"Each artifact behind this paper, with its SHA-256 digest at the build of release v{VERSION}. Check with `sha256sum <path>` from the repository root at tag `v{VERSION}`; `MANIFEST.sha256` lists every tracked file.", ""]
    for use, paths in items:
        L += [f"**{use}.**", ""]
        for p in paths:
            f = ROOT / p
            L.append(f"- `{p}`  \n  `{hashlib.sha256(f.read_bytes()).hexdigest()}`" if f.exists() else f"- `{p}`: missing")
        L.append("")
    L += [f"**Build environment.** {ENV}. Build: `python papers/suite/build.py` (pandoc + citeproc to Markdown and to PDF through XeLaTeX with TeX Gyre Pagella; figures by matplotlib and graphviz).", ""]
    (SUITE / key / "src" / "90_appendix.md").write_text("\n".join(L), encoding="utf-8", newline="\n")
print("wrote appendices")
