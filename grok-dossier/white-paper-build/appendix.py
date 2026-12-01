#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Write src/14_appendix.md: the reproducibility appendix (artifact SHA-256 digests).

Paths are relative to the repository root. Digests are of the working-tree bytes at
build time; the edition's tag pins the same bytes. Standard library only.
"""
import hashlib, pathlib, subprocess
ROOT = pathlib.Path(__file__).resolve().parents[2]
ITEMS = [
    ("Table 5 (Grok certificates)", sorted(str(p.relative_to(ROOT)) for p in (ROOT / "grok-dossier/tsotchke-lab/sa_r2").glob("sa_round2_cert_grok_N*.json"))),
    ("Table 5 verifier", ["neon4-dossier/lab/verify_sa_round2_certs.py"]),
    ("Tables 1-2 (beta ladders)", ["grok-dossier/beta_ladder/ladder.json", "grok-dossier/beta_ladder/k_ladder.json"]),
    ("Table 6 (top coefficients)", ["grok-dossier/white-paper-build/lc_table.json", "grok-dossier/tsotchke-lab/results/c_lc_a.out", "grok-dossier/tsotchke-lab/results/c_lc_b.out", "grok-dossier/tsotchke-lab/results/c_lc_rerun_65_86.out", "neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv"]),
    ("References", ["grok-dossier/white-paper-build/refs_verified.json", "grok-dossier/white-paper-build/src/refs.bib"]),
    ("Open issues and errata inputs", ["grok-dossier/open_issues_sweep.tsv", "grok-dossier/errata_status.tsv", "grok-dossier/alex_only.tsv"]),
]
def ver(cmd):
    try:
        return subprocess.run(cmd, capture_output=True, text=True).stdout.splitlines()[0].strip()
    except Exception:
        return "unavailable"
L = ["# Appendix A. Reproducibility checklist {.unnumbered}", "",
     "Each artifact behind a table, with its SHA-256 digest at the build of this edition. Check with `sha256sum <path>` from the repository root at tag `v0.3.7`; the repository-wide list is `MANIFEST.sha256`.", "",
     ]
for use, paths in ITEMS:
    L.append(f"**{use}.**")
    L.append("")
    for p in paths:
        f = ROOT / p
        d = hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else "missing"
        L.append(f"- `{p}`  \n  `{d}`" if d != "missing" else f"- `{p}`: missing")
    L.append("")
L += ["The same digests appear in `MANIFEST.sha256`.", "",
      "**Build environment of this edition.** " + "; ".join([ver(["pandoc", "--version"]), ver(["xelatex", "--version"]), "Python " + ver(["python3", "--version"]).replace("Python ", "")]) + ". The build is `grok-dossier/white-paper-build/build.sh` (pandoc + citeproc to Markdown and to PDF through XeLaTeX with TeX Gyre Pagella).", "",
      "**Steps a reader can take without trusting any seat.** (1) Re-run each verifier in the §9 table and compare with the expected output. (2) Recompute two or three Table 6 rows with any independent counter (they take seconds to minutes for $N\\le86$). (3) Resolve every reference identifier again. (4) Read `grok-dossier/OPEN_ISSUES_REGISTER.md` for every known residual error before relying on a number.", ""]
(ROOT / "grok-dossier/white-paper-build/src/14_appendix.md").write_text("\n".join(L), encoding="utf-8")
print("wrote src/14_appendix.md")
