#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Write the reproducibility appendix (artifact SHA-256 digests) of P1, P2, P4 and P5.

Digests use Git blob bytes at the source commit recorded by suite_data.py.
"""
import fnmatch
import hashlib
import json
import os
import pathlib
import platform
import shutil
import subprocess
ROOT = pathlib.Path(__file__).resolve().parents[3]
SUITE = pathlib.Path(os.environ.get("E142_STAGED_SUITE", ROOT / "papers/suite"))
ITEMS = {
 "p1": [("Table 5 (Grok certificates)", ["grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json"]),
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


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def tool_version(command):
    try:
        output = subprocess.check_output(command, stderr=subprocess.STDOUT, text=True)
    except (OSError, subprocess.CalledProcessError):
        return f"{command[0]} unavailable"
    return next((line.strip() for line in output.splitlines() if line.strip()), f"{command[0]} unavailable")


def appendices(source_commit):
    commit = git("rev-parse", "--verify", "--end-of-options", source_commit + "^{commit}").decode().strip()
    paths = git("ls-tree", "-rz", "--name-only", commit).decode("utf-8").split("\0")
    engine = "xelatex" if shutil.which("xelatex") else "tectonic"
    versions = [tool_version(["pandoc", "--version"]), tool_version([engine, "--version"])]
    if shutil.which("bibtex"):
        versions.append(tool_version(["bibtex", "--version"]))
    versions += [tool_version(["dot", "-V"]).replace("dot - graphviz version", "Graphviz dot"), "Python " + platform.python_version()]
    environment = ", ".join("`" + v.replace("`", "'") + "`" for v in versions)
    documents = {}
    cited_paths = set()
    for paper, groups in ITEMS.items():
        lines = ["# Appendix A. Artifact digests {.unnumbered}", "",
                 f"These SHA-256 values identify Git blob bytes at source commit `{commit}`. "
                 "The source commit identifies the input artifacts for this rendering.", ""]
        for subject, patterns in groups:
            lines.extend([f"**{subject}.**", ""])
            for pattern in patterns:
                matches = sorted(path for path in paths if fnmatch.fnmatchcase(path, pattern))
                if not matches:
                    raise ValueError(f"No tracked artifact matching {pattern} at {commit}")
                for path in matches:
                    digest = hashlib.sha256(git("cat-file", "blob", f"{commit}:{path}")).hexdigest()
                    lines.append(f"- `{path}`  \n  `{digest}`")
                    cited_paths.add(path)
            lines.append("")
        lines.extend([f"**Build environment.** {environment}. Rebuild with `python papers/suite/build.py`.", ""])
        documents[paper] = "\n".join(lines)
    # Other suite steps read the working tree. Demand agreement for the evidence
    # we are about to attribute to this particular commit.
    changed = git("diff", "--name-only", commit, "--", *sorted(cited_paths)).decode("utf-8").splitlines()
    if changed:
        raise ValueError("Cited working-tree inputs differ from the source commit: " + ", ".join(changed))
    return documents


if __name__ == "__main__":
    facts = json.loads((SUITE / "generated/facts.json").read_text(encoding="utf-8"))["facts"]
    for paper, document in appendices(facts["commit"]).items():
        (SUITE / paper / "src/90_appendix.md").write_text(document, encoding="utf-8", newline="\n")
    print("wrote appendices")
