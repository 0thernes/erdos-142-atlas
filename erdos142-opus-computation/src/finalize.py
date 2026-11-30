"""finalize.py -- digest of headline numbers + SHA-256 manifest.

Writes results/summary_all.json and MANIFEST.sha256 (every file under this
folder except cross_model_audit/, which another agent created, and except the
manifest itself), plus the narrative notes file that lives outside the folder.
Usage: py -3.12 -I src/finalize.py
"""
import hashlib
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RES = os.path.join(ROOT, "results")
NOTES = os.path.join(os.path.dirname(ROOT), "research_notes", "Erdős 142 Opus research dossier",
                     "C1_computation_experiments.md")
EXCLUDE_DIRS = {"cross_model_audit", "__pycache__"}


def load(name):
    p = os.path.join(RES, name)
    if os.path.exists(p):
        with open(p, encoding="utf-8") as fh:
            return json.load(fh)
    return None


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    ex = load("exact_summary.json") or {}
    st = load("structure_checks.json") or {}
    co = load("constructions_summary.json") or {}
    un = load("uncanny_bounds.json") or {}
    ind = load("inductive_fits.json") or {}
    digest = {
        "exact": {k: {kk: v.get(kk) for kk in ("max_n_computed", "oeis_max_n", "status_counts", "total_nodes",
                                               "hardest_n", "hardest_seconds", "discrepancies", "unsat_cost_growth")}
                  for k, v in ex.get("per_k", {}).items()},
        "oeis_max_n": ex.get("oeis_max_n"),
        "maxsets": st.get("maxsets"),
        "maxsets_vs_A262347": st.get("maxsets_vs_A262347"),
        "szekeres": (st.get("3") or {}).get("szekeres_values"),
        "base5_analogue": (st.get("5") or {}).get("base5_digit_analogue_values"),
        "constructions": {kk: co.get(kk) for kk in ("first_grid_N_behrend_2m_1_beats_base3",
                                                     "first_grid_N_behrend_2m_beats_base3",
                                                     "crossover_bracket_2m_1",
                                                     "n_sign_flips_near_crossover",
                                                     "small_N_summary", "random_greedy",
                                                     "greedy_equals_base3_up_to")},
        "uncanny_crossovers": un.get("crossovers"),
        "fit_params_k3_all": {m: f["all"].get("params") for m, f in (ind.get("3", {}).get("fits", {})).items()},
    }
    with open(os.path.join(RES, "summary_all.json"), "w", encoding="utf-8") as fh:
        json.dump(digest, fh, indent=1, default=str)
    lines = []
    for dp, dns, fns in os.walk(ROOT):
        rel = os.path.relpath(dp, ROOT)
        parts = set(rel.replace("\\", "/").split("/"))
        if parts & EXCLUDE_DIRS:
            dns[:] = []
            continue
        dns[:] = [d for d in dns if d not in EXCLUDE_DIRS]
        for f in sorted(fns):
            p = os.path.join(dp, f)
            r = os.path.relpath(p, ROOT).replace("\\", "/")
            if r == "MANIFEST.sha256":
                continue
            lines.append("%s  %s" % (sha256(p), r))
    if os.path.exists(NOTES):
        lines.append("%s  %s" % (sha256(NOTES), "../research_notes/Erdős 142 Opus research dossier/C1_computation_experiments.md"))
    lines.sort(key=lambda s: s.split("  ", 1)[1])
    with open(os.path.join(ROOT, "MANIFEST.sha256"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")
    print("manifest entries:", len(lines))


if __name__ == "__main__":
    main()
