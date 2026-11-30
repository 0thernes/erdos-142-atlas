#!/usr/bin/env python3
"""Register the tsotchke fit audit and the two fit experiments."""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
g = ROOT / "scripts" / "gen_tables.py"
t = g.read_text(encoding="utf-8")
anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
block = '''add("TSFIT1", "gap", "Weird", "A 3-body simulated annealer plus greedy repair (an independent Python reimplementation of the Moonlab / quantum-quake annealing pattern, not the Moonlab binary) matches the exact r3(N) at 19 of 21 lengths N=20..40; it misses N=36 and N=37 (finds 13, exact 14). Every returned set is AP-free (checked directly). This is a heuristic baseline, not an exact solver, and says nothing asymptotic.", "lab/tsotchke_fit/run_fit.py; lab/out/tsotchke_fit.json; tsotchke/REPO_MAP.md", "test N=41..60; quadratize for the literal Moonlab QUBO API", "open", "computer-assisted")
add("TSFIT2", "gap", "Creepy", "Lee-Yang zero scaling: the closest zero distance to the positive real axis fits min_dist ~ 1.127 N^(-0.627), R^2=0.9988, over Neon's exact partition-function rows N=4..24. The zeros approach the positive real axis; this is a finite power-law fit, not a phase-transition proof. The all-N limit and the exponent are open.", "neon4-dossier/lab/results/probe_spinglass_fourier_games.json (P2A rows); lab/tsotchke_fit/run_fit.py; lab/out/tsotchke_fit.json", "extend the coefficient vectors to N=40+; test the exponent against 1/2 and 1", "open", "derived")
add("TSFIT3", "gap", "Meta", "The Tsotchke stack has 27 public repos (17 personal, 10 corporate), 492 KB of READMEs, mapped in tsotchke/FIT_MATRIX.tsv. The high-fit instruments are Eshkol (AD/optimization), Moonlab (annealing), QGTL (natural gradient), spin_based_neural_network (partition functions), and libirrep (SO(3)/spherical harmonics); the rest are engineering/verification or no fit. No repo proves an asymptotic, a limit, or a constant for r_k(N).", "tsotchke/REPO_MAP.md; tsotchke/FIT_MATRIX.tsv; GitHub API audit 2026-12-01", "run the Eshkol/QGTL variational experiment; test Moonlab at N=41..60", "open", "verified")

'''
if "TSFIT1" not in t:
    assert anchor in t
    t = t.replace(anchor, block + anchor)
g.write_text(t, encoding="utf-8")
print("TSFIT1-TSFIT3 added")
