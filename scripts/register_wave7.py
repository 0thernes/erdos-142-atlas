from pathlib import Path

p = Path("scripts/gen_tables.py")
t = p.read_text(encoding="utf-8")
anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
row = '''add("WAVE7", "gap", "Creepy", "The tsotchke-bridge tail run extends the log-concavity check to N=70..90: N=74 is a FAIL_TOP (c_{r-1}^2/(c_{r-2}c_r)=0.976227), all other tested N pass. The k=5 strict-prefix replay started at D=1 (4/5); the beta_5 D=7..10 / k=4 D=22 receipt is partial (one D line), so it is not cited beyond D=1. The Wave7 G7 source computes 2-swap components, 5-smooth, digit-reversal and golden-ratio near-AP tables; results are not yet registered.", "neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv; neon4-dossier/tsotchke-bridge/results/beta5_D7_10_and_k4d22.txt; neon4-dossier/tsotchke-bridge/wave7_g7_blindspots.cpp", "complete the beta_5/k4 run; register the Wave7 tables; replay N=74 independently", "open", "computer-assisted")

'''
if "WAVE7" not in t:
    assert anchor in t
    t = t.replace(anchor, row + anchor)
p.write_text(t, encoding="utf-8")
print("WAVE7 added")
