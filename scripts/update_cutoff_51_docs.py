from pathlib import Path

files = ["ATLAS.md", "MEGA_REPORT.md", "README.md", "tsotchke/REPO_MAP.md", "scripts/build_white_paper.py", "lab/beta_decay.py"]
repls = [
    ("3/13 ≤ β₃(39) ≤ 4/17", "β₃(39..51)=3/13"),
    ("3/13 <= beta_3(39) <= 4/17", "beta_3(39..51)=3/13"),
    ("3/13 at D=39..51", "3/13 at D=39..51"),
    ("（width `1/221`）", ""),
    ("(width `1/221`)", ""),
    ("（width 1/221）", ""),
    (" (width 1/221)", ""),
    ("width `1/221`", ""),
    ("width 1/221", ""),
    ("D=39 is the new open finite cutoff", "D=52 is the new open finite cutoff"),
    ("D=39 is the new open cutoff", "D=52 is the new open cutoff"),
    ("closed through 38", "closed through 51"),
    ("exact through D=38, D=39 interval", "exact through D=51, D=52 open"),
    ("exact through 38, with D=39 the open rung", "exact through 51, with D=52 the open rung"),
    ("to 38, D=39 interval", "to 51, D=52 open"),
    ("exact to 38, interval at 39", "exact to 51, D=52 open"),
    ("D=2..38", "D=2..51"),
    ("D=1..39", "D=1..51"),
    ("R² 0.94–0.956", "R² 0.921–0.959, log D nominally best"),
    ("R^2 between 0.94 and 0.956", "R^2 between 0.921 and 0.959, with log D nominally best"),
    ("The ladder now reaches 38", "The ladder now reaches 51"),
    ("the D=39 run checked 1,813,497 inequalities on 1,813,461 histories", "the cutoff-39 certificate checked 11,503,082 inequalities on 11,481,450 histories"),
    ("D=39 receipt", "D=39..51 certificate"),
]
for f in files:
    p = Path(f)
    t = p.read_text(encoding="utf-8")
    for old, new in repls:
        t = t.replace(old, new)
    p.write_text(t, encoding="utf-8")

# The beta_decay reading's fit range and R^2 sentence.
p = Path("lab/beta_decay.py")
t = p.read_text(encoding="utf-8")
t = t.replace("all give R^2 between 0.921 and 0.959, with log D nominally best (0.9586)", "all give R^2 between 0.921 and 0.959, with log D nominally best (0.9586), sqrt D second (0.9533) and loglog D third (0.9209); the ordering is not decisive")
t = t.replace("all give R^2 between 0.921 and 0.959, with log D nominally best", "all give R^2 between 0.921 and 0.959, with log D nominally best (0.9586); sqrt D is 0.9533 and loglog D 0.9209; the ordering is not decisive")
p.write_text(t, encoding="utf-8")
print("cutoff-51 docs updated")
