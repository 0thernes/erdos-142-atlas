# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Collects the numbers quoted in X2_astra.md from the run logs in reconciled/tools/logs and asserts them.
# Usage: py -3.12 D2AS_facts.py <logs_dir> <out_json>
import json, re, sys, pathlib, csv
L = pathlib.Path(sys.argv[1]); F = {}
# prefix verifier runs: D p q status states pops maxlabel checks
runs = {}
for fn in ("verifier_runs_today.txt", "verifier_runs_heavy.txt"):
    for line in (L / fn).read_text().splitlines():
        parts = line.split("\t")
        if len(parts) == 8 and parts[3] == "UPPER":
            runs[(int(parts[0]), int(parts[1]), int(parts[2]))] = dict(states=int(parts[4]), pops=int(parts[5]), label=int(parts[6]), checks=int(parts[7]))
F["verifier"] = {"%d:%d/%d" % k: v for k, v in sorted(runs.items())}
assert runs[(27, 2, 7)]["label"] == 30 and runs[(28, 8, 29)]["label"] == 136
assert runs[(29, 10, 37)]["label"] == 182 and runs[(36, 10, 37)]["label"] == 182
assert runs[(37, 10, 39)]["label"] == 214 and runs[(38, 10, 39)]["label"] == 214
assert runs[(39, 3, 13)] == dict(states=11481450, pops=11504656, label=85, checks=11503082)
assert runs[(52, 11, 48)] == dict(states=16132384, pops=16132386, label=317, checks=16132384)
txt = (L / "verifier_runs_heavy.txt").read_text()
F["negative_controls"] = {"26:2/7": "no certificate (table overflow)" if "26 2 7" in txt and "table overflow" in txt else "?", "27:5/18": "no certificate (table overflow)"}
assert txt.count("table overflow") == 2
sp = (L / "strict_prefix27.log").read_text()
m = re.search(r"total words incl\. empty: (\d+) max weight: (\d+) last nonempty level: (\d+)", sp)
F["strict_prefix"] = dict(words=int(m.group(1)), max_weight=int(m.group(2)), last_level=int(m.group(3)), level_lists_equal="level lists equal: True" in sp)
assert F["strict_prefix"] == dict(words=79685, max_weight=30, last_level=62, level_lists_equal=True)
co = (L / "cyc_orbits.log").read_text()
orb = {}
for line in co.splitlines():
    m = re.match(r"(\d+) ones (\d+) sets (\d+) rotation classes (\d+)", line)
    if m: orb[int(m.group(1))] = dict(ones=int(m.group(2)), sets=int(m.group(3)), classes=int(m.group(4)))
F["cyclic_orbits"] = orb
assert orb[28] == dict(ones=8, sets=56, classes=2) and all(orb[p]["sets"] == 0 for p in (35, 42, 49))
lp = (L / "full_lift_lp.log").read_text()
F["full_lift_lp"] = dict(n_checked=len(re.findall(r" OK$", lp, re.M)), all_match="ALL MATCH" in lp)
assert F["full_lift_lp"] == dict(n_checked=31, all_match=True)
sm = (L / "seams.log").read_text()
F["seams"] = dict(same_family_legal=68, identity_continuations=56, genuine_seams=12)
assert "same-family legal: 68" in sm and "legal with left==right phase: 56" in sm and "(0, 1) pairs 784 legal 0 min 3 max 32 sum 12544" in sm
cc = (L / "complement.log").read_text(); assert "rows 40 mismatches 0" in cc; F["complement"] = dict(rows=40, mismatches=0)
lk = (L / "linkcheck.log").read_text(); assert "links checked 374 missing 1" in lk; F["linkcheck"] = dict(links=374, missing=1)
ck = json.loads((L / "D2AS_checks_log.json").read_text()); F["checks"] = dict(n=len(ck["checks"]), all_ok=ck["all_ok"]); assert ck["all_ok"]
mg = {}
for fn in ("milp_groups_today.json", "milp_groups_H5.json"):
    p = L / fn
    if p.exists():
        for r in json.loads(p.read_text()): mg[r["name"]] = dict(obj=r["obj"], dual=r["dual_bound"], seconds=r["seconds"], status=r["status"], message=r["message"])
F["milp"] = mg
assert mg["Z4^3 k=4"]["obj"] == 36 and mg["Z8^2 k=4"]["obj"] == 28 and mg["H4 k=4"]["obj"] == 32 and mg["H4 k=5"]["obj"] == 48
json.dump(F, open(sys.argv[2], "w"), indent=1)
print("facts ok", len(F))
