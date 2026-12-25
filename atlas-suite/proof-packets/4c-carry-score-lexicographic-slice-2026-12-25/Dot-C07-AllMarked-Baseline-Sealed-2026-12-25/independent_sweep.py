
from pathlib import Path
from fractions import Fraction as Q
import subprocess,sys,json,hashlib
P=Path(__file__).parent
s=json.loads((P/"sweep.json").read_text(encoding="utf8"))
replays=[];bins={(i,c):[] for i in range(24) for c in range(2 if i<7 else 1)}
for r in s["chart_receipts"]:
    f=P/r["file"];assert hashlib.sha256(f.read_bytes()).hexdigest()==r["sha256"]
    res=subprocess.run([sys.executable,"-X","utf8",str(P/"independent_chart.py"),str(f),sys.argv[1]],capture_output=True,text=True,encoding="utf8")
    assert res.returncode==0,(r["file"],res.stderr[:1000])
    out=json.loads(res.stdout);out["file"]=r["file"];replays.append(out)
    l,h=Q(r["normalized_left"]),Q(r["normalized_right"])
    assert Q(out["width"])==h-l and (out["bin"],out["class"])==(r["bin"],r["class"])
    bins[(r["bin"],r["class"])].append((l,h,r["gap_mark_achieved"]))
    print("independently checked",r["file"],flush=True)
def coverage(chart):
    pos=Q(0);total=Q(0);gaps=[]
    for l,h,_ in sorted(chart):
        assert l>=pos
        if l>pos:gaps.append((pos,l))
        total+=h-l;pos=h
    if pos<1:gaps.append((pos,Q(1)))
    return total,gaps
rows=[]
for (i,c),charts in bins.items():
    total,gaps=coverage(charts);strong=sum((h-l for l,h,ok in charts if ok),Q(0))
    rows.append({"bin":i,"class":c,"coverage":str(total),"gap_mark_coverage":str(strong),"complement":[list(map(str,g)) for g in gaps]})
weighted=sum((Q(row["coverage"]) for row in rows),Q(0))/31
assert weighted==Q(s["weighted_class_fraction"])
# physical parameter measure counting both classes separately: shared phase representative applies to both.
both_weighted=sum((Q(row["coverage"])*(2 if row["bin"]>=7 else 1) for row in rows),Q(0))/48
full_bins=sum(all(Q(row["coverage"])==1 for row in rows if row["bin"]==i) for i in range(24))
overall={"status":"PASS","charts":len(replays),"distinct_class_intervals":31,"completed_class_intervals":sum(Q(row["coverage"])==1 for row in rows),"complete_parameter_bins_both_classes":full_bins,"weighted_unique_class_interval_coverage":str(weighted),"weighted_both_class_parameter_coverage":str(both_weighted),"gap_mark_unique_class_interval_coverage":str(sum((Q(row["gap_mark_coverage"]) for row in rows),Q(0))/31),"gap_mark_both_class_parameter_coverage":str(sum((Q(row["gap_mark_coverage"])*(2 if row["bin"]>=7 else 1) for row in rows),Q(0))/48),"smallest_uniform_residual":str(min(Q(x["uniform_lower"]) for x in replays)),"largest_primitive_error":str(max(Q(x["error"]) for x in replays)),"geometry_guard_polynomial_count":sum(x["geometry_guard_polynomials"] for x in replays),"primitive_receipts":sum(x["primitive_receipts"] for x in replays),"actual_affine_cell_checks":sum(x["actual_affine_cells_checked_with_multiplicity"] for x in replays),"coefficient_checks":sum(x["coefficient_checks"] for x in replays),"source_point_enclosures":sum(x["source_point_enclosures"] for x in replays),"negative_controls_rejected":sum(x["negative_controls_rejected"] for x in replays),"rows":rows,"chart_replays":replays}
(P/"independent-replay.json").write_text(json.dumps(overall,indent=2)+"\n",encoding="utf8",newline="\n")
print({k:v for k,v in overall.items() if k not in ("rows","chart_replays","smallest_uniform_residual","largest_primitive_error")})
