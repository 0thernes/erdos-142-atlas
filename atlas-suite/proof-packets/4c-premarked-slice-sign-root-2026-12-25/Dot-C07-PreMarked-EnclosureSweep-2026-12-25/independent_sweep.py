
from pathlib import Path
from fractions import Fraction as Q
import math,json,hashlib,copy,sys
P=Path(__file__).parent
PROFILE=Path(sys.argv[1])
raw=PROFILE.read_bytes();assert hashlib.sha256(raw).hexdigest()=="911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b"
src=json.loads(raw);N=src["n"];U=src["unit"];L=Q(-1,2);R=Q(5,6);last=4*N//3
first=N//2+src["j_pre_start"];mark=N//2+src["j1"]
u=src["w_ord"][:first];v=src["w_ord"][1:first+1]
def append_piece(a,b,n):
    assert (b-a)%n==0
    slope=(b-a)//n
    for j in range(n):u.append(a+j*slope);v.append(a+(j+1)*slope)
for row in src["pre_knots_0"]:
    for a,b in zip(row,row[1:]):append_piece(a,b,src["pre_step"])
assert len(u)==mark
for a,b in zip(src["h_knots_0"],src["h_knots_0"][1:]):append_piece(a,b,src["step"])
u.extend([U]*(last-len(u)));v.extend([U]*(last-len(v)))
assert len(u)==len(v)==last
s1=[0];s2=[0];s3=[0]
for a,b in zip(u,v):
    s3.append(s3[-1]+4*s2[-1]+6*s1[-1]+3*a+b)
    s2.append(s2[-1]+3*s1[-1]+2*a+b)
    s1.append(s1[-1]+a+b)
def to_array(power):
    a={int(k):Q(v) for k,v in power.items()}
    return [a.get(i,Q(0)) for i in range(max(a,default=0)+1)]
def bernstein(power):
    a=to_array(power);b=[a[-1]]
    # Horner degree elevation for z on [0,1], independent conversion.
    for d in reversed(a[:-1]):
        n=len(b);b=[d+(Q(i,n)*b[i-1] if i else 0) for i in range(n+1)]
    return b
def ev(power,z):
    a=to_array(power);v=Q(0)
    for x in reversed(a):v=v*z+x
    return v
def check_chart(c):
    assert c["profile_sha256"]==hashlib.sha256(raw).hexdigest()
    ranges={};coeffs=0
    for key,rr in c["range_receipts"].items():
        n=bernstein(rr["numerator_power"]);d=bernstein(rr["denominator_power"]);coeffs+=len(n)+len(d)
        if max(d)<0:n=[-x for x in n];d=[-x for x in d]
        assert min(d)>0
        a=[x/y for x in (min(n),max(n)) for y in (min(d),max(d))]
        pair=(min(a),max(a));assert pair==tuple(map(Q,rr["range"]))
        ranges[key]=pair
    primitive={};cells=0
    def primitive_range(key,p):
        if "combined_range_refs" not in p:return ranges[key]
        rr=[ranges[x["range"]] if "range" in x else (Q(x["constant"]),Q(x["constant"])) for x in p["combined_range_refs"]]
        return min(x[0] for x in rr),max(x[1] for x in rr)
    def check_primitive(key,p):
        xl,xh=primitive_range(key,p);assert L<=xl<=xh<=R
        i=p["anchor_cell"];assert 0<=i<last;anchor=L+Q(i,N)
        j0=math.floor(N*(min(xl,anchor)-L));j1=min(last-1,math.floor(N*(max(xh,anchor)-L)))
        assert [j0,j1]==p["covered_cells"] and 0<=j0<=j1<last
        delta=v[i]-u[i]
        assert list(map(int,p["anchor_values"]))==[s1[i],s2[i],s3[i],u[i],delta]
        eps=max(max(Q(abs(u[j]-(u[i]+delta*(j-i))),U),Q(abs(v[j]-(u[i]+delta*(j+1-i))),U)) for j in range(j0,j1+1))
        dist=max(abs(xl-anchor),abs(xh-anchor));assert eps==Q(p["maxdev"]) and dist==Q(p["distance"])
        err=[eps*dist,eps*dist**2/2,eps*dist**3/6]
        assert err==list(map(Q,p["error_bounds"]))
        return err,j1-j0+1
    for k,p in c["primitive_receipts"].items():
        assert tuple(map(Q,p["parameter_range"]))==primitive_range(k,p)
        er,ncells=check_primitive(k,p);primitive[k]=er;cells+=ncells
    def E(node):
        if "constant" in node:
            v=Q(node["constant"]);assert v>=0;return v
        if "range_abs" in node:return max(map(abs,ranges[node["range_abs"]]))
        if "primitive" in node:return primitive[node["primitive"]][node["order"]-1]
        if "add" in node:return sum(map(E,node["add"]),Q(0))
        if "mul" in node:return math.prod(map(E,node["mul"]),start=Q(1))
        raise ValueError(node)
    error=E(c["error_expression"]);assert error==Q(c["error"])
    # Independently check every allowed removable endpoint division.
    def mul(a,b):
        r=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):r[i+j]+=x*y
        while len(r)>1 and r[-1]==0:r.pop()
        return r
    def strict_sign(b):return min(b)>0 or max(b)<0
    for record in c.get("removable_divisions",[]):
        a,b,r=record["dividend"],record["divisor"],record["quotient"]
        left=mul(mul(to_array(a["num"]),to_array(b["den"])),to_array(r["den"]))
        right=mul(mul(to_array(a["den"]),to_array(b["num"])),to_array(r["num"]))
        assert left==right
        db=bernstein(b["num"]);assert (min(db)>=0 and max(db)>0) or (max(db)<=0 and min(db)<0)
        assert strict_sign(bernstein(b["den"])) and strict_sign(bernstein(r["den"]))
    guards=0;weak=0
    for key,g in c["guard_certificates"].items():
        ser=tuple(sorted((int(k),v) for k,v in g["power"].items()))
        assert hashlib.sha256(repr(ser).encode()).hexdigest()==key
        b=bernstein(g["power"]);assert b==list(map(Q,g["bernstein"]));coeffs+=len(b)
        sb=[g["sign"]*v for v in b];assert min(sb)>=0 and max(sb)>0
        assert (min(sb)>0)==g["strict_on_closed"];weak+=min(sb)==0;guards+=1
    n=bernstein(c["numerator_power"]);d=bernstein(c["denominator_power"]);coeffs+=len(n)+len(d)
    if max(n)<0 and max(d)<0:n=[-x for x in n];d=[-x for x in d]
    assert n==list(map(Q,c["numerator_bernstein"])) and d==list(map(Q,c["denominator_bernstein"]))
    assert min(n)>0 and min(d)>0
    bound=Q(c["threshold"]);uniform=min(n)/max(d)+bound
    assert uniform==Q(c["uniform_lower"])>bound
    for z,actual in zip([Q(0),Q(1,2),Q(1)],c["actual_source_point_values"]):
        approx=ev(c["numerator_power"],z)/ev(c["denominator_power"],z)+error+bound
        assert abs(Q(actual)-approx)<=error
    i,cls,half=c["tier"],c["class"],c["half"]
    l,h=Q(c["normalized_left"]),Q(c["normalized_right"]);js=src["pre_tiers"][i][0];step=Q(10,2*src["j1"])
    assert 0<=i<47 and cls in (0,1) and half in (0,1) and 0<=l<h<=1
    assert Q(c["normalized_width"])==h-l and Q(c["left"])==Q(js,2*src["j1"])+(half+l)*step and Q(c["right"])==Q(js,2*src["j1"])+(half+h)*step
    assert c["gap_pre_achieved"]==(uniform>Q(137000,10**15))
    k=next(iter(c["primitive_receipts"]));bad=copy.deepcopy(c["primitive_receipts"][k]);bad["maxdev"]=str(Q(bad["maxdev"])+1)
    try:check_primitive(k,bad)
    except AssertionError:pass
    else:raise AssertionError("corrupt maxdev undetected")
    out={"status":"PASS","width":str(h-l),"tier":i,"class":cls,"half":half,"gap_pre_achieved":c["gap_pre_achieved"],"range_receipts":len(ranges),"geometry_guard_polynomials":guards,"weak_geometry_guards":weak,"primitive_receipts":len(primitive),"actual_affine_cells_checked_with_multiplicity":cells,"coefficient_checks":coeffs,"error_expression_verified":True,"error":str(error),"uniform_lower":str(uniform),"source_point_enclosures":3,"removable_endpoint_divisions_verified":len(c.get("removable_divisions",[])),"negative_controls_rejected":1,"scope":"certified premarked class-half-tier conservative source residual; not all C07"}
    return out

s=json.loads((P/"sweep.json").read_text(encoding="utf8"))
bins={(i,c,k):[] for i in range(47) for c in range(2) for k in range(2)}
replays=[]
for r in s["chart_receipts"]:
    f=P/r["file"];assert hashlib.sha256(f.read_bytes()).hexdigest()==r["sha256"]
    chart=json.loads(f.read_text(encoding="utf8"));out=check_chart(chart);out["file"]=r["file"];replays.append(out)
    l,h=Q(r["normalized_left"]),Q(r["normalized_right"])
    assert Q(out["width"])==h-l and (out["tier"],out["class"],out["half"])==(r["tier"],r["class"],r["half"])
    bins[(r["tier"],r["class"],r["half"])].append((l,h,r["gap_pre_achieved"]))
    if len(replays)%16==0:print("independently checked",len(replays),flush=True)
rows=[]
for (i,c,k),charts in bins.items():
    pos=Q(0);total=Q(0);strong=Q(0);gaps=[]
    for l,h,g in sorted(charts):
        assert l>=pos
        if l>pos:gaps.append((pos,l))
        total+=h-l;pos=h
        strong+=(h-l) if g else 0
    if pos<1:gaps.append((pos,Q(1)))
    rows.append({"tier":i,"class":c,"half":k,"coverage":str(total),"gap_pre_coverage":str(strong),"complement":[list(map(str,g)) for g in gaps]})
weighted=sum((Q(row["coverage"]) for row in rows),Q(0))/188
assert weighted==Q(s["weighted_class_half_tier_fraction"])
overall={"status":"PASS","charts":len(replays),"class_half_tiers":188,"completed_class_half_tiers":sum(Q(row["coverage"])==1 for row in rows),"completed_tiers_both_classes":sum(all(Q(row["coverage"])==1 for row in rows if row["tier"]==i) for i in range(47)),"coverage_fraction":str(weighted),"gap_pre_coverage_fraction":str(sum((Q(row["gap_pre_coverage"]) for row in rows),Q(0))/188),"class_0_coverage":str(sum((Q(row["coverage"]) for row in rows if row["class"]==0),Q(0))/94),"class_1_coverage":str(sum((Q(row["coverage"]) for row in rows if row["class"]==1),Q(0))/94),"smallest_uniform_residual":str(min(Q(x["uniform_lower"]) for x in replays)),"largest_primitive_error":str(max(Q(x["error"]) for x in replays)),"geometry_guard_polynomial_count":sum(x["geometry_guard_polynomials"] for x in replays),"primitive_receipts":sum(x["primitive_receipts"] for x in replays),"actual_affine_cell_checks":sum(x["actual_affine_cells_checked_with_multiplicity"] for x in replays),"coefficient_checks":sum(x["coefficient_checks"] for x in replays),"source_point_enclosures":sum(x["source_point_enclosures"] for x in replays),"negative_controls_rejected":sum(x["negative_controls_rejected"] for x in replays),"removable_endpoint_divisions_verified":sum(x["removable_endpoint_divisions_verified"] for x in replays),"rows":rows,"chart_replays":replays}
(P/"independent-replay.json").write_text(json.dumps(overall,indent=2)+"\n",encoding="utf8",newline="\n")
print({k:v for k,v in overall.items() if k not in ("rows","chart_replays","smallest_uniform_residual","largest_primitive_error")})
