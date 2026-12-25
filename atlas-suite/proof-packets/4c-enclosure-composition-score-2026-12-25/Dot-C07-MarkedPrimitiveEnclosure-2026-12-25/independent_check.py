
from pathlib import Path
from fractions import Fraction as Q
import math,json,hashlib,copy,sys
P=Path(__file__).parent
PROFILE=Path(sys.argv[1])
c=json.loads((P/"certificate.json").read_text(encoding="utf8"))
raw=PROFILE.read_bytes();assert hashlib.sha256(raw).hexdigest()==c["profile_sha256"]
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
ranges={};coeffs=0
for key,rr in c["range_receipts"].items():
    n=bernstein(rr["numerator_power"]);d=bernstein(rr["denominator_power"]);coeffs+=len(n)+len(d)
    if max(d)<0:n=[-x for x in n];d=[-x for x in d]
    assert min(d)>0
    a=[x/y for x in (min(n),max(n)) for y in (min(d),max(d))]
    pair=(min(a),max(a));assert pair==tuple(map(Q,rr["range"]))
    ranges[key]=pair
primitive={};cells=0
def check_primitive(key,p):
    xl,xh=ranges[key];assert L<=xl<=xh<=R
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
    assert tuple(map(Q,p["parameter_range"]))==ranges[k]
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
assert Q(c["normalized_width"])==1 and Q(c["left"])==Q(259,82808) and Q(c["right"])==Q(37,10351)
k=next(iter(c["primitive_receipts"]));bad=copy.deepcopy(c["primitive_receipts"][k]);bad["maxdev"]=str(Q(bad["maxdev"])+1)
try:check_primitive(k,bad)
except AssertionError:pass
else:raise AssertionError("corrupt maxdev undetected")
out={"status":"PASS","coverage_fraction":"1","range_receipts":len(ranges),"geometry_guard_polynomials":guards,"weak_geometry_guards":weak,"primitive_receipts":len(primitive),"actual_affine_cells_checked_with_multiplicity":cells,"coefficient_checks":coeffs,"error_expression_verified":True,"error":str(error),"uniform_lower":str(uniform),"source_point_enclosures":3,"negative_controls_rejected":1,"scope":"full marked interval7 conservative source residual; not all C07"}
(P/"independent-replay.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print({k:v for k,v in out.items() if k not in ["error","uniform_lower"]})
