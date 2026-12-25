
from pathlib import Path
import hashlib,json,math
from fractions import Fraction as Q
P=Path(__file__).parent
c=json.loads((P/"certificate.json").read_text(encoding="utf8"))
gs=json.loads((P/"guard-certificates.json").read_text(encoding="utf8"))
def independently_check(power,claimed,sign):
    a={int(k):Q(v) for k,v in power.items()}
    b=list(map(Q,claimed));n=len(b)-1
    # Independently convert Bernstein basis back into the monomial basis.
    restored=[sum((b[i]*math.comb(n,i)*math.comb(n-i,k-i)*(-1)**(k-i) for i in range(k+1)),Q(0)) for k in range(n+1)]
    assert restored==[a.get(k,Q(0)) for k in range(n+1)]
    assert all(sign*x>0 for x in b)
    return len(b)
count=0
for k,g in gs.items():
    key=tuple(sorted((int(j),v) for j,v in g["power"].items()))
    assert hashlib.sha256(repr(key).encode()).hexdigest()==k
    count+=independently_check(g["power"],g["bernstein"],g["sign"])
for name in ["numerator","denominator"]:
    count+=independently_check(c[name+"_power"],c[name+"_bernstein"],1)
# Exact three source crosschecks independent of Bernstein conversion.
for z,target in zip([Q(0),Q(1,2),Q(1)],c["residual_at_endpoints_and_midpoint"]):
    ev=lambda p:sum(Q(v)*z**int(k) for k,v in p.items())
    assert ev(c["numerator_power"])/ev(c["denominator_power"])+Q(c["threshold"])==Q(target)
bad=list(c["numerator_bernstein"]);bad[3]=str(-Q(bad[3]))
try:independently_check(c["numerator_power"],bad,1)
except AssertionError:pass
else:raise AssertionError("mutated numerator not caught")
bad=dict(c["denominator_power"]);bad["0"]=str(Q(bad["0"])+1)
try:independently_check(bad,c["denominator_bernstein"],1)
except AssertionError:pass
else:raise AssertionError("mutated denominator not caught")
# Lean checks the final power-to-Bernstein identity using a common positive
# denominator and the inverse Bernstein-to-power integer conversion.
lines=["import Std","set_option maxHeartbeats 0","namespace C07Bernstein",""]
names=[]
for name in ["numerator","denominator"]:
    a={int(k):Q(v) for k,v in c[name+"_power"].items()}
    b=list(map(Q,c[name+"_bernstein"]));n=len(b)-1
    D=math.lcm(*(x.denominator for x in list(a.values())+b))
    ai=[int(a.get(k,Q(0))*D) for k in range(n+1)]
    bi=[int(x*D) for x in b]
    for k in range(n+1):
        ident=f"{name}_power_{k}";names.append(ident)
        terms=[f"({bi[i]} : Int) * ({math.comb(n,i)*math.comb(n-i,k-i)*(-1)**(k-i)} : Int)" for i in range(k+1)]
        lines += [f"theorem {ident} : ({ai[k]} : Int) = "+" + ".join(terms)+" := by decide"]
        ident=f"{name}_sign_{k}";names.append(ident)
        lines += [f"theorem {ident} : (0 : Int) < {bi[k]} := by decide"]
    ident=f"{name}_scale";names.append(ident);lines += [f"theorem {ident} : (0 : Int) < {D} := by decide"]
lines += ["#print axioms "+name for name in names]+["end C07Bernstein",""]
(P/"BernsteinCheck.lean").write_text("\n".join(lines),encoding="utf8",newline="\n")
lo=min(map(Q,c["numerator_bernstein"]))/max(map(Q,c["denominator_bernstein"]))+Q(c["threshold"])
assert lo>Q(1,10**8)
r={"uniform_exact_lower_bound":str(lo),"uniform_residual_gt":"1/100000000","status":"PASS","unique_guard_polynomials":len(gs),"guard_sign_calls":sum(x["calls"] for x in gs.values()),"bernstein_coefficients_checked":count,"source_point_identities_checked":3,"negative_controls_rejected":2,"lean_integer_checks_generated":len(names),"scope":"independent inverse-basis identity/sign checker; does not independently bind the full source geometry or formalize the Bernstein basis theorem"}
(P/"independent-replay.json").write_text(json.dumps(r,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps(r))
