
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,math
P=Path(__file__).parent
cs=json.loads((P/"boundary-certificate.json").read_text(encoding="utf8"))
assert len(cs)==2
assert Q(cs[0]["right"])==Q(cs[1]["left"])==Q(cs[0]["b_root"])
assert Q(cs[0]["residual_at_endpoints_and_midpoint"][-1])==Q(cs[1]["residual_at_endpoints_and_midpoint"][0])
def inverse(power,b,sg,strict):
    a={int(k):Q(v) for k,v in power.items()};b=list(map(Q,b));n=len(b)-1
    restored=[sum((b[i]*math.comb(n,i)*math.comb(n-i,k-i)*(-1)**(k-i) for i in range(k+1)),Q(0)) for k in range(n+1)]
    assert restored==[a.get(k,Q(0)) for k in range(n+1)]
    sb=[sg*x for x in b]
    assert all(x>=0 for x in sb) and any(x>0 for x in sb)
    assert (all(x>0 for x in sb))==strict
    return len(b)
res=[]
for c,f in zip(cs,["guards-left.json","guards-right.json"]):
    data=json.loads((P/f).read_text(encoding="utf8"))
    count=weak=0
    for k,g in data.items():
        key=tuple(sorted((int(j),v) for j,v in g["power"].items()))
        assert hashlib.sha256(repr(key).encode()).hexdigest()==k
        count+=inverse(g["power"],g["bernstein"],g["sign"],g["strict_on_closed"])
        weak+=not g["strict_on_closed"]
    for name in ["numerator","denominator"]:
        count+=inverse(c[name+"_power"],c[name+"_bernstein"],1,True)
    lower=min(map(Q,c["numerator_bernstein"]))/max(map(Q,c["denominator_bernstein"]))+Q(c["threshold"])
    assert lower==Q(c["exact_uniform_lower"])>Q(1,10**8)
    for z,target in zip([Q(0),Q(1,2),Q(1)],c["residual_at_endpoints_and_midpoint"]):
        ev=lambda p:sum(Q(v)*z**int(k) for k,v in p.items())
        assert ev(c["numerator_power"])/ev(c["denominator_power"])+Q(c["threshold"])==Q(target)
    res.append({"side":c["side"],"unique_guards":len(data),"weak_only_guard_polynomials":weak,"coefficients":count,"point_identities":3})
print(res)
(P/"independent-replay.json").write_text(json.dumps({"status":"PASS","adjacent_shared_endpoint_exact":True,"both_uniform_residuals_gt":"1/100000000","sides":res},indent=2)+"\n",encoding="utf8",newline="\n")
