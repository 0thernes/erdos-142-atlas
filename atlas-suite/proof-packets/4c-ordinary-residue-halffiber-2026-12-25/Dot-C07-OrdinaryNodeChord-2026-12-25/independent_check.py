
from pathlib import Path
from fractions import Fraction as Q
import json,math,hashlib,sys
P=Path(__file__).parent
PROFILE=Path(sys.argv[1])
raw=PROFILE.read_bytes();data=json.loads(raw)
nodes=json.loads((P/"node-replay.json").read_text(encoding="utf8"));c=json.loads((P/"ordinary-continuum.json").read_text(encoding="utf8"))
assert hashlib.sha256(raw).hexdigest()==nodes["profile_sha256"]==c["profile_sha256"]
W=data["w_ord"];N=data["n"];unit=data["unit"];L=Q(-1,2);R=Q(5,6);last=4*N//3;B=Q(N,2*data["j1"]);g=B-Q(N,2*data["j0"]);k=Q(data["kappa"]);lam=Q(data["lam"]);aux=Q(data["aux"]);km=k/(4*lam*g)
first=N//2+data["j_pre_start"]
u=list(W[:first]);v=list(W[1:first+1])
def app(a,b,n):
    assert (b-a)%n==0;d=(b-a)//n
    for j in range(n):u.append(a+j*d);v.append(a+(j+1)*d)
for pk in data["pre_knots_0"]:
    for a,b in zip(pk,pk[1:]):app(a,b,data["pre_step"])
for a,b in zip(data["h_knots_0"],data["h_knots_0"][1:]):app(a,b,data["step"])
u.extend([unit]*(last-len(u)));v.extend([unit]*(last-len(v)))
S=[0]
for a,b in zip(u,v):S.append(S[-1]+a+b)
sl=[Q((b-a)*N,unit) for a,b in zip(u,v)];assert min(sl)>=0
assert max(sl)==Q(nodes["maximum_profile_slope"])
jumps=[(L+Q(i,N),Q(u[i]-v[i-1],unit)) for i in range(1,last) if u[i]!=v[i-1]]
assert len(jumps)==48
def Pval(x):
    i,t=divmod(N*(x-L),1);i=int(i)
    if i==last:
        assert t==0;return Q(S[-1],2*N*unit)
    assert 0<=i<last
    return (S[i]+2*u[i]*t+(v[i]-u[i])*t*t)/(2*N*unit)
def Wside(x,sgn):
    i,t=divmod(N*(x-L),1);i=int(i)
    if t==0 and sgn<0 and i>0:return Q(v[i-1],unit)
    if i==last:return Q(v[-1],unit)
    return (u[i]+(v[i]-u[i])*t)/unit
def ev(a,x):
    v0=Q(0)
    for c0 in reversed(a):v0=v0*x+c0
    return v0
def bern(a,l,h):
    b=[a[-1]]
    for cc in reversed(a[:-1]):
        n=len(b);b=[cc+(Q(n-i,n)*l*b[i] if i<n else 0)+(Q(i,n)*h*b[i-1] if i else 0) for i in range(n+1)]
    return b
def prod(a,b):
    q=[x*y for x in a for y in b];return min(q),max(q)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def bounds(l,h):
    assert L<=l<=h<=R
    i=min(last-1,max(0,math.floor((l-L)*N)));j=min(last-1,max(0,math.floor((h-L)*N)))
    values=u[i:j+1]+v[i:j+1]
    return Q(min(values),unit),Q(max(values),unit),min(sl[i:j+1]),max(sl[i:j+1])
def arg(a,b,l,h):
    return min(a*l+b,a*h+b),max(a*l+b,a*h+b)
charts=[];guard_count=0;bern_count=0
for r in c["geometry_charts"]:
    z={"l":Q(r["left"]),"h":Q(r["right"]),"C":list(map(Q,r["static_power"])),"base":[tuple(map(Q,row)) for row in r["base_affine_terms"]],"mem":[tuple(map(Q,row)) for row in r["memory_affine_terms"]],"curv":tuple(map(Q,r["curvature"]))}
    for gg in r["geometry_guards"]:
        b=bern(list(map(Q,gg["power"])),z["l"],z["h"]);guard_count+=1;bern_count+=len(b)
        assert min(b)>0 if gg["strict"] else min(b)>=0 and max(b)>0
    charts.append(z)
assert charts[0]["l"]==L and charts[-1]["h"]==Q(data["j_pre_start"],N)
assert all(a["h"]==b["l"] for a,b in zip(charts,charts[1:]))
def curv(chart,l,h):
    a=chart["C"];d=[i*(i-1)*a[i] for i in range(2,len(a))] or [Q(0)]
    b=bern(d,l,h);r=(min(b),max(b))
    for a,b,w in chart["base"]:
        if a:
            _,_,s,t=bounds(*arg(a,b,l,h));r=add(r,prod((w*a*a,),(s,t)))
    for a,b,w in chart["mem"]:
        if a:
            p,q,s,t=bounds(*arg(a,b,l,h))
            v0=add(prod((2*a,),(p,q)),prod((l,h),(a*a*s,a*a*t)))
            r=add(r,prod((km*w,),v0))
    return r
for chart in charts:assert curv(chart,chart["l"],chart["h"])==chart["curv"]
def value(chart,x):
    return ev(chart["C"],x)+sum(w*Pval(a*x+b) for a,b,w in chart["base"])+km*x*sum(w*Pval(a*x+b) for a,b,w in chart["mem"])
def der(chart,x,sgn):
    a=chart["C"];out=ev([i*a[i] for i in range(1,len(a))] or [Q(0)],x)
    out+=sum(w*a*Wside(a*x+b,sgn*(1 if a>0 else -1)) for a,b,w in chart["base"] if a)
    out+=km*sum(w*(Pval(a*x+b)+(x*a*Wside(a*x+b,sgn*(1 if a>0 else -1)) if a else 0)) for a,b,w in chart["mem"])
    return out
events={x["h"] for x in charts[:-1]}
for chart in charts:
    for a,b,w in chart["base"]+chart["mem"]:
        if a:
            for j,_ in jumps:
                x=(j-b)/a
                if chart["l"]<x<chart["h"]:events.add(x)
replayed=[]
for x in sorted(events):
    left=next(z for z in charts if z["l"]<x<=z["h"]);right=next(z for z in charts if z["l"]<=x<z["h"])
    assert value(left,x)==value(right,x)
    replayed.append((x,der(right,x,1)-der(left,x,-1)))
assert replayed==[tuple(map(Q,row)) for row in c["actual_derivative_events"]]
vals=json.loads((P/"node-floors.json").read_text(encoding="utf8"))
assert hashlib.sha256(json.dumps(vals,separators=(",",":")).encode()).hexdigest()==nodes["node_floor_values_sha256"]
hh=hashlib.sha256();ci=0
for i,val in enumerate(vals):
    x=L+Q(i,N)
    while x>charts[ci]["h"]:ci+=1
    a=value(charts[ci],x);assert math.floor(a*unit/aux)==val
    hh.update((str(a)+"\n").encode())
assert hh.hexdigest()==c["source_exact_node_values_sha256"]==nodes["source_exact_node_values_sha256"]
jumpcell={}
for x,j in replayed:
    v0=(x-L)*N
    if j>0 and v0.denominator!=1:
        i=math.floor(v0);jumpcell[i]=jumpcell.get(i,Q(0))+j
ci=0;minslack=None;fails=[]
for i in range(len(W)-1):
    l=L+Q(i,N);h=l+Q(1,N)
    while charts[ci]["h"]<=l and ci+1<len(charts):ci+=1
    use=[ch for ch in charts[ci:] if ch["l"]<h and ch["h"]>l]
    cap=max(Q(0),*(ch["curv"][1] for ch in use))
    gain=min(Q(aux*vals[j]-lam*W[j],unit) for j in (i,i+1))
    loss=cap/(8*N*N)+jumpcell.get(i,Q(0))/(4*N)
    slack=gain-loss
    if slack<=0:fails.append(i)
    if minslack is None or slack<minslack[0]:minslack=(slack,i)
assert not fails and minslack==(Q(c["minimum_slack"]),c["minimum_slack_cell"])
# Negative controls for geometry and exact node bind.
assert not (charts[0]["curv"][1]-1==curv(charts[0],charts[0]["l"],charts[0]["h"])[1])
assert math.floor(value(charts[0],L)*unit/aux)!=vals[0]+1
res={"status":"PASS","source_exact_node_values_sha256":hh.hexdigest(),"ordinary_nodes":len(vals),"ordinary_cells":len(W)-1,"geometry_charts":len(charts),"geometry_guard_polynomials":guard_count,"geometry_bernstein_coefficients":bern_count,"actual_derivative_events":len(replayed),"upward_derivative_events":sum(v>0 for _,v in replayed),"maximum_upward_jump":str(max(v for _,v in replayed)),"minimum_chord_slack":str(minslack[0]),"minimum_chord_slack_cell":minslack[1],"failed_cells":0,"negative_controls_rejected":2}
(P/"independent-replay.json").write_text(json.dumps(res,indent=2)+"\n",encoding="utf8",newline="\n")
print(res)
