
from fractions import Fraction as Q
from pathlib import Path
import hashlib,subprocess,importlib.util,tempfile,json,sys,math,collections,os,traceback
from sympy.polys.fields import field
from sympy import QQ, Poly, Symbol, Rational
import time
P=Path(__file__).parent
PROFILE=Path(sys.argv[1])
source_id="84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b"
profile_id="911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b"
blob=subprocess.check_output(["gh","api","repos/ZachL111/erdos-142/contents/two-regime-tower/verify.py?ref=98fc98548185f391bccb8c0db36ca92de371645b","-H","Accept: application/vnd.github.raw+json"])
assert hashlib.sha256(blob).hexdigest()==source_id
data_raw=PROFILE.read_bytes()
assert hashlib.sha256(data_raw).hexdigest()==profile_id
data=json.loads(data_raw)
F,X=field("z",QQ)
checks=collections.Counter()

poly_guards={}
sign_cache={}
sample=Q(1,2)
Z=Symbol("z")
def frac(v):return Q(int(v.numerator),int(v.denominator))
def pp(p):
    out=tuple(frac(p.to_dict().get((i,),QQ.zero)) for i in range(p.degree()+1))
    return out
def horner(a,x):
    v=Q(0)
    for c in reversed(a):v=v*x+c
    return v
def normalized(a):
    scale=abs(next(x for x in a if x))
    return tuple(x/scale for x in a)
def sign_poly(p,strict=True):
    if not p:return 0
    if p in sign_cache:
        key,sg=sign_cache[p]
    else:
        a=normalized(pp(p))
        value=horner(a,sample)
        if not value:raise ArithmeticError("sample on event")
        sg=1 if value>0 else -1
        key=tuple(sg*x for x in a)
        sign_cache[p]=key,sg
    if key not in poly_guards:poly_guards[key]=[strict,0]
    poly_guards[key][0]|=strict
    poly_guards[key][1]+=1
    return sg
def bern_on(a,l,h):
    n=len(a)-1;w=h-l
    # exact translation to local parameter
    b=[w**j*sum((a[k]*math.comb(k,j)*l**(k-j) for k in range(j,n+1)),Q(0)) for j in range(n+1)]
    return [sum((b[k]*Q(math.comb(i,k),math.comb(n,k)) for k in range(i+1)),Q(0)) for i in range(n+1)]
def guard_valid(a,l,h,strict):
    b=bern_on(a,l,h)
    return min(b)>0 if strict else min(b)>=0 and max(b)>0
def polys_roots(a,l,h):
    if len(a)==1:return []
    if len(a)==2:
        root=-a[0]/a[1]
        return [(root,root)] if l<=root<=h else []
    poly=Poly.from_dict({(i,):Rational(x.numerator,x.denominator) for i,x in enumerate(a)},Z)
    ints=poly.intervals(eps=Rational(1,2**55),inf=Rational(l.numerator,l.denominator),sup=Rational(h.numerator,h.denominator))
    return [(Q(int(u.p),int(u.q)),Q(int(v.p),int(v.q))) for ((u,v),_) in ints]
def maximal_bounds(l,h):
    events=[];margin=Q(1,2**55)
    # Linear constraints first, then higher-degree.
    for a,(strict,count) in sorted(poly_guards.items(),key=lambda it:len(it[0])):
        if guard_valid(a,l,h,strict):continue
        roots=polys_roots(a,l,h)
        for u,v in roots:
            if u<=sample<=v:raise ArithmeticError("sample root/sliver")
            if v<sample:
                q=v+margin if strict and u==v else v
                if q>l:
                    events.append({"side":"left","isolator":[str(u),str(v)],"strict":strict,"power":list(map(str,a))})
                    l=q
            elif u>sample:
                q=u-margin if strict and u==v else u
                if q<h:
                    events.append({"side":"right","isolator":[str(u),str(v)],"strict":strict,"power":list(map(str,a))})
                    h=q
        assert l<sample<h
    # Bernstein sufficiency can fail even when true sign is fixed. Shrink around sample until all guards certified.
    for it in range(20):
        fails=[a for a,(strict,count) in poly_guards.items() if not guard_valid(a,l,h,strict)]
        if not fails:return l,h,events,it
        l=(l+sample)/2;h=(h+sample)/2
    raise ArithmeticError("Bernstein guard not certified")
def sign(r, strict=True):
    checks["rational_signs"]+=1
    if not r:return 0
    return sign_poly(r.numer,strict=strict)*sign_poly(r.denom,strict=True)
def lift(other):
    return other.v if isinstance(other,S) else F(other)
class S:
    def __init__(self,value):self.v=lift(value)
    def __add__(self,o):return S(self.v+lift(o))
    __radd__=__add__
    def __sub__(self,o):return S(self.v-lift(o))
    def __rsub__(self,o):return S(lift(o)-self.v)
    def __mul__(self,o):return S(self.v*lift(o))
    __rmul__=__mul__
    def __neg__(self):return S(-self.v)
    def __truediv__(self,o):
        ov=lift(o); assert sign(ov)!=0; checks["division_guards"]+=1
        return S(self.v/ov)
    def __rtruediv__(self,o):
        assert sign(self.v)!=0;checks["division_guards"]+=1
        return S(lift(o)/self.v)
    def __pow__(self,k):
        if k<0:assert sign(self.v)!=0
        return S(self.v**k)
    def __eq__(self,o):
        if not self.v-lift(o):return True
        assert sign(self.v-lift(o),strict=False)!=0
        return False
    def __lt__(self,o):return sign(self.v-lift(o),strict=False)<0
    def __le__(self,o):return sign(self.v-lift(o),strict=False)<=0
    def __gt__(self,o):return sign(self.v-lift(o),strict=False)>0
    def __ge__(self,o):return sign(self.v-lift(o),strict=False)>=0
    def __ne__(self,o):return not self==o
    def __hash__(self):
        if self.v.numer.degree()==0 and self.v.denom.degree()==0:return hash(self.at(Q(0)))
        return hash(self.v)
    def __abs__(self):return -self if self<0 else self
    def __divmod__(self,o):
        r=self/o; k=math.floor(r.at(sample))
        assert r>=k and r<k+1
        checks["primitive_cell_guards"]+=1
        return Q(k),self-k*o
    def at(self,z):
        return frac(self.v.numer.evaluate(F.ring.gens[0],QQ(z.numerator,z.denominator)))/frac(self.v.denom.evaluate(F.ring.gens[0],QQ(z.numerator,z.denominator)))
    def __repr__(self):return str(self.v)

LAM=Q(data["lam"]);AUX=Q(data["aux"]);assert AUX-LAM==Q(82,10**12)
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"verify.py";f.write_bytes(blob)
    spec=importlib.util.spec_from_file_location("source",f);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    W=data["w_ord"];u,v=A.build_cell_endpoints(W,data["pre_knots_0"],data["h_knots_0"])
    sums,s2,s3,diff,at=A.primitives_cells(u,v)
    qc=A.cubic_Q_constants();r=A.r;B=A.B;g=A.g;k=A.kappa;L=A.L
    def layout(x):
        AA,U,D,E,_=A.edges_sigma(x,B,Q(0),Q(0),Q(0),1)
        tp=min(r,U);E0=min(r,E)
        d1=tp-AA;d2=tp**2-AA**2;d3=tp**3-AA**3;d4=tp**4-AA**4
        poly_F=A.p1*(d2-r*r+E0**2)/2+A.p2*(d3-r**3+E0**3)/3+A.p3*(d4-r**4+E0**4)/4
        low_Q=A.qint_cubic(AA,tp,qc);abs_l=A.abs_int_exact(AA,tp)
        m3_low=qc["m3_0"]*d1+qc["m3_1"]*d2/2+qc["m3_2"]*d3/3
        m4_low=qc["m4_0"]*d1+qc["m4_1"]*d2/2
        m5_low=qc["m5"]*d1
        if x<=0:
            hi_Q=m3_hi=m4_hi=m5_hi=Q(0)
            chi=A.chi_int_pos(AA,U,-k*x,A.c_chi0_p,A.c_chi1_p)/2 if U>r else Q(0)
            mix=A.eps_pos*abs_l*k*k*(-x)/2;cub=Q(0)
        else:
            if E0<r:
                hd1=r-E0;hd2=r*r-E0**2;hd3=r**3-E0**3
                hi_Q=A.qint_cubic(E0,r,qc)
                mix_hi=A.eps_pos*A.abs_int_exact(E0,r)
                m3_hi=qc["m3_0"]*hd1+qc["m3_1"]*hd2/2+qc["m3_2"]*hd3/3
                m4_hi=qc["m4_0"]*hd1+qc["m4_1"]*hd2/2
                m5_hi=qc["m5"]*hd1
            else:
                hi_Q=m3_hi=m4_hi=m5_hi=mix_hi=Q(0)
            chi=(A.chi_int_neg(AA,U,k*x,A.c_chi0_m,A.c_chi1_m)/2 if AA<r else Q(0))+(A.chi_int_pos(E,D,2*k*x,A.c_chi0_p,A.c_chi1_p)/4 if D>r and E<r+2*k*x/A.beta else Q(0))
            mix=(A.eps_neg*abs_l+mix_hi)*k*k*x/2
            cub=qc["c_cub"]*d3*k**3*x/6
        C=k*k*x*poly_F/(4*LAM)-(low_Q/2+hi_Q)*k*k*x*x+k**3*x**3*(m3_low/2-2*m3_hi)-k**4*x**4*(m4_low/2+4*m4_hi)+k**5*x**5*(m5_low/2-8*m5_hi)-chi-mix-cub
        base=[(U,Q(1,2)),(AA,-Q(1,2)),(D,Q(1,4)),(E,-Q(1,4))]
        memory=[(g*tp+A.lo,Q(1)),(g*AA+A.lo,-Q(1)),(g*r+A.lo,-Q(1)),(g*E0+A.lo,Q(1))]
        return C,base,memory
    def polynomial(x):
        f=lift(x);assert f.denom.degree()==0
        return tuple(q/frac(f.denom.to_dict()[(0,)]) for q in pp(f.numer))
    def affine_terms(data):
        acc={}
        for x,w in data:
            p=polynomial(x);assert len(p)<=2
            b=p[0];a=p[1] if len(p)>1 else Q(0)
            acc[a,b]=acc.get((a,b),Q(0))+w
        return [(a,b,w) for (a,b),w in acc.items() if w]
    end=Q(A.j_pre_start,A.n)
    gaps=[(L,end)];charts=[]
    while gaps:
        gl,gh=gaps.pop();sample=(gl+gh)/2;checks.clear();poly_guards.clear();sign_cache.clear()
        C,base,mem=layout(S(X));l,h,events,shrink=maximal_bounds(gl,gh)
        assert shrink==0
        pol=polynomial(C);bt=affine_terms(base);mt=affine_terms(mem)
        charts.append({"l":l,"h":h,"C":pol,"base":bt,"mem":mt,"guards":[(a,strict) for a,(strict,calls) in poly_guards.items()]})
        if l>gl:gaps.append((gl,l))
        if h<gh:gaps.append((h,gh))
        assert len(charts)<100
    charts.sort(key=lambda c:c["l"])
    assert charts[0]["l"]==L and charts[-1]["h"]==end
    assert all(x["h"]==y["l"] for x,y in zip(charts,charts[1:]))
    print("geometry charts",len(charts),flush=True)
    slopes=[Q((b-a)*A.n,A.unit) for a,b in zip(u,v)]
    assert min(slopes)>=0
    jumps=[(L+Q(i,A.n),Q(u[i]-v[i-1],A.unit)) for i in range(1,A.last) if u[i]!=v[i-1]]
    assert len(jumps)==48
    def interval_arg(a,b,l,h):
        return min(a*l+b,a*h+b),max(a*l+b,a*h+b)
    def profile_bounds(l,h):
        assert L<=l<=h<=A.R
        # Include the full boundary cells for conservative exact slope and value ranges.
        j0=min(A.last-1,max(0,math.floor((l-L)*A.n)))
        j1=min(A.last-1,max(0,math.floor((h-L)*A.n)))
        vals=u[j0:j1+1]+v[j0:j1+1];sls=slopes[j0:j1+1]
        return Q(min(vals),A.unit),Q(max(vals),A.unit),min(sls),max(sls)
    def mulint(a,b):
        vals=[x*y for x in a for y in b];return min(vals),max(vals)
    def addint(a,b):return a[0]+b[0],a[1]+b[1]
    km=k/(4*LAM*g)
    def curvature(c,l,h):
        cp=c["C"];sec=[Q(i*(i-1))*cp[i] for i in range(2,len(cp))] or [Q(0)]
        b=bern_on(sec,l,h);out=(min(b),max(b))
        for a,b,w in c["base"]:
            if not a:continue
            _,_,mn,mx=profile_bounds(*interval_arg(a,b,l,h))
            out=addint(out,mulint((w*a*a,w*a*a),(mn,mx)))
        for a,b,w in c["mem"]:
            if not a:continue
            wm,wx,mn,mx=profile_bounds(*interval_arg(a,b,l,h))
            term=addint(mulint((2*a,2*a),(wm,wx)),mulint((l,h),(a*a*mn,a*a*mx)))
            out=addint(out,mulint((km*w,km*w),term))
        return out
    for c in charts:
        c["curvature"]=curvature(c,c["l"],c["h"])
        print("chart",str(c["l"]),str(c["h"]), "degree",len(c["C"])-1,"curv",list(map(float,c["curvature"])),flush=True)
    def Prim(x):return at(x)[0]
    def Wside(x,side):
        q,f=divmod(A.n*(x-L),1);i=int(q)
        if f==0 and side<0 and i>0:return Q(v[i-1],A.unit)
        if i==A.last:return Q(v[-1],A.unit)
        return Q(u[i]+diff[i]*f,A.unit)
    def evaluate_chart(c,x):
        return horner(c["C"],x)+sum(w*Prim(a*x+b) for a,b,w in c["base"])+km*x*sum(w*Prim(a*x+b) for a,b,w in c["mem"])
    def derivative(c,x,side):
        cp=c["C"];dC=horner([i*cp[i] for i in range(1,len(cp))] or [Q(0)],x)
        dC+=sum(w*a*Wside(a*x+b,side*(1 if a>0 else -1)) for a,b,w in c["base"] if a)
        dC+=km*sum(w*(Prim(a*x+b)+(x*a*Wside(a*x+b,side*(1 if a>0 else -1)) if a else 0)) for a,b,w in c["mem"])
        return dC
    def direct(x):
        C,base,mem=layout(x)
        return C+sum(w*Prim(y) for y,w in base)+km*x*sum(w*Prim(y) for y,w in mem)
    events=set(c["h"] for c in charts[:-1])
    for c in charts:
        for a,b,w in c["base"]+c["mem"]:
            if not a:continue
            for y,j in jumps:
                x=(y-b)/a
                if c["l"]<x<c["h"]:events.add(x)
    jumps_out=[]
    for x in sorted(events):
        left=next(c for c in charts if c["l"]<x<=c["h"]);right=next(c for c in charts if c["l"]<=x<c["h"])
        assert evaluate_chart(left,x)==evaluate_chart(right,x)==direct(x)
        dl=derivative(left,x,-1);dr=derivative(right,x,1)
        jumps_out.append((x,dr-dl))
    print("actual derivative events",len(jumps_out),"positive",sum(j>0 for x,j in jumps_out), "max jump",max(float(j) for x,j in jumps_out),flush=True)
    # Compare all exact node floor values against fresh pinned integer-row replay.
    vals=json.loads((P/"node-floors.json").read_text(encoding="utf8"));assert len(vals)==len(W)
    start=time.monotonic();cell_chart=0;exact_hasher=hashlib.sha256()
    for i,val in enumerate(vals):
        x=L+Q(i,A.n)
        while x>charts[cell_chart]["h"]:cell_chart+=1
        actual=evaluate_chart(charts[cell_chart],x)
        assert math.floor(A.unit*actual/AUX)==val,(i,math.floor(A.unit*actual/AUX),val)
        exact_hasher.update((str(actual)+"\n").encode())
        if i%10000==0:print("node equivalence",i,"elapsed",round(time.monotonic()-start,1),flush=True)
    node_receipt=json.loads((P/"node-replay.json").read_text(encoding="utf8"));assert exact_hasher.hexdigest()==node_receipt["source_exact_node_values_sha256"]
    print("all EXACT source node equivalents",len(vals),flush=True)
    def cell_gain(i):
        return min(Q(AUX*vals[k]-LAM*W[k],A.unit) for k in (i,i+1))
    cell_jump={}
    for x,j in jumps_out:
        z=(x-L)*A.n
        if j>0 and z.denominator!=1:
            i=math.floor(z);cell_jump[i]=cell_jump.get(i,Q(0))+j
    ci=0;fail=[];local_refines=0;min_slack=None
    for i in range(len(W)-1):
        l=L+Q(i,A.n);h=l+Q(1,A.n)
        while charts[ci]["h"]<=l and ci+1<len(charts):ci+=1
        cand=[c for c in charts[ci:] if c["l"]<h and c["h"]>l]
        ku=max(Q(0),*(c["curvature"][1] for c in cand));jump=cell_jump.get(i,Q(0))
        allowance=ku/(8*A.n*A.n)+jump/(4*A.n);gain=cell_gain(i)
        if gain<=allowance:
            local_refines+=1
            ku=max(Q(0),*(curvature(c,max(l,c["l"]),min(h,c["h"]))[1] for c in cand))
            allowance=ku/(8*A.n*A.n)+jump/(4*A.n)
        slack=gain-allowance
        if min_slack is None or slack<min_slack[0]:min_slack=(slack,i)
        if slack<=0:fail.append({"cell":i,"gain":str(gain),"curvature":str(ku),"jump":str(jump),"slack":str(slack)})
    print("ordinary cells",len(W)-1,"local refines",local_refines,"fails",len(fail),"min slack",float(min_slack[0]),min_slack[1],flush=True)
    def serial(c):
        return {"left":str(c["l"]),"right":str(c["h"]),"static_power":list(map(str,c["C"])),"base_affine_terms":[list(map(str,x)) for x in c["base"]],"memory_affine_terms":[list(map(str,x)) for x in c["mem"]],"curvature":list(map(str,c["curvature"])),"geometry_guards":[{"power":list(map(str,a)),"strict":b} for a,b in c["guards"]]}
    res={"source_sha256":source_id,"profile_sha256":profile_id,"rate":str(LAM),"aux":str(AUX),"geometry_charts":[serial(c) for c in charts],"actual_derivative_events":[[str(x),str(j)] for x,j in jumps_out],"ordinary_nodes_exact_equivalence":len(vals),"source_exact_node_values_sha256":exact_hasher.hexdigest(),"ordinary_cells":len(W)-1,"ordinary_cells_passed":len(W)-1-len(fail),"failed_cells":fail,"local_refinements":local_refines,"minimum_slack":str(min_slack[0]),"minimum_slack_cell":min_slack[1]}
    (P/"ordinary-continuum.json").write_text(json.dumps(res,indent=2)+"\n",encoding="utf8",newline="\n")
