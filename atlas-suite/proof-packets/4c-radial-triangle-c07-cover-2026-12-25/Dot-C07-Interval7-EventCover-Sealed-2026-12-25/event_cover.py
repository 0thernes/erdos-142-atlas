
from fractions import Fraction as Q
from pathlib import Path
import hashlib,subprocess,importlib.util,tempfile,json,sys,math,collections,os,traceback
from sympy.polys.fields import field
from sympy import QQ, Poly, Symbol, Rational
import time
P=Path(__file__).parent
PROFILE=Path(sys.argv[3])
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
LAM=Q("0.580518527690")
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)/"verify.py";p.write_bytes(blob)
    spec=importlib.util.spec_from_file_location("source",p);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    Ps=[data["pre_knots_0"],data["pre_knots_1"]];Hs=[data["h_knots_0"],data["h_knots_1"]]
    uc,vc=A.build_cell_endpoints(data["w_ord"],Ps[0],Hs[0])
    at=A.primitives_cells(uc,vc)[-1]
    area=sum(sum((k[0],2*k[1],k[2])) for k in Ps[1])*10*A.B/(2*A.n*A.unit)
    area+=sum(x+y for x,y in zip(Hs[1],Hs[1][1:]))*A.T/(48*A.unit)
    qc=A.cubic_Q_constants()
    z1=A.B*Q(data["j_pre_start"],A.n)
    def branch(b,dv,ce,alv,sig):
        ga=A.g+alv; right=(z1+2*sig*dv)/b
        points=[(A.r-A.hi+2*sig*dv)/b,(A.r-A.hi+2*sig*dv)/(b+A.kappa/A.beta),Q(0),2*sig*(dv+ce)/(b-ga),(A.hi-A.r+4*sig*dv)/(2*(b+A.kappa/A.beta)),(A.hi-A.r+4*sig*dv)/(2*b),(A.hi+4*sig*dv)/(2*b),(Q(1,2)+2*sig*(dv+ce))/(b-ga)]
        ordered=sorted([A.lo,right]+[x for x in points if A.lo<x<right])
        pts=[]
        for x in ordered:
            if not pts or pts[-1]!=x:pts.append(x)
        val=A.hi+(area-Q(1,2)-2*sig*dv-A.T)/b
        for x,y in zip(pts,pts[1:]):
            sub=A.precompute_subinterval(x,y,b,dv,ce,alv,sig,LAM,qc,A.eps_pos,A.eps_neg,A.c_chi0_p,A.c_chi1_p,A.c_chi0_m,A.c_chi1_m,compile_lin=False)
            val+=A.eval_subinterval_uncached(sub,at,LAM)/LAM
        return val
    def evaluate(t):
        dv,ce,alv,_,b=A.mark_params_at(t,0)
        ht=(Hs[0][7]+(t/(A.T/24)-7)*(Hs[0][8]-Hs[0][7]))/A.unit
        val=branch(b,dv,ce,alv,1)/2+branch(b,dv,ce,alv,-2)/4
        return val-LAM*ht,b


    budget=int(sys.argv[1]) if len(sys.argv)>1 else 40
    secs=int(sys.argv[2]) if len(sys.argv)>2 else 240
    t0=7*A.T/24;step=A.T/24
    dictionary={};certs=[];failures=[];gaps=[(Q(0),Q(1))];start=time.monotonic()
    if (P/"seed-cover.json").exists():
        seed=json.loads((P/"seed-cover.json").read_text(encoding="utf8"))
        dictionary=json.loads((P/"seed-dictionary.json").read_text(encoding="utf8"))
        certs=seed["chambers"];gaps=[tuple(map(Q,g)) for g in seed["remaining_gaps"]];failures=seed["failures"]
    def persist():
        length=sum((Q(x["right_z"])-Q(x["left_z"]) for x in certs),Q(0))
        payload={"source_sha256":source_id,"profile_sha256":profile_id,"rate":str(LAM),"marked_interval":7,"left_t":str(t0),"right_t":str(t0+step),"certified_length_fraction":str(length),"certified_chambers":len(certs),"unresolved_gap_count":len(gaps),"remaining_gaps":[list(map(str,g)) for g in sorted(gaps)],"failures":failures,"chambers":sorted(certs,key=lambda x:Q(x["left_z"]))}
        (P/"cover.json").write_text(json.dumps(payload,separators=(",",":"))+"\n",encoding="utf8",newline="\n")
        (P/"guard-dictionary.json").write_text(json.dumps(dictionary,separators=(",",":"))+"\n",encoding="utf8",newline="\n")
        return length
    while gaps and len(certs)<budget and time.monotonic()-start<secs:
        gl,gh=max(gaps,key=lambda g:(g[1]-g[0],g[0]));gaps.remove((gl,gh));sample=(gl+gh)/2
        if gh-gl<Q(1,2**40):
            failures.append({"gap":[str(gl),str(gh)],"reason":"unresolved microscopic exact gap"});continue
        checks.clear();poly_guards.clear();sign_cache.clear()
        try:
            R,b=evaluate(S(t0)+step*S(X))
            bound=Q(28265,10**15)
            rs=(R-bound).v
            # Require positive residual numerator and denominator signs at sample, then guard along whole chamber.
            assert sign(rs)==1
            l,h,events,shrink=maximal_bounds(gl,gh)
            bn=bern_on(pp(rs.numer),l,h);bd=bern_on(pp(rs.denom),l,h)
            if max(bn)<0 and max(bd)<0:bn=[-x for x in bn];bd=[-x for x in bd]
            assert min(bn)>0 and min(bd)>0
            uniform=min(bn)/max(bd)+bound
            assert uniform>bound
            vals=[]
            for z in [l,sample,h]:
                point,_=evaluate(t0+step*z)
                assert point==R.at(z),("endpoint mismatch",str(z))
                vals.append(str(point))
            refs=[]
            for a,(strict,count) in sorted(poly_guards.items(),key=lambda kv:tuple(map(str,kv[0]))):
                vals_a=list(map(str,a));id=hashlib.sha256(json.dumps(vals_a,separators=(",",":")).encode()).hexdigest()
                dictionary[id]=vals_a
                refs.append([id,strict,count])
            cert={"left_z":str(l),"right_z":str(h),"left_t":str(t0+step*l),"right_t":str(t0+step*h),"sample_z":str(sample),"events":events,"bernstein_shrinks":shrink,"exact_uniform_lower":str(uniform),"threshold":str(bound),"power_numerator":list(map(str,pp(rs.numer))),"power_denominator":list(map(str,pp(rs.denom))),"bernstein_numerator":list(map(str,bn)),"bernstein_denominator":list(map(str,bd)),"residual_values":vals,"sign_guards":dict(checks),"guard_refs":refs}
            certs.append(cert)
            if l>gl:gaps.append((gl,l))
            if h<gh:gaps.append((h,gh))
            length=persist()
            print("CHAMBER",len(certs),"coverage",float(length),"width",float(h-l),"bounds",str(l),str(h),"unique",len(dictionary),"elapsed",round(time.monotonic()-start,1),flush=True)
        except Exception as e:
            failures.append({"gap":[str(gl),str(gh)],"sample":str(sample),"reason":str(e)[:500],"exception":type(e).__name__})
            gaps.extend([(gl,sample),(sample,gh)])
            if len(failures)>20:break
            print("RETRY",len(failures),type(e).__name__,str(e)[:150],flush=True)
    persist()
