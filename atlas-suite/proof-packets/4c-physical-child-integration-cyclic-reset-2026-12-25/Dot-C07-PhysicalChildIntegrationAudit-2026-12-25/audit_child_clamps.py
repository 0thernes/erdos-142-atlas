
from fractions import Fraction as Q
from pathlib import Path
import hashlib,subprocess,importlib.util,tempfile,json,sys,math,collections,os,traceback,time
from sympy.polys.fields import field
from sympy import QQ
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
removable_divisions=[]
def frac(v):return Q(int(v.numerator),int(v.denominator))
def bern(poly):
    coeff=poly.to_dict()
    d=max([k[0] for k in coeff]+[0])
    ar=[frac(coeff.get((i,),QQ.zero)) for i in range(d+1)]
    return [sum((ar[k]*Q(math.comb(i,k),math.comb(d,k)) for k in range(i+1)),Q(0)) for i in range(d+1)]
def sign_poly(p, strict=True):
    if not p:return 0
    b=bern(p)
    if min(b)>0 or max(b)<0 or (not strict and ((min(b)>=0 and max(b)>0) or (max(b)<=0 and min(b)<0))):
        sg=1 if min(b)>=0 else -1
        key=tuple(sorted((k[0],str(frac(v))) for k,v in p.to_dict().items()))
        ident=hashlib.sha256(repr(key).encode()).hexdigest()
        if ident not in poly_guards:poly_guards[ident]={"power":dict(key),"bernstein":list(map(str,b)),"sign":sg,"calls":0,"strict_on_closed":min(b)>0 or max(b)<0}
        poly_guards[ident]["calls"]+=1
        return sg
    err=ArithmeticError("undetermined polynomial sign, degree %d, bounds %s %s"%(len(b)-1,str((min(b)>0)-(min(b)<0)),str((max(b)>0)-(max(b)<0))))
    err.power={str(k[0]):str(frac(v)) for k,v in p.to_dict().items()}
    raise err
def sign(r, strict=True):
    checks["rational_signs"]+=1
    if not r:return 0
    return sign_poly(r.numer,strict=strict)*sign_poly(r.denom,strict=True)

def divide(num,den):
    try:
        assert sign(den)!=0
        return num/den
    except ArithmeticError:
        # Only an endpoint zero is permitted, justified by interior sign and
        # exact cancellation; the resulting reduced rational denominator
        # must be strictly nonvanishing on the entire closed chart.
        assert sign(den,strict=False)!=0
        result=num/den
        assert sign_poly(result.denom,strict=True)!=0
        def pack(q):
            return {"num":{str(k[0]):str(frac(v)) for k,v in q.numer.to_dict().items()},"den":{str(k[0]):str(frac(v)) for k,v in q.denom.to_dict().items()}}
        removable_divisions.append({"dividend":pack(num),"divisor":pack(den),"quotient":pack(result)})
        checks["removable_endpoint_divisions"]+=1
        return result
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
        ov=lift(o); checks["division_guards"]+=1
        return S(divide(self.v,ov))
    def __rtruediv__(self,o):
        checks["division_guards"]+=1
        return S(divide(lift(o),self.v))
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
        r=self/o; k=math.floor(r.at(Q(1,2)))
        assert r>=k and r<k+1
        checks["primitive_cell_guards"]+=1
        return Q(k),self-k*o
    def at(self,z):
        return frac(self.v.numer.evaluate(F.ring.gens[0],QQ(z.numerator,z.denominator)))/frac(self.v.denom.evaluate(F.ring.gens[0],QQ(z.numerator,z.denominator)))
    def __repr__(self):return str(self.v)

LAM=Q(data["lam"])
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"verify.py";f.write_bytes(blob)
    spec=importlib.util.spec_from_file_location("source",f);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    Ps=[data["pre_knots_0"],data["pre_knots_1"]];Hs=[data["h_knots_0"],data["h_knots_1"]]
    tiers=A.tier_derived(A.PRE_TIERS_DEFAULT);dz=10*A.B/A.n;step=A.T/24;z1=A.B*Q(data["j_pre_start"],A.n)
    stats=collections.Counter()
    def const(x):return (x,x,x)
    def tri(x,y):return (x,(x+y)/2,y)
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    def sub(a,b):return tuple(x-y for x,y in zip(a,b))
    def scale(a,k):return tuple(x*k for x in a)
    def check_affine(a,b,kind):
        # Parent t is symbolic; all three values are exact.
        # At each fixed parent parameter, child-x comparisons are affine.
        if kind=="min":pick=a if a[1]<=b[1] else b;other=b if pick is a else a;assert pick[0]<=other[0] and pick[2]<=other[2]
        else:pick=a if a[1]>=b[1] else b;other=b if pick is a else a;assert pick[0]>=other[0] and pick[2]>=other[2]
        stats["affine_endpoint_guards"]+=2
        return pick
    def least(a,b):return check_affine(a,b,"min")
    def greatest(a,b):return check_affine(a,b,"max")
    def chi_clamps(a,b,h,pos):
        assert h[0]>=0 and h[2]>=0
        hbeta=scale(h,1/A.beta);zero=const(Q(0));rr=const(A.r)
        if pos:
            v=greatest(zero,least(hbeta,sub(a,rr)))
            w=greatest(zero,least(hbeta,sub(b,rr)))
        else:
            v=greatest(zero,least(hbeta,sub(rr,b)))
            w=greatest(zero,least(hbeta,sub(rr,a)))
        if w[1]<=v[1]:assert w[0]<=v[0] and w[2]<=v[2]
        else:assert w[0]>=v[0] and w[2]>=v[2]
        stats["chi_support_endpoint_guards"]+=2
    def audit_sub(x,y,b,dv,ce,al,sig):
        X3=tri(x,y);ga=A.g+al
        shift=sub(scale(X3,b-ga),const(2*sig*(dv+ce)))
        z_eff=sub(scale(X3,b),const(2*sig*dv))
        a=add(greatest(add(scale(X3,ga),const(2*sig*ce)),sub(z_eff,const(Q(1,2)))),const(A.lo))
        u=add(add(a,const(Q(1))),least(const(Q(0)),shift));d=scale(a,-2)
        e=sub(d,scale(least(const(Q(1,2)),greatest(const(Q(0)),shift)),2))
        for i,Xv in enumerate(X3):
            aa,uu,dd,ee,sh=A.edges_sigma(Xv,b,dv,ce,al,sig)
            assert (aa,uu,dd,ee,sh)==(a[i],u[i],d[i],e[i],shift[i])
        tp=least(const(A.r),u);e0=least(const(A.r),e)
        assert a[0]<0 and a[2]<0 and tp[0]>0 and tp[2]>0
        high=shift[1]>0
        if high:
            assert shift[0]>=0 and shift[2]>=0
            if e0[1]>=0:assert e0[0]>=0 and e0[2]>=0
            else:assert e0[0]<=0 and e0[2]<=0
        else:assert shift[0]<=0 and shift[2]<=0
        xpos=X3[1]>0
        if xpos:
            assert X3[0]>=0 and X3[2]>=0
            chi_clamps(a,u,scale(X3,A.kappa),False)
            if high:chi_clamps(e,d,scale(X3,2*A.kappa),True)
        else:
            assert X3[0]<=0 and X3[2]<=0
            chi_clamps(a,u,scale(X3,-A.kappa),True)
            if high:chi_clamps(e,d,scale(X3,-2*A.kappa),False)
        stats["subintervals"]+=1
        stats["source_edge_identities"]+=15
    def audit_branch(u_lo,u_hi,b,dv,ce,al,sig):
        ga=A.g+al;right=(z1+2*sig*dv)/b;top=(Q(1,2)+A.T+2*sig*dv)/b
        assert b>0 and u_lo<right and right<top and top<=u_hi
        knots=[(A.r-A.hi+2*sig*dv)/b,(A.r-A.hi+2*sig*dv)/(b+A.kappa/A.beta),Q(0),2*sig*(dv+ce)/(b-ga),(A.hi-A.r+4*sig*dv)/(2*(b+A.kappa/A.beta)),(A.hi-A.r+4*sig*dv)/(2*b),(A.hi+4*sig*dv)/(2*b),(Q(1,2)+2*sig*(dv+ce))/(b-ga)]
        ordered=sorted([u_lo,right]+[x for x in knots if u_lo<x<right]);pts=[]
        for x in ordered:
            if not pts or pts[-1]!=x:pts.append(x)
        for x,y in zip(pts,pts[1:]):audit_sub(x,y,b,dv,ce,al,sig)
        stats["tail_intervals"]+=1
    def boole():
        for d in range(6):
            assert sum(Q(w,90)*Q(i,4)**d for i,w in enumerate([7,32,12,32,7]))==Q(1,d+1)
    boole()
    tasks=[("marked",i,cl,0) for i in range(24) for cl in range(2 if i<7 else 1)]+[("pre",i,cl,half) for i in range(47) for cl in range(2) for half in range(2)]
    dictionary={};receipts=[];fails=[];started=__import__("time").monotonic()
    def persist():
        (P/"audit-receipt.json").write_text(json.dumps({"source_sha256":source_id,"profile_sha256":profile_id,"boole_monomials":6,"total_tasks":len(tasks),"passed":len(receipts),"receipts":receipts,"failures":fails,"unique_guard_polynomials":len(dictionary)},separators=(",",":"))+"\n",encoding="utf8")
        (P/"guard-dictionary.json").write_text(json.dumps(dictionary,separators=(",",":"))+"\n",encoding="utf8")
    for mode,i,cl,half in tasks:
        checks.clear();poly_guards.clear();stats.clear();removable_divisions.clear()
        try:
            if mode=="marked":
                t=S(step*i)+step*S(X)
                dv,ce,al,_,b=A.mark_params_at(t,cl)
                audit_branch(A.lo,A.hi,b,dv,ce,al,1);audit_branch(A.lo,A.hi,b,dv,ce,al,-2)
            else:
                js,je,zk,zk1,mk,d1,ce1,al1,cb1,b1,d0,ce0,al0,cb0,b0=tiers[i]
                dv,ce,al,b=(d1,ce1,al1,b1) if cl else (d0,ce0,al0,b0)
                Av=S(zk+half*dz-Q(5,6))+dz*S(X)
                audit_branch(Av,Av+1,b,dv,ce,al,1);audit_branch(-2*Av-1,-2*Av,b,dv,ce,al,-2)
            ids=[]
            for id,g in poly_guards.items():
                row={k:v for k,v in g.items() if k!="calls"}
                if id in dictionary:assert dictionary[id]==row
                else:dictionary[id]=row
                ids.append([id,g["calls"]])
            receipts.append({"mode":mode,"index":i,"class":cl,"half":half,"stats":dict(stats),"checks":dict(checks),"guard_refs":ids})
        except Exception as e:
            fails.append({"mode":mode,"index":i,"class":cl,"half":half,"exception":type(e).__name__,"reason":str(e)[:250]})
            print("FAIL",mode,i,cl,half,type(e).__name__,str(e)[:100],flush=True)
            if len(fails)==1:traceback.print_exc()
        if (len(receipts)+len(fails))%16==0:
            persist();print("audit",len(receipts),len(fails),"unique",len(dictionary),"elapsed",round(__import__("time").monotonic()-started,1),flush=True)
    persist()
    print("complete",len(receipts),len(fails))
