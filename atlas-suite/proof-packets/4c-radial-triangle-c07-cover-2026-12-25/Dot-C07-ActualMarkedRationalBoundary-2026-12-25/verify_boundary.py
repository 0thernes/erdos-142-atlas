
from fractions import Fraction as Q
from pathlib import Path
import hashlib,subprocess,importlib.util,tempfile,json,sys,math,collections,os,traceback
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
        r=self/o; k=math.floor(r.at(Q(1,2)))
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

    root=Q(4046525,1207959552)
    certs=[]
    step=A.T/24
    for side in [-1,1]:
        failures=[]
        for i in [10,11,12,13,14,15,16,17,18]:
            a0=root+side*step/Q(2**i)
            lo=min(a0,root);hi=max(a0,root)
            checks.clear();poly_guards.clear()
            try:
                R,b=evaluate(S(lo)+(hi-lo)*S(X))
                assert sign(b.v)==1
                bound=Q(28265,10**15)
                assert sign((R-bound).v)==1
                rs=(R-bound).v
                num=bern(rs.numer);den=bern(rs.denom)
                for z in [Q(0),Q(1,2),Q(1)]:
                    point,_=evaluate(lo+(hi-lo)*z);assert point==R.at(z),(point,R.at(z))
                lower=min(num)/max(den)+bound
                print("SUCCESS",side,i,str(lo),str(hi),"lower>",float(lower),"checks",checks,flush=True)
                cert={"side":side,"i":i,"source_sha256":source_id,"profile_sha256":profile_id,"rate":str(LAM),"left":str(lo),"right":str(hi),"target":"actual marked branch lower residual Ghat-lambda H0 > threshold","threshold":str(bound),"b_root":str(root),"exact_uniform_lower":str(lower),"sign_guards":dict(checks),"numerator_power":{str(k[0]):str(frac(v)) for k,v in rs.numer.to_dict().items()},"denominator_power":{str(k[0]):str(frac(v)) for k,v in rs.denom.to_dict().items()},"numerator_bernstein":list(map(str,num)),"denominator_bernstein":list(map(str,den)),"residual_at_endpoints_and_midpoint":[str(R.at(z)) for z in [Q(0),Q(1,2),Q(1)]],"previous_attempts":failures}
                certs.append(cert)
                (P/("guards-left.json" if side<0 else "guards-right.json")).write_text(json.dumps(poly_guards,indent=2)+"\n",encoding="utf8",newline="\n")
                break
            except ArithmeticError as e:
                print("retry",side,i,str(e),flush=True)
                failures.append({"i":i,"error":str(e),"failed_guard_power":e.power})
        else:raise RuntimeError("no certified side")
    (P/"boundary-certificate.json").write_text(json.dumps(certs,indent=2)+"\n",encoding="utf8",newline="\n")
