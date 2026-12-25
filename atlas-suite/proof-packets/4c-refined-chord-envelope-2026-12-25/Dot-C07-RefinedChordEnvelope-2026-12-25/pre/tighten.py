
from fractions import Fraction as Q
from pathlib import Path
import hashlib,subprocess,importlib.util,tempfile,json,sys,math,collections,os,traceback,time
from sympy.polys.fields import field
from sympy import QQ
P=Path(__file__).parent
PROFILE=Path(os.environ["C07_PROFILE"])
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
LAM=Q("0.580518527690")
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)/"verify.py";p.write_bytes(blob)
    spec=importlib.util.spec_from_file_location("source",p);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    Ps=[data["pre_knots_0"],data["pre_knots_1"]];Hs=[data["h_knots_0"],data["h_knots_1"]]
    uc,vc=A.build_cell_endpoints(data["w_ord"],Ps[0],Hs[0])
    sums,sums2,sums3,diff,at=A.primitives_cells(uc,vc)
    area=sum(sum((k[0],2*k[1],k[2])) for k in Ps[1])*10*A.B/(2*A.n*A.unit)
    area+=sum(x+y for x,y in zip(Hs[1],Hs[1][1:]))*A.T/(48*A.unit)
    qc=A.cubic_Q_constants()
    z1=A.B*Q(data["j_pre_start"],A.n)

    range_receipts={}
    class E:
        def __init__(self,val,node=None):self.val=Q(val);self.node=node if node is not None else {"constant":str(self.val)}
        def __add__(self,o):
            o=o if isinstance(o,E) else E(o)
            return E(self.val+o.val,{"add":[self.node,o.node]})
        __radd__=__add__
        def __mul__(self,o):
            o=o if isinstance(o,E) else E(o)
            return E(self.val*o.val,{"mul":[self.node,o.node]})
        __rmul__=__mul__
        def __truediv__(self,o):return self*Q(1,o) if isinstance(o,int) else self*(1/Q(o))
    def range_key(x):return hashlib.sha256(str(x.v).encode()).hexdigest()
    def range_of(x):
        if not isinstance(x,S):return Q(x),Q(x)
        nu=bern(x.v.numer);de=bern(x.v.denom)
        if max(de)<0:nu=[-v for v in nu];de=[-v for v in de]
        assert min(de)>0
        corners=[v/w for v in [min(nu),max(nu)] for w in [min(de),max(de)]]
        l,h=min(corners),max(corners)
        range_receipts[range_key(x)]={"numerator_power":{str(k[0]):str(frac(v)) for k,v in x.v.numer.to_dict().items()},"denominator_power":{str(k[0]):str(frac(v)) for k,v in x.v.denom.to_dict().items()},"range":[str(l),str(h)]}
        return l,h
    def absmax(x):
        l,h=range_of(x); v=max(abs(l),abs(h));return E(v,{"range_abs":range_key(x)}) if isinstance(x,S) else E(v)
    primitive_receipts={}
    def at_bounded(x):
        if not isinstance(x,S):return tuple((v,E(0)) for v in at(x))
        xl,xh=range_of(x)
        assert A.L<=xl<=xh<=A.R
        xm=x.at(Q(1,2));i=math.floor(A.n*(xm-A.L));assert 0<=i<A.last
        anchor=A.L+Q(i,A.n)
        tl=A.n*(min(xl,anchor)-A.L);th=A.n*(max(xh,anchor)-A.L)
        j0=math.floor(tl);j1=min(A.last-1,math.floor(th))
        assert 0<=j0<=j1<A.last
        # At anchor the three cumulative primitive values agree exactly.
        # Extrapolate local affine profile, bound its error against every
        # covered actual affine cell via endpoint extrema.
        maxdev=Q(0)
        for j in range(j0,j1+1):
            maxdev=max(maxdev,Q(abs(uc[j]-(uc[i]+diff[i]*(j-i))),A.unit),Q(abs(vc[j]-(uc[i]+diff[i]*(j+1-i))),A.unit))
        length=max(abs(xl-anchor),abs(xh-anchor))
        err=(maxdev*length,maxdev*length**2/2,maxdev*length**3/6)
        tt=A.n*(x-A.L)-i
        pv=(sums[i]+2*uc[i]*tt+diff[i]*tt**2)/(2*A.n*A.unit)
        hv=(sums2[i]+3*sums[i]*tt+3*uc[i]*tt**2+diff[i]*tt**3)/(6*A.n*A.n*A.unit)
        jv=(sums3[i]+4*sums2[i]*tt+6*sums[i]*tt**2+4*uc[i]*tt**3+diff[i]*tt**4)/(24*A.n**3*A.unit)
        key=range_key(x)
        primitive_receipts[key]={"anchor_values":[str(v) for v in (sums[i],sums2[i],sums3[i],uc[i],diff[i])],"parameter_range":[str(xl),str(xh)],"anchor_cell":i,"covered_cells":[j0,j1],"maxdev":str(maxdev),"distance":str(length),"error_bounds":list(map(str,err))}
        return tuple((v,E(er,{"primitive":key,"order":k+1})) for k,(v,er) in enumerate(zip((pv,hv,jv),err)))
    def bounded_eval(sub):
        x,y,Ax,Ay,Ux,Uy,Dx,Dy,Ex,Ey,_lin,m_terms,static_corr=sub
        def average(xv,yv):
            if xv==yv:return at_bounded(xv)[0]
            try:
                coeff=absmax(1/(yv-xv))
            except (ArithmeticError,AssertionError):
                coeff=None
            if coeff is not None:
                _,hx,_=at_bounded(xv);_,hy,_=at_bounded(yv)
                return (hy[0]-hx[0])/(yv-xv),(hy[1]+hx[1])*coeff
            # Common-anchor averaged P enclosure avoids an artificial
            # 1/(yv-xv) error blow-up when a source segment collapses.
            lx,hx=range_of(xv);ly,hy=range_of(yv);xl=min(lx,ly);xh=max(hx,hy)
            assert A.L<=xl<=xh<=A.R
            xm=( (xv.at(Q(1,2)) if isinstance(xv,S) else xv)+(yv.at(Q(1,2)) if isinstance(yv,S) else yv))/2
            i=min(A.last-1,math.floor(A.n*(xm-A.L)));assert i>=0
            anchor=A.L+Q(i,A.n)
            j0=math.floor(A.n*(min(xl,anchor)-A.L));j1=min(A.last-1,math.floor(A.n*(max(xh,anchor)-A.L)))
            maxdev=Q(0)
            for j in range(j0,j1+1):
                maxdev=max(maxdev,Q(abs(uc[j]-(uc[i]+diff[i]*(j-i))),A.unit),Q(abs(vc[j]-(uc[i]+diff[i]*(j+1-i))),A.unit))
            length=max(abs(xl-anchor),abs(xh-anchor));err=(maxdev*length,maxdev*length**2/2,maxdev*length**3/6)
            t1=A.n*(xv-A.L)-i;t2=A.n*(yv-A.L)-i
            # Exact divided difference of anchored cubic H; valid at
            # coincident endpoints by its polynomial extension.
            val=(3*sums[i]+3*uc[i]*(t1+t2)+diff[i]*(t1*t1+t1*t2+t2*t2))/(6*A.n*A.unit)
            refs=[{"range":range_key(x)} if isinstance(x,S) else {"constant":str(x)} for x in (xv,yv)]
            key=hashlib.sha256(json.dumps(refs,sort_keys=True).encode()).hexdigest()
            primitive_receipts[key]={"combined_range_refs":refs,"anchor_values":[str(v) for v in (sums[i],sums2[i],sums3[i],uc[i],diff[i])],"parameter_range":[str(xl),str(xh)],"anchor_cell":i,"covered_cells":[j0,j1],"maxdev":str(maxdev),"distance":str(length),"error_bounds":list(map(str,err))}
            return val,E(err[0],{"primitive":key,"order":1})
        u,eu=average(Ux,Uy);a,ea=average(Ax,Ay);d,ed=average(Dx,Dy);e,ee=average(Ex,Ey)
        base=(y-x)*(2*(u-a)+d-e)/4
        Ebase=absmax((y-x)/4)*(2*(eu+ea)+ed+ee)
        mass=Q(0);Emass=Q(0)
        for sg,(ismoving,_,_,s_sl,s_sl2,vx,vy) in m_terms:
            if ismoving:
                _,hx,jx=at_bounded(vx);_,hy,jy=at_bounded(vy)
                v=(y*hy[0]-x*hx[0])/s_sl-(jy[0]-jx[0])/s_sl2
                er=absmax(y/s_sl)*hy[1]+absmax(x/s_sl)*hx[1]+absmax(1/s_sl2)*(jy[1]+jx[1])
            else:
                pv,_,_=at_bounded(vx);v=s_sl*pv[0];er=absmax(s_sl)*pv[1]
            mass+=sg*v;Emass+=abs(sg)*er
        k=A.kappa/(4*LAM*A.g)
        return base+k*mass+static_corr,Ebase+abs(k)*Emass
    def branch(b,dv,ce,alv,sig,bounded=False,u_lo=None,u_hi=None):
        u_lo=A.lo if u_lo is None else u_lo;u_hi=A.hi if u_hi is None else u_hi
        ga=A.g+alv; right=(z1+2*sig*dv)/b
        points=[(A.r-A.hi+2*sig*dv)/b,(A.r-A.hi+2*sig*dv)/(b+A.kappa/A.beta),Q(0),2*sig*(dv+ce)/(b-ga),(A.hi-A.r+4*sig*dv)/(2*(b+A.kappa/A.beta)),(A.hi-A.r+4*sig*dv)/(2*b),(A.hi+4*sig*dv)/(2*b),(Q(1,2)+2*sig*(dv+ce))/(b-ga)]
        ordered=sorted([u_lo,right]+[x for x in points if u_lo<x<right])
        pts=[]
        for x in ordered:
            if not pts or pts[-1]!=x:pts.append(x)
        val=u_hi+(area-Q(1,2)-2*sig*dv-A.T)/b;error=Q(0)
        for x,y in zip(pts,pts[1:]):
            sub=A.precompute_subinterval(x,y,b,dv,ce,alv,sig,LAM,qc,A.eps_pos,A.eps_neg,A.c_chi0_p,A.c_chi1_p,A.c_chi0_m,A.c_chi1_m,compile_lin=False)
            if bounded:
                a,e=bounded_eval(sub);val+=a/LAM;error+=e/LAM
            else:val+=A.eval_subinterval_uncached(sub,at,LAM)/LAM
        return (val,error) if bounded else val

    tiers=A.tier_derived(A.PRE_TIERS_DEFAULT)
    dz=10*A.B/A.n;gap=Q(137000,10**15)
    def evaluate(z,bounded=False):
        js,je,zk,zk1,mk,d1,ce1,al1,cb1,b1,d0,ce0,al0,cb0,b0=tiers[tier_id]
        dv,ce,al,b=(d1,ce1,al1,b1) if cls else (d0,ce0,al0,b0)
        nodes=Ps[cls][tier_id];ht=(nodes[half]+((z-zk)/dz-half)*(nodes[half+1]-nodes[half]))/A.unit
        Av=z-Q(5,6)
        if bounded:
            a,e=branch(b,dv,ce,al,1,True,Av,Av+1);d,f=branch(b,dv,ce,al,-2,True,-2*Av-1,-2*Av)
            return a/2+d/4-LAM*ht,e/2+f/4
        val=branch(b,dv,ce,al,1,False,Av,Av+1)/2+branch(b,dv,ce,al,-2,False,-2*Av-1,-2*Av)/4
        return val-LAM*ht,b
    all_tasks=[(i,cl,k,Q(0),Q(1),0) for i in range(47) for cl in range(2) for k in range(2)]
    assert len(all_tasks)==188
    mode=sys.argv[1] if len(sys.argv)>1 else "one"
    tasks=[(15,0,1,Q(5,8),Q(6,8),0),(15,0,1,Q(6,8),Q(7,8),0)]
    failures=[];certs=[];unresolved=[];start=time.monotonic()
    secs=int(sys.argv[2]) if len(sys.argv)>2 else 240
    def persist():
        cov={(i,c,k):Q(0) for i,c,k,_,_,_ in all_tasks}
        for r in certs:cov[(r["tier"],r["class"],r["half"])]+=Q(r["normalized_width"])
        out={"source_sha256":source_id,"profile_sha256":profile_id,"rate":str(LAM),"class_half_tiers":188,"weighted_class_half_tier_fraction":str(sum(cov.values(),Q(0))/188),"completed_class_half_tiers":sum(v==1 for v in cov.values()),"coverage":[{"tier":i,"class":c,"half":k,"fraction":str(v)} for (i,c,k),v in cov.items()],"chart_receipts":certs,"failures":failures,"unresolved":[[i,c,k,str(l),str(h),d] for i,c,k,l,h,d in unresolved+tasks],"mode":mode}
        (P/"sweep.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
        return sum(cov.values(),Q(0))/188
    while tasks and time.monotonic()-start<secs:
        tier_id,cls,half,l,h,depth=tasks.pop(0)
        zk=tiers[tier_id][2];lo=zk+dz*(half+l);hi=zk+dz*(half+h)
        checks.clear();poly_guards.clear();primitive_receipts.clear();range_receipts.clear();removable_divisions.clear()
        try:
            R,error=evaluate(S(lo)+(hi-lo)*S(X),True)
            bound=Q(0);rs=(R-error.val).v
            sg=sign(rs);nu=bern(rs.numer);de=bern(rs.denom)
            if max(nu)<0 and max(de)<0:nu=[-x for x in nu];de=[-x for x in de]
            assert sg==1 and min(nu)>0 and min(de)>0
            uniform=min(nu)/max(de)
            point_values=[]
            for z in [Q(0),Q(1,2),Q(1)]:
                actual,_=evaluate(lo+(hi-lo)*z);assert abs(actual-R.at(z))<=error.val
                point_values.append(str(actual))
            cert={"tier":tier_id,"class":cls,"half":half,"normalized_left":str(l),"normalized_right":str(h),"source_sha256":source_id,"profile_sha256":profile_id,"rate":str(LAM),"target":"source-defined premarked residual lower bound after rigorous primitive enclosure","left":str(lo),"right":str(hi),"normalized_width":str(h-l),"error":str(error.val),"error_expression":error.node,"range_receipts":range_receipts,"guard_certificates":poly_guards,"removable_divisions":removable_divisions,"actual_source_point_values":point_values,"uniform_lower":str(uniform),"threshold":str(bound),"gap_pre_achieved":uniform>gap,"numerator_power":{str(k[0]):str(frac(v)) for k,v in rs.numer.to_dict().items()},"denominator_power":{str(k[0]):str(frac(v)) for k,v in rs.denom.to_dict().items()},"numerator_bernstein":list(map(str,nu)),"denominator_bernstein":list(map(str,de)),"primitive_receipts":primitive_receipts,"guards":dict(checks)}
            name=f"Pre-{tier_id:02}-{cls}-{half}-{len(certs):03}.json"
            f=P/name;f.write_text(json.dumps(cert,separators=(",",":"))+"\n",encoding="utf8",newline="\n")
            certs.append({"tier":tier_id,"class":cls,"half":half,"normalized_left":str(l),"normalized_right":str(h),"normalized_width":str(h-l),"uniform_lower":str(uniform),"gap_pre_achieved":uniform>gap,"file":name,"sha256":hashlib.sha256(f.read_bytes()).hexdigest()})
            cov=persist();print("PASS",tier_id,cls,half,"depth",depth,"width",float(h-l),"lower",float(uniform),"gap",uniform>gap,"coverage",float(cov),"elapsed",round(time.monotonic()-start,1),flush=True)
        except Exception as e:
            failures.append({"tier":tier_id,"class":cls,"half":half,"normalized_left":str(l),"normalized_right":str(h),"depth":depth,"exception":type(e).__name__,"reason":str(e)[:250]})
            print("FAIL",tier_id,cls,half,depth,type(e).__name__,str(e)[:80],flush=True)
            if mode=="one":traceback.print_exc()
            if depth<6:
                m=(l+h)/2;tasks.extend([(tier_id,cls,half,l,m,depth+1),(tier_id,cls,half,m,h,depth+1)])
            else:unresolved.append((tier_id,cls,half,l,h,depth))
            persist()
    persist()
