
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,subprocess,tempfile,importlib.util,math,sys
P=Path(__file__).parent
PROFILE=Path(sys.argv[1])
raw=PROFILE.read_bytes();assert hashlib.sha256(raw).hexdigest()=="911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b";data=json.loads(raw)
blob=subprocess.check_output(["gh","api","repos/ZachL111/erdos-142/contents/two-regime-tower/verify.py?ref=98fc98548185f391bccb8c0db36ca92de371645b","-H","Accept: application/vnd.github.raw+json"]);assert hashlib.sha256(blob).hexdigest()=="84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b"
def ev(a,t):
    x=Q(0)
    for c in reversed(a):x=x*t+c
    return x
def bern(a,l,h):
    b=[a[-1]]
    for c in reversed(a[:-1]):
        n=len(b);b=[c+(Q(n-i,n)*l*b[i] if i<n else 0)+(Q(i,n)*h*b[i-1] if i else 0) for i in range(n+1)]
    return b
def bounds(a,l,h):b=bern(a,l,h);return min(b),max(b)
def deriv(a):return [i*a[i] for i in range(1,len(a))]
def true_concave_upper(a,l,h,limit):
    d=deriv(a);dd=deriv(d)
    assert bounds(dd,l,h)[1]<0
    if ev(d,l)<=0:ub=ev(a,l)
    elif ev(d,h)>=0:ub=ev(a,h)
    else:
        x,y=l,h
        for _ in range(160):
            m=(x+y)/2
            if ev(d,m)>=0:x=m
            else:y=m
            ub=ev(a,x)+ev(d,x)*(y-x)
            if ub<=limit:break
    assert ub<=limit,(float(ub),float(limit))
    return ub
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"verify.py";f.write_bytes(blob);spec=importlib.util.spec_from_file_location("source",f);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    lam=Q(data["lam"]);aux=Q(data["aux"]);W=data["w_ord"];U=A.unit;n=A.n;k=A.kappa;g=A.g;B=A.B;beta=A.beta;r=A.r;L=A.L;R=A.R
    assert lam==A.lam and aux==A.aux
    qc=A.cubic_Q_constants();M=[A.b0_sl,A.b1_sl,A.b2_sl,A.b3_sl];Sproxy=[A.eta0,A.eta1,A.eta2]
    Ar=g*r+A.lo;alo=Ar-k;ahi=g*L+A.lo+k
    i0=math.floor((alo-L)*n);i1=math.ceil((ahi-L)*n)
    assert bounds(deriv(deriv(M)),L+Q(i0,n),L+Q(i1,n))[1]<0 and ev(deriv(M),L+Q(i1,n))>0
    sl=[Q((b-a)*n,U) for a,b in zip(W,W[1:])]
    assert all(0<=sl[i]<=ev(M,L+Q(i,n)) for i in range(i0,i1))
    assert max(W[i0:i1+1])*100<=42*U and min(W)*500>=79*U and max(W)<=U
    for nodes in [data["h_knots_0"],data["h_knots_1"]]+data["pre_knots_0"]+data["pre_knots_1"]:
        assert min(nodes)*5>=4*U and max(nodes)<=U
    assert data["h_knots_0"][-1]==data["h_knots_1"][-1]==U
    def Wval(x):
        i,t=divmod(n*(x-L),1);i=int(i);assert 0<=i<len(W)-1
        return Q(W[i]+t*(W[i+1]-W[i]),U)
    def Spoly(l,h,residual=False):
        mid=(l+h)/2;j=math.floor(n*(g*mid+A.lo-L));anchor=L+Q(j,n)
        a=sl[j]*g; b=Q(W[j],U)+sl[j]*(A.lo-anchor)
        out=[b/(2*lam),(a+k*A.p1)/(2*lam),k*A.p2/(2*lam),k*A.p3/(2*lam)]
        if residual:
            for i in range(3):out[i]-=Sproxy[i]
        return out
    def piece_bounds(l,h,residual=False):
        ymin,ymax=sorted((g*l+A.lo,g*h+A.lo))
        j0=math.ceil((ymin-L)*n);j1=math.floor((ymax-L)*n)
        pts=sorted(set([l,h]+[(L+Q(j,n)-A.lo)/g for j in range(j0,j1+1)]))
        bds=[bounds(Spoly(x,y,residual),x,y) for x,y in zip(pts,pts[1:])]
        return min(a for a,b in bds),max(b for a,b in bds),len(bds)
    loS,hiS,countS=piece_bounds(alo,ahi,True);rho=max(abs(loS),abs(hiS))
    Slo,Shi,countFullS=piece_bounds(L,r,False)
    _,Schi,cchi=piece_bounds(Ar-k,Ar+k,False)
    assert Slo>0 and Shi<=Q(1,2)
    assert A.eta2>=0 and ev(deriv(Sproxy),ahi)<0
    Qneg=[qc["q0"],qc["q1_neg"],qc["q2_neg"],qc["q3"]]
    Qpos=[qc["q0"],qc["q1_pos"],qc["q2_pos"],qc["q3"]]
    Qa0=min(ev(Qneg,alo),ev(Qneg,ahi));assert Qa0>=qc["Q_min_A"]
    Qamax=true_concave_upper(Qneg,alo,ahi,qc["Q_max_A"])
    Qn=true_concave_upper(Qneg,L,Q(0),qc["Q_max_full"])
    Qp=true_concave_upper(Qpos,Q(0),r,qc["Q_max_full"])
    assert min(ev(Qneg,L),ev(Qneg,Q(0)),ev(Qpos,r))>0 and max(Qn,Qp)<1
    m3=[qc["m3_0"],qc["m3_1"],qc["m3_2"]];m4=[qc["m4_0"],qc["m4_1"]];m5=qc["m5"]
    assert bounds(deriv(m3),L,r)[0]>0 and ev(m3,L)>0 and ev(m3,r)<1
    assert bounds(m4,L,r)[1]<0 and bounds(m4,L,r)[0]>-1 and -1<m5<0
    assert ev(m3,ahi)<=qc["m3_max_A"] and max(abs(ev(m4,alo)),abs(ev(m4,ahi)))<=qc["m4_abs_max_A"]
    qmin=qc["Q_min_A"];m3max=qc["m3_max_A"];m4max=qc["m4_abs_max_A"];cc=qc["c_cub"];m5abs=abs(m5)
    condR1=qmin-(k*(r+k/beta)*m3max+k*k*(r+k/beta)**2*m4max)
    condR2=qmin-(k*k*L*L*m4max+k**3*abs(L)**3*m5abs)
    assert condR1>0 and condR2>0
    assert qc["Q_max_A"]+k*m3max/2<=2*lam*cc
    assert qc["Q_max_A"]+k**3*r**3*m5abs<=2*lam*cc
    emax=max(A.eps_pos,A.eps_neg)
    eplus=(rho+A.eta2*k*k/3)/(2*lam)
    eminus=(rho+A.eta2*k*k/3+k*(emax*abs(alo)+cc*k*alo*alo))/(2*lam)
    assert eplus<=A.eps_pos and eminus<=A.eps_neg
    # Exact plateau bounds for all middle-regime moving endpoints.
    lowA=g*(r+k/beta)+A.lo-k; highA=g*(-k/beta)+A.lo+k
    plateau=(Q(1,2)+A.T)/B
    plateau_margins=[lowA+1-plateau,R-(highA+1),-2*highA-plateau,R+2*lowA]
    assert min(plateau_margins)>0
    # Exact signed triangular strip envelope coefficients from profile slopes.
    kl=math.floor((Ar-k-L)*n);km=math.floor((Ar-L)*n);kh=math.ceil((Ar+k-L)*n)
    Mplus=max(sl[km:kh]);Mminus=min(sl[kl:km+1]);Wr=Wval(Ar)
    c0plus_need=(Wr+k*(r+k/beta)*Schi)/(2*lam);c0minus_need=(Wr+k*r*Schi)/(2*lam)
    c1plus_need=Mplus/(4*lam);c1minus_need=Mminus/(4*lam)
    assert c0plus_need<=A.c_chi0_p and c0minus_need<=A.c_chi0_m and c1plus_need<=A.c_chi1_p and A.c_chi1_m<=c1minus_need
    chi_neg=A.c_chi0_m-A.c_chi1_m*(1+(B+g)/beta)*k
    assert chi_neg>0 and B+g>0
    # All Stage-1 memory profiles positive and uniformly bounded.
    assert cc<1
    chifac=max(A.c_chi0_p,A.c_chi0_m)+max(A.c_chi1_p,A.c_chi1_m)*(1+(B+g)/beta)*k
    assert chifac<1
    abs_correction=k/2+k*k+k**3+k**4+k**5+emax*k*k/2+cc*k**3/4+k
    Olo=Q(79,500)-abs_correction;Ohi=1+abs_correction
    Nhi=max(Q(1),Q(3,4)*Ohi/lam)
    assert Olo>0 and Ohi<Q(105,100) and Nhi<2
    # source geometry exact physical selector legality also replay all pinned checks
    A.geometry()
    receipt={"status":"PASS","source_sha256":hashlib.sha256(blob).hexdigest(),"profile_sha256":hashlib.sha256(raw).hexdigest(),"rate":str(lam),"actual_slope_cells":i1-i0,"slope_envelope_bounds":[str(alo),str(ahi)],"S_proxy_piece_count":countS,"full_S_piece_count":countFullS,"chi_S_piece_count":cchi,"rho_S_bernstein_upper":str(rho),"eps_plus_required":str(eplus),"eps_minus_required":str(eminus),"R_positive_margins":[str(condR1),str(condR2)],"Q_max_independent_upper":str(Qamax),"c_cub":str(cc),"plateau_four_margins":list(map(str,plateau_margins)),"chi_c0_plus_need":str(c0plus_need),"chi_c1_plus_need":str(c1plus_need),"chi_c0_minus_need":str(c0minus_need),"chi_c1_minus_upper":str(c1minus_need),"chi_neg_positive_margin":str(chi_neg),"stage1_positive_lower":str(Olo),"stage1_upper":str(Ohi),"stage2_upper":str(Nhi),"root_profile":str(Q(W[n//2],U)),"source_geometry_replay":True}
    (P/"numeric-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8",newline="\n")
    print({x:float(Q(receipt[x])) for x in ["rho_S_bernstein_upper","eps_plus_required","eps_minus_required","stage1_positive_lower","stage1_upper","stage2_upper","root_profile"]})
    print("PASS",countS,countFullS,cchi,"slope cells",i1-i0)
