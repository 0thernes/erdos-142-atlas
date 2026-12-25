from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import subprocess,tempfile,importlib.util,json,sys
P=Path(__file__).parent;R=P.parent
memory_sha='2fbb02fd8d4635175836deef08e696419737b8dbfa5b433ffd3a554851c1f6ab'
raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='2a4acb7bfdd8677fb5dd4d4a8828441fca072750e0b73442e3a05d2de5e4a804'
m=json.loads(raw)
source=subprocess.check_output(['gh','api','repos/ZachL111/erdos-142/contents/two-regime-tower/verify.py?ref=98fc98548185f391bccb8c0db36ca92de371645b','-H','Accept: application/vnd.github.raw+json'])
assert sha256(source).hexdigest()==m['source_sha256']
with tempfile.TemporaryDirectory() as td:
    src=Path(td)/'source.py';src.write_bytes(source)
    spec=importlib.util.spec_from_file_location('source',src);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    qc=A.cubic_Q_constants(); k=A.kappa;lam=A.lam
    C=Q(3867027,10**7); Dm=Q(65644,10**6);E=Q(3098,10**9)
    rho=Q(m['rho_S_bernstein_upper'])
    cmin=qc['Q_min_A']-qc['m3_max_A']*k/2-qc['m4_abs_max_A']*k*k/4-abs(qc['m5'])*k**3/8
    dmin=-A.eta1+2*A.eta2/3
    eplus=(rho+A.eta2*k*k/3)/(2*lam)
    alo,ahi=map(Q,m['slope_envelope_bounds'])
    e_safe=A.eps_neg-eplus-A.eps_pos*k*abs(alo)/(2*lam)
    checks={'R_positive_C':cmin-2*lam*C,'proxy_derivative_D':dmin-4*lam*Dm,'negative_memory_E':e_safe-E,'source_E_bound':A.eps_neg-A.eps_pos*(1+k/(4*lam))-E,'eps_pos_reserve':A.eps_pos-eplus,'ordinary_upper':Q(3716,10**6)-(k/2+k**3+k**4+k**5+C*k**3/4+Dm*k**3/2+E*k*k/2),'stage2_upper':Q(12968,10**4)-(1+Q(3716,10**6))*3/(4*lam)}
    assert all(v>0 for v in checks.values())
    assert -Q(1,2)<alo<ahi<0 and A.g<0 and A.eta2>=0
    cf=Path(sys.argv[2]).read_bytes();assert sha256(cf).hexdigest()=='aa4a4cf7fbceaeda367a0d4beeeaea6c7b76bc745ae96fd87b6c1b50dff2353e';cc=json.loads(cf)
    max_cm=Q(max(cc['c_mark_1e6']),10**6);max_cp=Q(max(cc['c_pre_1e6']),10**6)
    checks['selector_upper_mark']=Q(1,10**6)-max_cm*(A.T/24)**2/(4*lam)
    checks['selector_upper_pre']=Q(1,10**6)-max_cp*(10*A.B/A.n)**2/(4*lam)
    assert min(checks.values())>0
    out={'status':'PASS','source_sha256':sha256(source).hexdigest(),'profile_sha256':m['profile_sha256'],'memory_manifest_sha256':memory_sha,'coeff_sha256':sha256(cf).hexdigest(),'C':str(C),'D':str(Dm),'E':str(E),'all_exact_margins':{x:str(v) for x,v in checks.items()},'scope':'Exact coefficient premises for analytical stronger memory gain and low/high profile upper bounds, using separately replayed arbitrary-h source proof. Not a literal Lean profile or incoming row proof.'}
    (P/'result.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print({x:float(v) for x,v in checks.items()})
