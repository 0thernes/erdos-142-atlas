"""Exact rational positive supersolution; numpy is not used by this verifier."""
from fractions import Fraction as Q
from pathlib import Path
from math import floor
import hashlib,json,argparse
P=Path(__file__).resolve().parent
A=P.parent
B=Q(12288,10351); b=Q(114894,100000); g=Q(-63737856,374882167)
D=Q(1984,10**6); z1=Q(5058,10351)
k=Q(743,100000); M=Q(8885,10**6)
lo=Q(-1,2); hi=Q(5,6); rho=Q(5874,10000)
N=8192
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def envelope(c,i):
    a=lo+(hi-lo)*i/N; b0=lo+(hi-lo)*(i+1)/N
    if c:
        zlo=min(B*a,b*a)-2*D
        zhi=max(B*b0,b*b0)+4*D
        m=M
    else:
        zlo=B*a; zhi=B*b0; m=k
    out=[]
    if zlo<z1:
        u=min(zhi,z1)
        amin=max(g*b0-m,zlo-Q(1,2))-Q(1,3)
        amax=max(g*a+m,u-Q(1,2))-Q(1,3)
        assert amin<=amax
        out.append((0,amin,min(amax+1,u+Q(2,3)),
                    max(-2*amax-1,Q(2,3)-2*u),-2*amin))
    if zhi>=z1:
        zl=min(Q(1,2),max(zlo,z1))
        zu=min(Q(1,2),zhi)
        assert zl<=zu
        out.append((1,zl-Q(5,6),zu+Q(1,6),Q(2,3)-2*zu,Q(5,3)-2*zl))
    return out
def check(w):
    assert len(w)==2*N and all(type(x)==int and x>0 for x in w)
    arr=[w[:N],w[N:]]
    pr=[[0],[0]]
    for c in range(2):
        for value in arr[c]: pr[c].append(pr[c][-1]+value)
    def prefix(c,x):
        t=(max(lo,min(hi,x))-lo)*N/(hi-lo)
        i=floor(t)
        return Q(pr[c][i])+(arr[c][i]*(t-i) if i<N else 0)
    def area(c,a,b):
        return max(Q(0),prefix(c,b)-prefix(c,a))*(hi-lo)/N
    maximum=Q(0); maxrow=None; slack=None; minrow=None
    counts=[0,0,0]; envelope_count=0
    for c in range(2):
        for i in range(N):
            row=envelope(c,i)
            counts[2 if len(row)==2 else row[0][0]]+=1
            envelope_count+=len(row)
            v=max(area(j,a,b)/2+area(j,e,d)/4 for j,a,b,e,d in row)
            ww=arr[c][i]
            ratio=v/ww; s=rho*ww-v
            if ratio>maximum: maximum=ratio; maxrow=(c,i)
            if slack is None or s<slack: slack=s; minrow=(c,i)
    return maximum,maxrow,slack,minrow,counts,envelope_count
def verify(audit_root=None):
    w=json.loads((P/'weights.json').read_text(encoding='utf8'))
    maximum,maxrow,slack,minrow,counts,ec=check(w)
    assert maximum<rho and slack>0
    # Exact negative control: reducing the certified rate by 1/10000 fails.
    assert maximum>rho-Q(1,10000)
    assert rho*rho<Q(1,2)
    # First-iterate bound closes even all finite root block dimensions.
    def length(a,b): return max(Q(0),min(hi,b)-max(lo,a))
    one_max=Q(0); one_row=None
    for c in range(2):
        for i in range(N):
            v=max((length(a,b)/2+length(e,d)/4)/3 for _,a,b,e,d in envelope(c,i))
            q=v/w[c*N+i]
            if q>one_max: one_max=q; one_row=(c,i)
    root_index=floor(-lo*N/(hi-lo))
    root_weight=w[root_index]
    assert root_index==3072 and Q(1,3)<rho
    assert one_max*root_weight<rho*rho
    # Actual physical interval containment controls, rational parent points
    # (not a replacement for the continuous monotonicity proof).
    tested=0
    for c in range(2):
        for i in range(0,N,17):
            a=lo+(hi-lo)*i/N; u=lo+(hi-lo)*(i+1)/N
            for x in (a,(a+u)/2,u):
                zs=[B*x] if c==0 else [b*x-2*D,b*x+4*D,B*x-2*D,B*x+4*D]
                for z in zs:
                    for h in (-M if c else -k,Q(0),M if c else k):
                        cl=int(z>=z1)
                        box=next(row for row in envelope(c,i) if row[0]==cl)
                        _,aa,bb,ee,dd=box
                        if cl:
                            q=min(z,Q(1,2))
                            pa,pb,pe,pd=q-Q(5,6),q+Q(1,6),Q(2,3)-2*q,Q(5,3)-2*q
                        else:
                            pa=max(g*x+h,z-Q(1,2))-Q(1,3)
                            pb=min(pa+1,z+Q(2,3))
                            pe=max(-2*pa-1,Q(2,3)-2*z); pd=-2*pa
                        assert aa<=pa and pb<=bb and ee<=pe and pd<=dd
                        tested+=1
    pins=json.loads((P/'result.json').read_text(encoding='utf8'))['source_hashes']
    checked={}
    source_files=[
      ('Dot-4c-Tower4-2026-12-24','TowerConcreteCarry.lean'),
      ('Dot-4c-Tower7-Energy-2026-12-24','TowerVolumeInterface.lean'),
      ('Dot-4c-Tower8-Volume-2026-12-24','TowerHeightIntegral.lean'),
      ('Dot-C07-RefinedPhysicalRowsLean-2026-12-25','C07RefinedRows.lean'),
      ('Dot-4c-Tower8-Volume-2026-12-24','TowerVolumeRowEnclosures.lean'),
      ('Dot-4c-Tower8-Volume-2026-12-24','TowerVolumeRowIntervals.lean'),
      ('Dot-4c-Tower8-Volume-2026-12-24','TowerVolumeReachable.lean'),
      ('Dot-4c-Tower8-Volume-2026-12-24','TowerVolumeSplit.lean'),
      ('Dot-C07-PhysicalStateBridge-2026-12-25','C07PhysicalReduction.lean'),
      ('Dot-C07-PhysicalStateBridge-2026-12-25','C07PhysicalLiteral.lean'),
      ('Dot-C07-LiteralSubstitutionLean-2026-12-25','C07LiteralSubstitution.lean'),
      ('Dot-4c-Signed-Row-Envelope-2026-12-25','README.md')]
    for d,f in source_files if audit_root is not None else []:
        p=audit_root/d/f; h=sha(p); checked[f'{d}/{f}']=h
        manifest=(audit_root/d/'SHA256SUMS').read_text(encoding='utf-8-sig')
        assert any(line.split(None,1)[0].lower()==h and line.split(None,1)[1].strip()==f for line in manifest.splitlines() if line.strip()),(d,f)
    if audit_root is not None: assert checked==pins
    return dict(rho=str(rho),first_iterate_max_exact=str(one_max),first_iterate_max_row=one_row,root_index=root_index,root_weight=root_weight,first_iterate_root_bound=str(one_max*root_weight),first_iterate_root_ratio=str(one_max*root_weight/rho**2),maximum_exact=str(maximum),maximum_display=float(maximum),
                maximum_row=maxrow,minimum_slack_exact=str(slack),minimum_slack_row=minrow,
                bins=N,rows=2*N,low_high_mixed_counts=counts,operator_envelopes=ec,
                weight_min=min(w),weight_max=max(w),geometry_controls=tested,
                negative_control='rho-1/10000 fails',weight_hash=sha(P/'weights.json'),
                source_hashes=pins)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);a.add_argument('--audit-root',type=Path);args=a.parse_args()
    j=verify(args.audit_root)
    if args.compare: assert json.loads(json.dumps(j))==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(j,indent=2,sort_keys=True))
