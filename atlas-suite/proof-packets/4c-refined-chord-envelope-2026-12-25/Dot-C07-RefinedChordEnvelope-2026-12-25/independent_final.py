from pathlib import Path
from fractions import Fraction as Q
from math import comb
from hashlib import sha256
import json,sys,time
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(100000)
P=Path(__file__).parent;R=P.parent
C=Path(sys.argv[1])
assert sha256(C.read_bytes()).hexdigest()=="aa4a4cf7fbceaeda367a0d4beeeaea6c7b76bc745ae96fd87b6c1b50dff2353e"
cp=json.loads(C.read_text())
input_hashes=json.loads((P/"input-chart-hashes.json").read_text())
def power(d):
    v={int(k):Q(x) for k,x in d.items()}
    return [v.get(k,Q(0)) for k in range(max(v)+1)]
def coeff(v,l,h):
    n=len(v)-1;w=h-l
    p=[sum(v[k]*comb(k,j)*l**(k-j)*w**j for k in range(j,n+1)) for j in range(n+1)]
    return [sum(p[k]*Q(comb(j,k),comb(n,k)) for k in range(j+1)) for j in range(n+1)]
def test_poly(v,d,l,h,depth=0):
    N=coeff(v,l,h);D=coeff(d,l,h)
    assert min(D)>0
    if min(N)>=0:
        return (1,depth,min(N)/max(D))
    if min(N[0],N[-1])<0 or depth>=8:raise AssertionError('actual lower enclosure cannot certify the required chord')
    mid=(l+h)/2
    a=test_poly(v,d,l,mid,depth+1);b=test_poly(v,d,mid,h,depth+1)
    return (a[0]+b[0],max(a[1],b[1]),min(a[2],b[2]))
def test(c,kind,j,n,gap):
    l=Q(c['normalized_left']);h=Q(c['normalized_right']);w=(Q(c['right'])-Q(c['left']))/(h-l)
    idx=2*c['tier']+c['half'] if kind=='pre' else c['bin']
    co=Q(cp['c_pre_1e6' if kind=='pre' else 'c_mark_1e6'][idx],10**6)
    a,b=Q(j,n),Q(j+1,n)
    L,H=(max(a,l)-l)/(h-l),(min(b,h)-l)/(h-l)
    assert 0<=L<H<=1 and max(a,l)==a and min(b,h)==b
    threshold=Q(c['threshold'])
    # Independent power basis: goal(A+s*z), where local z∈[0,1].
    slope=co*w*w*(1-a-b)
    y0=gap-threshold+co*w*w*a*(1-a)+slope*(l-a)
    y1=slope*(h-l)
    N=power(c['numerator_power']);D=power(c['denominator_power'])
    if D[0]<0:N=[-x for x in N];D=[-x for x in D]
    k=max(len(N),len(D)+1);V=[Q(0)]*k
    for i,v in enumerate(N):V[i]+=v
    for i,v in enumerate(D):V[i]-=y0*v;V[i+1]-=y1*v
    leaves,depth,minimum=test_poly(V,D,L,H)
    return {'subcell':j,'leaves':leaves,'depth':depth,'min_margin':str(minimum)}
patches={('pre',31,0,5):P/'pre/Pre-15-0-1-000.json',('pre',31,0,6):P/'pre/Pre-15-0-1-001.json',('marked',23,0,15):P/'endpoint/Chart-23-0-000.json'}
assert len(patches)==3
result=[];used=set();start=time.monotonic()
for kind,d,prefix,n,gap in [('pre','Dot-C07-PreMarked-EnclosureSweep-2026-12-25','Pre-',8,Q(137000,10**15)),('marked','Dot-C07-AllMarked-Baseline-Sealed-2026-12-25','Chart-',16,Q(28265,10**15))]:
    base=Path(sys.argv[2 if kind=="pre" else 3]); hashes=input_hashes[kind]
    for name in sorted(hashes):
        if not name.startswith(prefix) or not name.endswith('.json'):continue
        path=base/name;raw=path.read_bytes();assert sha256(raw).hexdigest()==hashes[name]
        c=json.loads(raw);idx=2*c['tier']+c['half'] if kind=='pre' else c['bin'];cls=c['class']
        assert c['normalized_left']=='0' and c['normalized_right']=='1'
        for j in range(n):
            key=(kind,idx,cls,j);assert key not in used;used.add(key)
            target=c;src=path
            if key in patches:
                src=patches[key];target=json.loads(src.read_text())
                check=json.loads(Path(str(src)+'.replay.json').read_text())
                assert check['status']=='PASS' and check['error_expression_verified']
                if kind=='marked':assert check['removable_endpoint_divisions_verified']==90
                assert (target['bin'] if kind=='marked' else 2*target['tier']+target['half'])==idx and target['class']==cls
            r=test(target,kind,j,n,gap);r.update({'kind':kind,'idx':idx,'class':cls,'patched':key in patches,'source_sha256':sha256(src.read_bytes()).hexdigest(),'source_chart':src.name})
            result.append(r)
        if len(result)%160==0:print('verified',len(result),'elapsed',round(time.monotonic()-start,2),flush=True)
want={('pre',idx,cls,j) for idx in range(94) for cls in range(2) for j in range(8)}|{('marked',idx,cls,j) for idx in range(24) for cls in range(2 if idx<7 else 1) for j in range(16)}
assert used==want and len(result)==2000
m=min(Q(r['min_margin']) for r in result)
assert m>=0
out={'status':'PASS','source_coeff_sha256':sha256(C.read_bytes()).hexdigest(),'verified_charts':219,'verified_subcells':len(result),'patched_subcells':sum(r['patched'] for r in result),'minimum_margin_exact':str(m),'minimum_margin_display':float(m),'maximum_refinement_depth':max(r['depth'] for r in result),'total_bernstein_leaves':sum(r['leaves'] for r in result),'rows':result,'scope':'Exact independent power-basis recomputation of all required v65 continuous piecewise-linear pre/marked residual chords from independently replayed rational lower enclosures. Does not itself prove literal Lean profile or all-state refined rate.'}
(P/'independent-final.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k not in ('rows','minimum_margin_exact')})
