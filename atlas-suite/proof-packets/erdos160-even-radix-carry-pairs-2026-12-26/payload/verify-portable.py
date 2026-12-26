from pathlib import Path
from itertools import product
import hashlib,json,subprocess,argparse
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def parts(n):
    def visit(a,m):
        if len(a)==n:
            yield tuple(a);return
        for v in range(m+2):
            yield from visit(a+[v],max(m,v))
    return visit([0],0)
def weak(c):
    q=len(c)
    return all(len({c[(a+j*d)%q] for j in range(4)})>=3
               for a in range(q) for d in range(1,q) if 2*d!=q)
def anti(c):
    q=len(c)
    return all(c[a]!=c[a+q//2] for a in range(q//2))
def carry(c):
    q=len(c)
    # alternative actual carry: test physical pair repeated high digit
    for a in [0,q//2]:
        for b,l in product(range(q),repeat=2):
            x=a+q*b; d=q*l+q//2
            ys=[c[((x+j*d)//q)%q] for j in range(4)]
            if ys[0]==ys[2] and ys[1]==ys[3]:return False
    return True
def prod(A,B):
    q=len(A)
    return [(A[x%q],B[x//q]) for x in range(q*len(B))]
def admiss(c):return anti(c) and weak(c) and carry(c)
ap=argparse.ArgumentParser();ap.add_argument('--primary',type=Path,required=True);ap.add_argument('--repo',type=Path,required=True);a=ap.parse_args()
p=a.primary
assert sha(p/'SHA256SUMS')=='0745337c9575bafcbd7d4cf23236494e2197ab96e43e29d62a85f5731bee5179'
for row in (p/'SHA256SUMS').read_text().splitlines():
    h,f=row.split('  ',1);assert sha(p/f)==h
census={}; seam=0
for q in (4,6,8,10):
    good={}; N=0
    for c in parts(q):
        N+=1
        if not anti(c) or not weak(c):continue
        C=carry(c)
        if q<=6:
            assert weak(prod(c,c))==C
            seam+=1
        if C:
            k=max(c)+1
            good[k]=good.get(k,0)+1
    census[q]={'all_partitions':N,'minimum':min(good),'count_minimum':good[min(good)]}
assert [census[q]['minimum'] for q in (4,6,8,10)]==[4,6,6,6]
assert census[10]['count_minimum']==45
maps=[row['map'] for row in json.loads((p/'witnesses.json').read_text())]
assert all(admiss(c) for c in maps)
mixed=0
for A,B in product(maps[:4],repeat=2):
    C=prod(A,B)
    assert admiss(C)
    q=len(C)
    for x,d in product(range(q),range(1,q)):
        assert len({C[(x+j*d)%q] for j in range(3)})>=2
        mixed+=1
wrap=[]
for w in json.loads((p/'source-countercontrols.json').read_text()):
    raw=(a.repo/w['path']).read_bytes()
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==w['git_blob']
    assert hashlib.sha256(raw).hexdigest()==w['sha256']
    vec=[int(x) for x in raw.split()]
    q=len(vec);assert q==w['q'] and len(set(vec))==w['k']
    ap=w['bad_wrapped_AP']; xx=[(ap['a']+i*ap['d'])%q for i in range(4)]
    yy=[vec[x] for x in xx]
    assert len(set(xx))==4 and len(set(yy))<3 and xx==ap['vertices'] and yy==ap['labels']
    assert ap['d']!=0 and max(xx)-min(xx)>3*ap['d']
    wrap.append([q,xx,yy])
print(json.dumps({'independent_full_partition_census':census,'exact_weak_cyclic_two_digit_seams_q4_q6':seam,'mixed_3AP_controls':mixed,'local_maps':len(maps),'pinned_wrap':wrap},indent=2))
