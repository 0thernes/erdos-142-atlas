"""Arithmetic checks for the signed-memory note. Requires the v3 witness repository."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from subprocess import check_output
import sys
if not __debug__:
    raise RuntimeError('Run without -O')
v3=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[3]/'01_Canonical_Repos/Research/erdos-142-behrend-4c-record-v3'
ref='785182aff1b6a3ab93450a113e1a50b3d26dbe70'
for name,expected in [('verify_independent.py','7f2ceae2b3fe335f034361a865f475d68fb5f307'),('witness_n73728.json','d8d1a510a74b363bc5ca416d94ccbca41d2309ef')]:
    git=['git','-C',str(v3)]
    assert check_output(git+['rev-parse',ref+':'+name]).decode().strip()==expected
    blob=check_output(git+['cat-file','blob',expected])
    actual=(v3/name).read_bytes()
    assert actual==blob or (name.endswith('.py') and actual.replace(b'\r\n',b'\n')==blob)
    print(name,expected,sha256(actual).hexdigest())
assert sha256(actual).hexdigest()=='273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc'
n=73728
r,B=F(27172,n),F(n,62100)
beta=1/(2*r)
g,T=B-beta,666*B/n
d,c=F('.00216'),F('-.00045')
k=F('.007')
lam=F('.580518449')
def show(name,x):
    print(name,'=',x,'(rounded',format(float(x),'.13g')+')')
b0=B-6*d
bt=B*(1-3*T)
bp=-3*B+6*d/T
assert F('1.149')<bt<b0<F('1.175') and -F('2.36')<bp<0
assert abs(g)<F('.17') and d/T<F('.202') and abs(c)/T<F('.042')
show('marked b minimum',bt)
assert (F('.5')-4*d)/B>F('.4')
assert (F('.5')+2*d)/bt<F('.45')
assert bt*F(2,3)-2*d>F('.5')+T
assert (4*d/T+F('2.36')*F('.45'))/bt < F('1.64')
assert abs(g)*F('1.64')+4*F('.042')<F('.45')
dx=F('.808')*(F('.45')+F(1,3))+F('2.36')*(F('.45')**2+F(1,9))/2
assert dx<F('1.01') and -2*bp*dx/bt<F('4.16')
curv=(F('.009')+F('.213')*F('.17'))*F('4.16')+F('.001')*F('1.64')**2+F('.0044')*F('1.64')*F('.45')+F('.001')*F('.45')**2
assert curv<F('.20')
show('smooth contribution bound',curv)
weights={1:F(2,3),-2:F(1,3)}
gamma={s:B+(2*s-2)*d/T for s in weights}
a=sum(weights[s]*gamma[s]**2 for s in weights)
h=sum(weights[s]*abs(s*gamma[s]) for s in weights)
assert a>F('.93') and h<F('.81')
endpoint=a*(-F('.795')/2+(F('.009')+F('.17')*F('.213'))/F('1.149'))+2*h*F('.042')*F('.425')
show('weighted boundary bound',endpoint)
assert endpoint<-F('.30')
phi=3/(4*lam)*(F('.20')-F('.30'))+2*lam*F('2.36')/64
assert phi<0
show('marked curvature upper bound',phi)
assert F('.001')+2*B*F('.0092')+B**2*F('2.101')<5
assert B*F('.00004')/2<F('.00003')
for label,j,w in [('ordinary','0','.15'),('D','.000001','.75'),('U','.00003','.4')]:
    margin=F('8e-10')*F(w)-F(5,8*n*n)-F(j)/(4*n)
    assert margin>0
    show('chord slack '+label,margin)
def log_bounds(x):
    z=(x-1)/(x+1)
    assert 0<z<1
    lo=sum(2*z**(2*i+1)/(2*i+1) for i in range(24))
    return lo,lo+2*z**49/(49*(1-z*z))
l,u=log_bounds(1/lam)
p,q=log_bounds(F(2))
assert F('2.505332198191')**2 < 8*l/q <= 8*u/p < F('2.505332198192')**2
print('PASS 2.505332198191 < sqrt(8 log2(1/lambda)) < 2.505332198192')
print('Checks use the stated profile bounds. Run the pinned finite verifier separately.')
