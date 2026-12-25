from pathlib import Path
import math,json
def prime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
def iroot(n,k):
    lo,hi=0,n+1
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<=n:lo=m
        else:hi=m
    return lo
cases=[];checks=0
for k,base in [(3,40),(4,20),(5,12)]:
    p=base**k+1
    while not prime(p):p+=1
    q=iroot(p,k)
    assert q==base and q>=2*k and p<2*q**k
    for D in (q*q//2,q*q, p//q, p//4):
        if D>=p:continue
        I=[i for i in range(k) if D*q**i>=p]
        R=len(I)
        assert D<=q**(R+2)
        rows=[]
        for i in I:
            den=q**(i+1);num=p*(q//2)
            j=(2*num+den)//(2*den)
            assert 1<=j<=D
            residue=[j*q**h%p for h in range(k)]
            assert q*abs(2*residue[i]-p)<=2*p
            assert all(q*min(x,p-x)<=p for h,x in enumerate(residue) if h!=i)
            checks+=k
            rows.append(dict(i=i,j=j,residues=residue))
        cases.append(dict(k=k,q=q,p=p,D=D,R=R,masks=rows))
out=dict(status='PASS',integer_coordinate_checks=checks,cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS',checks,'coordinate checks',len(cases),'power ladder regimes')
