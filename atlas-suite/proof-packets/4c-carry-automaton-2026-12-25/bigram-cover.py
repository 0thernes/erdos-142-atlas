from itertools import product
from collections import Counter
from pathlib import Path
import json
fixtures='''79 001020 010200 020010
123 0011000120 0100112000 0120000110
159 0021101 0100211 0110021
186 101211 110121 112101
221 2002110 2021100 2110020
235 0001201210 0100012120 0121200100
247 0021201121 0120021211 0211212001
359 012002022 012200202 020022012
374 0112202 0201122 0220112
430 0102212212 0122122102 0212101222
444 1021222112 1121210222 1221122102
461 200220210 202022100 210200220
478 2011010221 2102201011 2201021101
484 202212 212022 221202
498 2112201 2122011 2201121'''
def mask_words(words):
    m=0
    for w in words:
        for a,b in zip(w,w[1:]):m|=1<<(3*int(a)+int(b))
    return m
def verify_words(w,k):
    assert len(set(map(len,w)))==1 and len(set(w))==3
    x,y,z=map(lambda a:int(a,3),w)
    assert x<y<z and x+z==2*y
    assert all(a[:k-1]==w[0][:k-1] and a[1-k:]==w[0][1-k:] for a in w)
    c=[Counter(a[i:i+k] for i in range(len(a)-k+1)) for a in w]
    assert c[0]==c[1]==c[2]
    return [x,y,z]
rows=[]
for line in fixtures.splitlines():
    m,*w=line.split();m=int(m)
    z=verify_words(w,2);assert mask_words(w)==m
    rows.append({'mask':m,'words':w,'integers':z})
def matrix(m):return [[int(bool(m&(1<<(3*i+j)))) for j in range(3)] for i in range(3)]
def det(A):return A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])-A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])+A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])
def spectral(A):
    T=sum(A[i][i] for i in range(3));P=sum(A[i][i]*A[j][j]-A[i][j]*A[j][i] for i in range(3) for j in range(i+1,3));D=det(A)
    return next(x for x in (8-4*T+2*P-D,12-4*T+P,6-T,1) if x)!=abs(next(x for x in (8-4*T+2*P-D,12-4*T+P,6-T,1) if x))
def spectral_cert(A):
    R=[[i==j or bool(A[i][j]) for j in range(3)] for i in range(3)]
    for k in range(3):
        for i,j in product(range(3),repeat=2):R[i][j]|=R[i][k] and R[k][j]
    comps={tuple(j for j in range(3) if R[i][j] and R[j][i]) for i in range(3)}
    high=False
    for s in comps:
        ge=le=False
        for v in product(range(1,4),repeat=len(s)):
            t=[sum(A[i][j]*v[k] for k,j in enumerate(s)) for i in s]
            if all(x<=2*y for x,y in zip(t,v)):le=True
            if all(x>=2*y for x,y in zip(t,v)) and any(x>2*y for x,y in zip(t,v)):ge=True
        assert le != ge
        high |= ge
    return high
high=[]
for m in range(512):
    A=matrix(m);b=spectral(A);c=spectral_cert(A)
    assert b==c
    if b:
        high.append(m);assert any(m&r['mask']==r['mask'] for r in rows)
assert len(high)==58
w3=['200121010201','201012102001','201210200101'];z3=verify_words(w3,3)
assert mask_words(w3)&((1<<4)|(1<<8))==0
out={'rules':512,'spectral_above_two':58,'fixtures':rows,'trigram_example':{'words':w3,'integers':z3},'scope':'Exact finite base-3 stationary nearest-neighbor rules, score determined by ordered adjacent-pair counts and both end digits, every fiber must be AP-free. No global sub-2 disproof.'}
Path('bigram-cover.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps({'rules':512,'high':len(high),'witnesses':len(rows),'trigram':z3}))
