"""Independent certificate decoder and set constructor. Standard library, Python 3.10+."""
import json,math,re
from pathlib import Path
here=Path(__file__).resolve().parent
data=json.loads((here/'tables.json').read_text(encoding='utf8'))

def require(ok,where):
    if not ok:raise ValueError(where)

def interval(k,l,h,A):
    """Integer bit-parallel scan. Each (k-1)-run can cover either neighboring site."""
    require(len(set(A))==len(A) and all(0<=x<l for x in A),('fit',k,l,h))
    bits=sum(1<<x for x in A)
    covered=bits
    for d in range(1,(l-1)//(k-2)+1):
        runs=bits
        for i in range(1,k-1):
            runs &= bits >> (i*d)
            if not runs:break
        require(not (runs & (bits>>((k-1)*d))),('forbidden',k,l,d))
        covered |= runs >> d | runs << ((k-1)*d)
    require((covered+1) & ((1<<h)-1) == 0,('uncovered',k,l,h))

def build(k,n):
    row=data[str(k)]
    a=row['cfg'][0]
    if n<0:raise ValueError('negative length')
    if n<k-1:return list(range(n))
    if n>=a*(k+1):
        return [(k+1)*x+y for x in build(k,n//(k+1)) for y in range(1,k)]
    for l,h,A in row['rows']:
        if l<=n and n+int(n>=a)<=h:return A[:]
    raise ValueError(('missing row',k,n))

def test(k):
    record=data[str(k)]
    a,p,q,r,s=record['cfg']
    b,g=k+1,k-1
    D=list(range(1,k))
    require(0<q<p and 0<s<r and b**q<g**p and g**r<b**s,('exponent',k))
    interval(k,b,b,D)
    for x in range(b):
        for d in range(1,b):
            require(any((x+i*d)%b not in D for i in range(k)),('cyclic',k,x,d))
    src=(here/record['module']).read_text(encoding='utf8')
    require(f"def G{k} : List Nat := "+json.dumps(D,separators=(',',':')) in src,('alphabet',k))
    require(f"Factored {k} {b} {g} {p} {q} {r} {s} n n" in src,('factor',k))
    rows=record['rows']
    require(rows[0][0]==g and any(l==a for l,h,A in rows),('range',k))
    for i,(l,h,A) in enumerate(rows):
        end=rows[i+1][0] if i+1<len(rows) else a*b
        require(l<end and end-1+int(l>=a)<=h,('strip',k,l,h,end))
        interval(k,l,h,A)
        for j,t in [(p,q),(r,s)]:
            require(len(A)**j<=g**(j-t)*l**t,('cap',k,l))
        part=src.split(f'theorem row{k}_{l} ')[1].split('\n\n')[0]
        require(f"(l := {l}) (h := {h}) (A := "+json.dumps(A,separators=(',',':'))+")" in part,
                ('source',k,l))
    lengths=set(range(0,2*a*b+1))
    for j in (1,2,3):
        for high in (1,a):
            for step in (-1,0,1):lengths.add(high*b**j+step)
    for n in sorted(lengths):
        B=build(k,n)
        interval(k,n,n+int(n>=a),B)
        require(len(B)**r<=g**(r-s)*n**s, ('upper',k,n))
    return dict(k=k,alpha=math.log(g)/math.log(b),coefficient=g**(1-math.log(g)/math.log(b)),
                rows=len(rows),modular_tests=b*(b-1),intervals=len(lengths),largest=max(lengths))

def paper():
    tex=(here/'main.tex').read_text(encoding='utf8')
    printed={}
    for k,l,h,word in re.findall(r'\\cert\{(\d+)\}\{(\d+)\}\{(\d+)\}\{([A-F0-9]+)\}',tex):
        mask=int(word,16)
        A=[x for x in range(mask.bit_length()) if (mask>>x)&1]
        printed.setdefault(k,[]).append([int(l),int(h),A])
    require(printed=={k:d['rows'] for k,d in data.items()},'LaTeX table mismatch')

if __name__=='__main__':
    paper()
    print(json.dumps([test(int(k)) for k in data],indent=2))
