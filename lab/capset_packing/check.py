"""Exact independent audit of Atlas 4a. Reads declarations, never imports the upstream checker."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from math import comb, prod
import sys, hashlib, re, json
if not __debug__: raise RuntimeError('Assertions required')
base=Path(sys.argv[1])
def source(file):return (base/(file+'.lean')).read_text(encoding='utf-8-sig')
def digest(p):return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n') if p.suffix in ('.lean','.py') else p.read_bytes()).hexdigest()

def flag():
    text=source('FlagTable22222')
    masks={}
    for i,block in re.findall(r'def maskChunk(\d+).*? :=(.*?)(?=\ndef )',text,re.S):
        for j,sub in re.findall(r'^  \| (\d+) => match k % 25 with\n((?:    .*\n)+)',block,re.M):
            for h,value in re.findall(r'^    \| (\d+) => (\d+)',sub,re.M):
                idx=int(i)*125+int(j)*25+int(h)
                assert idx not in masks
                masks[idx]=int(value)
    V=(frozenset({0}),frozenset({0,1}),frozenset({0,2}),frozenset({0,3}),frozenset(range(4)))
    profiles=list(product(V, repeat=5))
    def rk(U):return len(U).bit_length()-1
    def index(P):return sum(V.index(v)*5**j for j,v in enumerate(P))
    def up(P):
        for d,x in enumerate(P):
            for y in V:
                if x<y and len(y)==2*len(x):
                    yield d,P[:d]+(y,)+P[d+1:],3*d+(V.index(y)-1 if y!=V[-1] else 0)
    lower,upper=defaultdict(list),defaultdict(list)
    edges=set()
    mass=0
    for P in profiles:
        value=masks.get(index(P),0)
        dims=tuple(map(rk,P))
        r=sum(dims)
        for j,Y,bit in up(P):
            if value>>bit&1:
                value-=1<<bit
                assert r<=4
                lower[P].append(j);upper[Y].append(j);edges.add((P,Y))
                free=lambda k:sum(2-z for z in dims[k+1:])
                shear=sum(x*free(k) for k,x in enumerate(dims))
                mass+=2**(shear+r+free(j))*prod(16-2**i for i in range(r))
        assert value==0
    for side in (lower,upper):
        assert all(len(set(lst))==1 and len(lst)<=2 for lst in side.values())
    for P in profiles:
        if sum(map(rk,P))>3:continue
        rises={v:d for d,v,_ in up(P)}
        arcs=defaultdict(set)
        for x,y in permutations(rises,2):
            z=tuple(frozenset(u^v for u in a for v in b) for a,b in zip(x,y))
            if (x,z) in edges:arcs[x].add(y)
        for x in rises:
            for y in arcs[x]:
                assert x not in arcs[y] or rises[x]==rises[y]
                assert all(x not in arcs[z] for z in arcs[y])
    assert (len(edges),mass)==(1379,370150337740800)
    return Q(31,32)*Q(mass,2**50)
def pivot():
    pairs=re.findall(r'\((\d+),\s*(\d+)\)',source('PivotCodeS28').split('def codewords')[1].split(']')[0])
    assert len(pairs)==833
    drops=set();area=Q()
    for shift,mask in pairs:
        n=int(mask)
        assert n.bit_length()<=24 and bin(n).count('1')==10
        bits=[j for j in range(24) if n>>j&1]
        s=sum(bits)-45
        assert s==int(shift) and 0<=s<=28
        area+=Q(1,2**s)
        for v in bits:
            assert n-2**v not in drops
            drops.add(n-2**v)
    assert len(drops)==8330
    assert area==Q(299346883,268435456)
    B=Q(322043210,10**9)
    product_floor=prod(1-Q(1,2**j) for j in range(1,41))*(1-Q(1,2**40))
    exact=product_floor*area*Q(sum(comb(127,k) for k in range(10,114)),2**127)
    assert exact>B
    return B,exact

def lines(S):
    S=set(S)
    def third(a,b):return sum((-(a//3**j+b//3**j)%3)*3**j for j in range(7))
    return [(x,y,z) for x,y in combinations(sorted(S),2) if (z:=third(x,y)) in S and y<z]
def alphabets():
    text=source("Alphabets7D")
    def get(n,size=1):
        s=re.search(r"^def "+n+r"\s*:[^=]*=\s*(.*)$",text,re.M)[1]
        L=[int(k) for k in re.findall(r'\d+',s)]
        assert len(set(L))==len(L)==size and max(L)<3**7
        return set(L)
    def split(z,p,n,I=set()):
        S=z|p|n|I
        assert len(S)==len(z)+len(p)+len(n)+len(I)
        c={v:i for i,x in enumerate((z,p,n)) for v in x}
        for L in lines(S):
            assert not set(L)&I and sum(c[t] for t in L)%3==0
        return S
    def cap(s):assert not lines(s);return s
    U=split(cap(get('U_zero',8)),cap(get('U_pos',64)),cap(get('U_neg',64)),get('U_iso',64))
    def group(a):
        return split(get(a+'_ctr'),cap(get(a+'_p',11)),cap(get(a+'_n',11)),get(a+'_iso',6))
    def side(a):
        return split(get(a+'_ctr'),group(a+'1'),group(a+'2'),get(a+'_iso',24))
    E,C=get('M_E',4),get('M_C',12)
    M=split(E|C,side('Mp'),side('Mn'))
    assert not E&C and not any(set(t)&E for t in lines(E|C))
    assert not M&U and len(M)==182 and len(U)==200
    assert all(len(set(t)&M)!=2 for t in lines(M|U))
    colors=lambda t:(t//3+t//729)%3
    assert Counter(map(colors,C))=={0:4,1:4,2:4}
    assert all(len(set(map(colors,t)))==3 for t in lines(C))

groups=((18,), (46,78,198,170,226), (156,116,180,120,216), (39,135,75,139,99), (29,85,57,177,209), (109,173,205,229,233), (236,))
classes={atom:c for c,S in enumerate(groups) for atom in S}
slots=[2,3,5,6,7]
bit=lambda atom,k: (atom>>k)&1
def vertex(atom,r):
    a=bit(atom,0);b=1-bit(atom,1)
    return (1-b,1-a) if r else (a,b)
def score(atom,t):
    c=classes[atom]
    if c==6:return None
    if t==0:return [-10,-12,12,-1,19,23][c],[-9,3,9,-2,4,-8][c]
    if t==26:return [0,6,5,1,0,-6][c],[-8,-8,2,6,15,16][c]
    if t<=12:return [-8,-8,10,-2,16,16][c],[0,6,2,4,0,-6][c]
    return [0,6,5,1,0,-6][c],[-8,-8,2,6,16,16][c]
def sync():
    assert len(classes)==27
    for t in product(classes,repeat=3):
        if any(sum(bit(k,j) for k in t)==2 for j in range(2,8)):continue
        for half in (False,True):
            u,v=map(sum,zip(*(vertex(k,half) for k in t)))
            if len(set(t))!=1:assert u==2 or v==1
            if u==1 or v==2:
                assert u==v and 236 not in t
                for step in ([13,26] if half else [0,1]):
                    assert sum(score(k,step)[u-1] for k in t)<=-(step==0)
# Compute each half outward from its erased endpoint, then contract at both shared ports.
def half_tables(X,O,right):
    res=defaultdict(Counter)
    for i in (0,1):
        for d in (0,1):
            state={(i,(0,0)):1}
            for t in (range(26,12,-1) if right else range(13)):
                transitions=[Counter(),Counter()]
                for atom in classes:
                    src,dst=vertex(atom,right)
                    if right:src,dst=dst,src
                    h=1-bit(atom,4)
                    if t==0 and h!=d or t==26 and bit(atom,5)!=d:continue
                    w=prod(X if bit(atom,k) else O for k in slots if not (k==5 and t==26))
                    if t:w*=1+h
                    transitions[src][dst,score(atom,t)]+=w
                new=Counter()
                for (port,last),v in state.items():
                    for (dst,s),w in transitions[port].items():
                        idx=None if last is None or s is None else (last[0]+s[0],last[1]+s[1])
                        new[dst,idx]+=v*w
                state=new
            for (j,s),v in state.items():res[d,i,j][s]+=v
    return res

def count(X,O):
    A=half_tables(X,O,False);B=half_tables(X,O,True)
    def join(P,Q):
        total=sum(P.values())*sum(Q.values())
        p={k:v for k,v in P.items() if k is not None}
        q={k:v for k,v in Q.items() if k is not None}
        # Reject if one or both score sums are negative. Prefix sums count both failures.
        def reject(j):
            low=min(s[j] for s in q);high=max(s[j] for s in q)
            pre=[0]*(high-low+2)
            for s,m in q.items():pre[s[j]-low+1]+=m
            for k in range(1,len(pre)):pre[k]+=pre[k-1]
            return sum(m*pre[max(0,min(high+1,-s[j])-low)] for s,m in p.items())
        low=min(y for x,y in q); high=max(y for x,y in q)
        hist=[0]*(high-low+1)
        merged=sorted(q,reverse=True)
        prev=None;both=0
        for x,y in sorted(p,reverse=True):
            if x!=prev:
                while merged and merged[-1][0]<-x:
                    pt=merged.pop()
                    hist[pt[1]-low]+=q[pt]
                acc=[0]
                for v in hist:acc.append(v+acc[-1])
                prev=x
            both+=p[x,y]*acc[max(0,min(high+1,-y)-low)]
        raw=total-reject(0)-reject(1)
        return raw,raw+both
    out=[]
    for a,d in product(range(2),repeat=2):
        out.append(tuple(map(sum,zip(*(join(A[a,i,j],B[d,i,j]) for i,j in product(range(2),repeat=2))))))
    assert all(0<x<y for x,y in out)
    return tuple(map(list,zip(*out)))

def log2_bounds(x):
    # Rigorous log bounds via rational atanh, using powers of two to reduce to [1,2).
    assert x>0
    n=x.numerator.bit_length()-x.denominator.bit_length()
    if x<Q(2)**n:n-=1
    def core(v):
        assert 1<=v<=2
        u=(v-1)/(v+1)
        z=sum((2*u**j/j for j in range(1,51,2)),Q())
        return z,z+2*u**51/(51*(1-u*u))
    a,aa=core(x/Q(2)**n);b,bb=core(Q(2))
    return n+a/bb,n+aa/b

def rates(eta,B,z,s,v,p,q):
    D=12+44*s;N=48+2*D*v
    bounds=[]
    for b,x,R in [(249,Q(1,22),s),(635,1/D,v),(141,(4+4*z)/N,p),(181,Q(1,16),q)]:
        A=z*eta*b*x/3;W=z*127*B/(3*b*x)
        slack=16129*log2_bounds(A)[0]+127*log2_bounds(W)[0]-16128*b*log2_bounds(R)[1]
        assert slack>0
        bounds.append(int(slack*10**15))
    return N*p,64+128*q,bounds

def checkmatrix(K,T):
    # Direct characteristic polynomial evaluated at T^964 * 10^1072.
    a,b,c,d=K;num=10**1072*T.numerator**964;den=T.denominator**964
    return max(a,d)*den<num and (num-a*den)*(num-d*den)<b*c*den**2
def scaled(K,T):
    return [v*10**12*T.denominator**964//(10**1072*T.numerator**964) for v in K]

def verify():
    for name,h in json.loads(Path(__file__).with_name('inputs.json').read_text()).items():
        if name.endswith(('.lean','.py')):assert digest(base/name)==h,name
    eta=flag();assert eta==Q(175089423675,549755813888)
    B,Bfloor=pivot()
    alphabets()
    sync()
    print("flags, pivots, alphabets, triples OK",flush=True)
    rounds=[(10035554862143,10013912445657,10057858501097,10048917473352,16139758785,19262614365,22293697270),
        (10039966373681,10015632944462,10070861702895,10054994930967,16166486697,19270393511,22297158240),
        (10039972682503,10015635404586,10070880436034,10055003622946,16166525152,19270404637,22297163214)]
    data={'eta':str(eta),'B':str(B),'Bfloor':str(Bfloor),'rounds':[]}
    z=Q(2)
    for i,(s,v,p,q,X,O,t) in enumerate(rounds):
        XX,OO,gaps=rates(eta,B,z,*[Q(x,10**13) for x in (s,v,p,q)])
        assert X<XX*10**8 and O<OO*10**8
        K1,K2=count(X,O)
        J1=scaled(K1,Q(t,10**10))
        assert checkmatrix(K1,Q(t,10**10))
        definition=source("BootstrapRecord").split("def round%d : RoundCert"%i)[1].split('}')[0]
        expected=definition.split('⟨')[1].split('⟩')[0]
        for key,val in zip(('z','s','v','p','q','t'),(z,Q(s,10**13),Q(v,10**13),Q(p,10**13),Q(q,10**13),Q(t,10**10))):
            n,d=map(int,re.search(key+r' := \((\d+), (\d+)\)',definition).groups())
            assert Q(n,d)==val
        assert 'Xi := %d, Oi := %d,'%(X,O) in definition
        assert J1==list(map(int,expected.split(',')))
        print(i,J1,gaps,flush=True)
        data['rounds'].append(dict(z=str(z),X=X,O=O,t=t,log2_slack_lower_times_1e15=gaps,K1=K1,K2=K2,J1=J1))
        z=Q(t,10**10)
    target=Q(22297163382,10**10)
    J2=scaled(K2,target)
    assert J2==[415184596042,655351256041,363541641346,592610868388]
    assert checkmatrix(K2,target) and not checkmatrix(K1,target)
    assert not checkmatrix(K2,target+Q(1,10**10))
    assert checkmatrix(K2,target+Q(1,10**15))
    # compute tight lower threshold on the 15-digit grid
    lo=2229716338200000;hi=lo+10**5
    while hi-lo>1:
        mid=(lo+hi)//2
        if checkmatrix(K2,Q(mid,10**15)):lo=mid
        else:hi=mid
    assert lo==2229716338273918 and hi==lo+1
    lean=Path(__file__).with_name('CapTransfer.lean').read_text(encoding='utf8')
    literal=lean.split("def twoD : Mat2 := ⟨")[1].split("⟩")[0]
    assert list(map(int,literal.split(',')))==K2, 'Lean matrix literal mismatch'
    assert "def target : Nat := %d"%lo in lean and 'def denom : Nat := 10^15' in lean
    data['J2']=J2;data['strict_lower_15']=lo
    print('final exact matrix grid lower numerator at denominator 10^15',lo)
    return data
if __name__=='__main__':
    data=verify()
    out=json.dumps(data,indent=2)+'\n'
    if len(sys.argv)>2: Path(sys.argv[2]).write_text(out,encoding='utf-8')
    else:assert json.loads(Path(__file__).with_name('certificate.json').read_text())==data
