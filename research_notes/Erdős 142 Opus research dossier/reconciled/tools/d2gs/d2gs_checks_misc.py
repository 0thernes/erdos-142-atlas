# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
import math, itertools, json
from fractions import Fraction
def load(f):
    d={}
    for l in open(f):
        l=l.strip()
        if not l or l[0]=='#': continue
        a,b=l.split()[:2]; d[int(a)]=int(b)
    return d
r3=load('b003002.txt'); cap=load('b304884.txt'); cnt=load('b262347.txt'); i3=load('b051013.txt')
out={}
print('r3(100),r3(150),r3(123),r3(211):',r3[100],r3[150],r3[123],r3[211], 'max n', max(r3))
out['r3']=[r3[100],r3[150],r3[123],r3[211]]
# own spectrum table vs b-file r3 and counts of maximum sets (A262347)
spec={}
for l in open('my_maxspec.tsv'):
    if l.startswith('n'): continue
    n,s,c=map(int,l.split()); spec.setdefault(n,{})[s]=c
mism=[n for n in range(1,41) if max(spec[n])!=r3[n]]
print('r3 top endpoint mismatches vs b003002 n<=40:',mism)
cmis=[n for n in range(1,41) if spec[n][max(spec[n])]!=cnt.get(n)]
print('max-set counts vs A262347 mismatches n<=40:',cmis, [ (n,spec[n][max(spec[n])]) for n in (5,7,14,19,23,29,30)])
uniq=[n for n in range(1,41) if spec[n][max(spec[n])]==1]
print('unique-optimum n<=40:',uniq)
# 27^11
print('27^11 =',27**11, f"{27**11:,}", len(str(27**11)))
# constants
c_beh=2*math.sqrt(2*math.log(2)); c_ehps_nat=2*math.sqrt(math.log(24/7)); c_555=2*math.sqrt(math.log(250/73))
print('2sqrt(2ln2)=',c_beh,' EHPS nat',c_ehps_nat,' 555',c_555, ' EHPS base2',2*math.sqrt(math.log2(24/7)), ' 2sqrt2',2*math.sqrt(2))
print('2.667*sqrt(ln2)=',2.667*math.sqrt(math.log(2)), ' ratio 2.667/2.219=',2.667/2.219010)
alpha=math.log(2)/math.log(3)
for nm,c in (('beh nat',c_beh),('EHPS nat',c_ehps_nat),('555',c_555),('2.667 as nat',2.667),('2.828 as nat',2*math.sqrt(2))):
    L=(c/(1-alpha))**2; print(nm,'crossover vs Cantor: log10 N =',L/math.log(10))
# GR97 constants
print('rounding loss const sqrt2*(ln2)^1.5/8 =', math.sqrt(2)*math.log(2)**1.5/8, ' ln2/(4 d*) coeff (ln2)^1.5/(4 sqrt2)=', math.log(2)**1.5/(4*math.sqrt(2)))
# numeric ripple check: min over integer d of g(d) - g(d*) exact bound
def g(d,lnN): return d*math.log(2)+2*lnN/d
for e in (10,100,100000):
    lnN=e*math.log(10); ds=math.sqrt(2*lnN/math.log(2)); 
    best=min(g(d,lnN) for d in (math.floor(ds),math.ceil(ds)))
    print('log10N',e,'max loss factor over worst d* position <=',math.exp(0.102/math.sqrt(lnN)),' actual at this N: exp(best-g*)=',math.exp(best-g(ds,lnN)))
# ratio-remark arithmetic
for ex,name in ((6,'Raghavan 1/6'),(9,'Bloom-Sisask 1/9'),(12,'Kelley-Meka 1/12')):
    m=next(m for m in range(3,10000) if math.ceil(math.log2(m))>ex)
    print(name,'-> smallest m with 1/ceil(log2 m) < 1/%d is %d'%(ex,m))
# cap_3(Z_p) primes
primes=[p for p in range(3,62) if all(p%q for q in range(2,int(p**.5)+1))]
print('cap3 primes:',[(p,cap[p]) for p in primes])
# GR124 observation: beta_3(D)=max_{P>D} cap(Z_P)/P  for 13<=D<=38 with claimed ladder
claimed={}
for D in range(13,19): claimed[D]=Fraction(6,19)
for D in range(19,27): claimed[D]=Fraction(8,27)
claimed[27]=Fraction(2,7); claimed[28]=Fraction(8,29)
for D in range(29,37): claimed[D]=Fraction(10,37)
for D in (37,38): claimed[D]=Fraction(10,39)
bad=[]
for D in range(13,39):
    m=max(Fraction(cap[P],P) for P in range(D+1,80))
    if m!=claimed[D]: bad.append((D,m,claimed[D]))
print('GR124 observation mismatches (P<80 only):',bad)
m12=max(Fraction(cap[P],P) for P in range(13,80)); print('D=12: max cap/P=',m12,float(m12),' vs 56/177=',float(Fraction(56,177)))
# 3/13 for 39..51
bad2=[(D,max(Fraction(cap[P],P) for P in range(D+1,80))) for D in range(39,52) if max(Fraction(cap[P],P) for P in range(D+1,80))!=Fraction(3,13)]
print('D=39..51 vs 3/13 mismatches (P<80):',bad2)
print('cap[52]=',cap[52], cap[26], cap[28], cap[39])
json.dump(out,open('checks_misc.json','w'))
