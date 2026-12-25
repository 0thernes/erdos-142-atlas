from pathlib import Path
import hashlib,json,re,subprocess,itertools,sys
D=Path(__file__).resolve().parent;repo=Path(sys.argv[1]);commit='416486b01fa50e87ffe1b598c9950ddb176c395f';path='Wave8Crowns/SarkozyIntervalMomentCRT.lean';raw=subprocess.check_output(['git','-C',str(repo),'show',commit+':'+path]);source=raw.decode('utf8');blob=subprocess.check_output(['git','-C',str(repo),'rev-parse',commit+':'+path]).decode().strip();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==blob
ps=[3,7,11,31,59,103];weights=[14,8,9,8,5,3];p,q,L=187,250,47;rows=[];pairs=0
for prime,w in zip(ps,weights):
 m=re.search(r'def paley'+str(prime)+r' : List Nat := \[([^]]+)\]',source);assert m;chain=[int(x.strip()) for x in m[1].split(',')];assert len(set(chain))==len(chain) and all(0<=x<prime for x in chain);qr={x*x%prime for x in range(1,prime)};assert len(qr)==(prime-1)//2
 for i,j in itertools.combinations(range(len(chain)),2):
  delta=(chain[j]-chain[i])%prime;assert delta in qr and (-delta)%prime not in qr;pairs+=1
 t=len(chain);Q=prime*t;b=prime*prime;left=Q**(q*L);right=b**(p*L)*t**(p*w);negative=b**(p*L)*t**(p*(w-1));assert left<=right and left>negative
 rows.append({'prime':prime,'chain':chain,'size':Q,'modulus':b,'height':t,'weight':w,'exactPoweredComparisonPass':True,'oneLessWeightFails':True,'leftBits':left.bit_length(),'rightBits':right.bit_length()})
assert sum(weights)==L and 187*10**12<250*758076596813
z={'pinnedRepo':str(repo.name),'sourceCommit':commit,'sourcePath':path,'sourceGitBlob':blob,'sourceSha256':hashlib.sha256(raw).hexdigest(),'ratios':{'upper':[p,q],'target':[758076596813,10**12],'budgetDenominator':L},'components':rows,'checkedForwardPairs':pairs,'scope':'Exact arithmetic independent source replay. Six fixed chain-free-digit lifts only, with arbitrary word depths and canonical additive-height CRT. One-less-weight controls fail these sufficient certificates, not mathematical necessity.'}
print(json.dumps({k:v for k,v in z.items() if k!='components'}));print('six positive exact certificates and six one-less-weight controls pass')
