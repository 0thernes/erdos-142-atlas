from pathlib import Path
from fractions import Fraction as Q
from bisect import bisect_left,bisect_right
from itertools import accumulate
from collections import Counter,defaultdict
from hashlib import sha256
import json,re,time,math,sys
P=Path(__file__).parent;R=P.parent
base=Path(sys.argv[1])
raw=(base/'data/base_profile.json').read_bytes();assert sha256(raw).hexdigest()=='911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b'
data=json.loads(raw)
cert=(base/'scripts/cert_data_12288.json').read_bytes();assert sha256(cert).hexdigest()=='aa4a4cf7fbceaeda367a0d4beeeaea6c7b76bc745ae96fd87b6c1b50dff2353e'
cc=json.loads(cert);H=cc['heights'];assert len(H)==32768 and min(H)>=0 and max(H)<10**22
# Public source Lean segment-tree leaves independently checked against all heights.
source_heights=[]
for name,expected in [('HeightsOrd.lean','da0773e5c74fdc213335dae7df535232bcea8c716c3c2bc112e9bd8681327749'),('HeightsOth.lean','104aab706359ca77b4a8e84ee22a8135dec9f005fc7ea26a5ae5ce8730286b9f'),('HeightsMin.lean','746bee23319b1fd4c8fc2014e9b9b9d942c54ef9abdeacd632f0c48a63194f5c')]:
    payload=(base/'Tower4c'/name).read_bytes();assert sha256(payload).hexdigest()==expected
    vals=list(map(int,re.findall(rb'\.leaf\s+(\d+)',payload)))
    assert len(vals)==16384
    source_heights.append(vals)
LH=source_heights[0]+source_heights[1];assert LH==H
assert source_heights[2]==[min(a,b) for a,b in zip(*source_heights[:2])]
# Optional original separate authored Lean module, not distributed here.
historical_height_sha='49b5e0ced515fd1a102864e7a6eaf35996dcc1157697ff0e9cd15f8595442cec'
if len(sys.argv)>3:
    leanraw=Path(sys.argv[3]).read_bytes();assert sha256(leanraw).hexdigest()==historical_height_sha
    blocks=re.findall(rb'def block(\d+) : Array Nat := #\[([^\]]+)\]',leanraw)
    assert blocks
    assert [v for _,vals in sorted((int(k),[int(x) for x in s.split(b',' )]) for k,s in blocks) for v in vals]==H
N=98304;RATE=12288;COUNT=16384;S=10**24;L=Q(-1,2);END=Q(5,6)
B=Q(12288,10351);r=Q(36217,N);g=B-1/(2*r);k=Q(743,100000);xp=Q(40464,N);z1=B*xp;lam=Q(580518527690,10**12);mu=Q(580518528116805469013,10**21)
bmin=Q(114894,10**5);dmax=Q(1984,10**6);mem=Q(8885,10**6)
C=Q(3867027,10**7);D=Q(65644,10**6);E=Q(3098,10**9);oeps=Q(3716,10**6);seps=Q(1,10**6);ub=Q(12968,10**4)
gap_pre=Q(137000,10**15);gap_mark=Q(28265,10**15)
ord_dir=Path(sys.argv[2])
for fn,hs in [('ordinary-continuum.json','0f0e918fcb7fe70cfacf7149ba2dd1f9e7007790ae805391b3af2e19e30145c3'),('node-floors.json','6d04eb229f9af7aee0da1797cc46b5ed400cd47fb126ee81437f6e9532cec78e')]:
    assert sha256((ord_dir/fn).read_bytes()).hexdigest()==hs
ord_cert=json.loads((ord_dir/'ordinary-continuum.json').read_text());W=data['w_ord'];floors=json.loads((ord_dir/'node-floors.json').read_text());unit=data['unit']
assert all(x>=y for x,y in zip(floors,W)) and len(floors)==89617
assert Q(ord_cert['aux'])-lam==Q(82,10**12)
for chart in ord_cert['geometry_charts']:
    assert Q(chart['curvature'][1]) <= (Q(995,1000) if Q(chart['right'])<=0 else Q(1217,1000))
J=defaultdict(Q)
for x,y in ord_cert['actual_derivative_events']:
    x,y=Q(x),Q(y);i=(x-L)*N
    if y>0 and i.denominator!=1:J[math.floor(i)]+=y
assert max(J.values())<=Q(25,10**9)
# Exact piecewise-linear selector areas, using independently computed
# node trapezoids. Only fully contained intervals are summed.
sel=[]
xx=xp
for coeffs,n,width in [(cc['c_pre_1e6'],8,Q(10,N)),(cc['c_mark_1e6'],16,Q(37,N))]:
    for cv in coeffs:
        cn=Q(cv,10**6)
        vs=[cn*(B*width)**2*Q(j*(n-j),n*n)/lam for j in range(n+1)]
        area=sum((vs[j]+vs[j+1])*width/(2*n) for j in range(n))
        assert area==cn*Q(n*n-1,n*n)*B*B*width**3/(6*lam)
        sel.append((xx,xx+width,area));xx+=width
assert len(sel)==118 and xx==Q(1,2)+Q(111,10351)/B-Q(1,2)+Q(41404,98304) # actual top x
# above expression equivalent to x_top=(1/2+T)/B, check explicitly
assert xx==(Q(1,2)+Q(111,10351))/B
sl=[a for a,b,v in sel];sr=[b for a,b,v in sel];sp=[0]+list(accumulate(v for a,b,v in sel))
def sel_area(a,b):
    i=bisect_left(sl,a);j=bisect_right(sr,b)
    return sp[j]-sp[i] if i<j else Q(0)
def pos(x):return max(Q(0),x)
def bonus(a,b,x,y,m):
    if b<=a:return Q(0)
    tot=sel_area(a,b);z=min(b,r)
    if z<=a:return tot
    lo,hi=sorted([m*x,m*y]);sq=pos(lo)**2+pos(-hi)**2
    # Exact polynomial primitives over support, not original source call.
    return (tot+C*k**3*pos(lo)*(z**3-a**3)/3+D*k**3*sq*(pos(z)**2-pos(a)**2)/2+E*k*k*pos(-hi)*(pos(-a)**2-pos(-z)**2)/2)
height_arrays=[H[:COUNT],H[COUNT:],[min(x,y) for x,y in zip(H[:COUNT],H[COUNT:])]]
prefixes=[[0]+list(accumulate(h)) for h in height_arrays]
def integral(cls,a,b):
    if b<=a:return Q(0)
    assert L<=a<b<=END
    h=height_arrays[cls];pref=prefixes[cls]
    sa=RATE*(a-L);sb=RATE*(b-L)
    i=min(COUNT-1,math.floor(sa));j=min(COUNT-1,math.floor(sb))
    if i==j:return Q(h[i])*(b-a)/S
    val=(h[i]*(i+1-sa)+pref[j]-pref[i+1]+h[j]*(sb-j))/(RATE*S)
    # Independent cumulative endpoint formula for semantic prefix compression
    w=(pref[j]+h[j]*(sb-j)-pref[i]-h[i]*(sa-i))/(RATE*S)
    assert val==w
    return val
expected_hashes=json.loads((P/'result.json').read_text())['integer_bin_file_hashes']
parsed=[];bin_hashes=[]
for block in range(8):
    payload=(base/f'Tower4c/Bins{block}.lean').read_bytes();bin_hashes.append(sha256(payload).hexdigest())
    assert bin_hashes[-1]==expected_hashes[block]
    rows=[tuple(map(int,x.split(','))) for x in re.findall(r'\.leaf\s*⟨([^⟩]+)⟩',payload.decode('utf8'))]
    assert len(rows)==4096 and all(len(r)==16 for r in rows)
    parsed.extend(rows)
assert len(parsed)==32768
def integer_endpoint(t):
    i,n,d=t;assert 0<=i<COUNT and d>0 and 0<=n<=d
    return L+Q(i,RATE)+Q(n,d*RATE)
def integer_area(cls,t,ceil=False):
    i,n,d=t;v=height_arrays[cls][i]*n
    return prefixes[cls][i]+((v+d-1)//d if ceil else v//d)
imin=None;islack=None
start=time.monotonic();rmin=None;slack_min=None;counts=Counter();hashes=sha256();res=[]
for ordinary in (True,False):
    for i in range(COUNT):
        x=L+Q(i,RATE);y=x+Q(1,RATE)
        low,high,width=(B*x,B*y,k) if ordinary else (min(B*x,bmin*x)-2*dmax,max(B*y,bmin*y)+4*dmax,mem)
        alo=max(g*y-width,min(low,Q(1,2))-Q(1,2))-Q(1,3)
        ahi=max(g*x+width,min(high,Q(1,2))-Q(1,2))-Q(1,3)
        a,b=max(L,ahi),min(END,alo+1,min(low,Q(1,2))+Q(2,3))
        c,d=max(L,Q(2,3)-2*min(low,Q(1,2))),min(END,-2*ahi)
        upper=1+oeps if ordinary else ub
        if high<z1:
            cls=0;gain=bonus(a,b,x,y,-1)/2+bonus(c,d,x,y,2)/4
            if ordinary:
                nodes=W[i*8:i*8+9];assert len(nodes)==9
                upper=Q(max(nodes),unit)+oeps
                K=Q(995,1000) if y<=0 else Q(1217,1000)
                bg=pos(Q(82,10**12)*Q(min(nodes),unit)-K/(8*N*N)-Q(25,4*N*10**9))
                gain+=bg
            else:
                mass=(1+max((B-g)*y,(bmin-g)*y)+4*dmax+mem)/2
                upper=min(upper,(1+oeps)*mass/lam)
        elif low>=z1:
            cls=1;gain=gap_pre if high<=Q(1,2) else gap_mark;upper=1+seps
        else:
            cls=2;gain=Q(0)
        assert upper>0 and gain>=0
        incoming=integral(cls,a,b)/2+integral(cls,c,d)/4
        index=i+(0 if ordinary else COUNT);h=Q(H[index],S)
        slack=gain+incoming-(mu-lam)*upper-mu*h;assert slack>0,(index,slack)
        ratio=(gain+incoming+lam*upper)/(upper+h)
        if rmin is None or ratio<rmin[0]:rmin=(ratio,index)
        if slack_min is None or slack<slack_min[0]:slack_min=(slack,index)
        rv=parsed[index]
        ii,ch,gi,ui=rv[:4];assert ii==index and ch==cls and Q(gi,S)<=gain and Q(ui,S)>=upper
        A,Bb,Cc,Dd=[rv[j:j+3] for j in (4,7,10,13)]
        aa,bb,cc_,dd=map(integer_endpoint,(A,Bb,Cc,Dd))
        assert aa>=bb or a<=aa<=bb<=b
        assert cc_>=dd or c<=cc_<=dd<=d
        I1=max(0,integer_area(cls,Bb)-integer_area(cls,A,True))
        I2=max(0,integer_area(cls,Dd)-integer_area(cls,Cc,True))
        Ii=Q(2*I1+I2,4*RATE*S)
        assert Ii<=incoming
        ir=(Q(gi,S)+Ii+lam*Q(ui,S))/Q(ui+H[index],S)
        sm=Q(gi,S)+Ii-(mu-lam)*Q(ui,S)-mu*h
        assert sm>0
        if imin is None or ir<imin[0]:imin=(ir,index)
        if islack is None or sm<islack[0]:islack=(sm,index)
        counts[(ordinary,cls)]+=1
        hashes.update(('|'.join(map(str,(index,cls,a,b,c,d,gain,upper,incoming,ratio,slack)))+'\n').encode())
        if index%8192==8191:print('rows',index+1,'elapsed',round(time.monotonic()-start,2),flush=True)
expected=Q(215265656373667726966128400641374719,370816168558799850190950000000000000)
print("INDEPENDENT_MIN",rmin,"EXPECTED",expected,float(rmin[0]-expected),flush=True)
assert rmin[0]>mu and imin==(expected,16384) and mu<expected<mu+Q(2,10**21)
out={'status':'PASS','rows':32768,'height_entries_exact_Lean_match':len(LH),'height_data_source_sha':historical_height_sha,'profile_sha256':sha256(raw).hexdigest(),'certificate_sha256':sha256(cert).hexdigest(),'ordinary_minimum_node_floor_gap':min(x-y for x,y in zip(floors,W)),'ordinary_curvature_max_negative':str(max(Q(c['curvature'][1]) for c in ord_cert['geometry_charts'] if Q(c['right'])<=0)),'ordinary_max_microcell_positive_jump_sum':str(max(J.values())),'selector_integrals':len(sel),'incoming_calls':65536,'row_classes':{str(k):v for k,v in counts.items()},'exact_minimum_ratio':str(rmin[0]),'ratio_row':rmin[1],'exact_minimum_slack':str(slack_min[0]),'slack_row':slack_min[1],'analytic_row_digest':hashes.hexdigest(),'integer_rows':len(parsed),'integer_bin_file_hashes':bin_hashes,'integer_minimum_ratio':str(imin[0]),'integer_ratio_row':imin[1],'integer_minimum_slack':str(islack[0]),'integer_slack_row':islack[1],'scope':'Independent exact row arithmetic and prefix overlap algebra, plus ordinary cell source bound. Actual profile theorem remains analytic and Lean binding requires row theorem.'}
(P/'result.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print(out)
