import { createHash } from 'node:crypto';
import { endianness } from 'node:os';

// Independent integer reconstruction for Atlas issue 6, comment 7586066305.
// The first array index is the second state. No downloaded binary is needed.
// All array offsets use exactly representable integers. Integrals use BigInt.
function reconstruct(report, digest, last = 7) {
  const N=32768, M=128, W=N+1, size=W*(M+1);
  const n=32768n, Q=1n<<22n, limit=10000000000n, million=1000000n;
  const unit=3n*n*128n*4679n*million;
  const a=673114n*(unit/million);
  const g=-1166n*(a/4679n);
  const lo=-3n*unit/8n, K=9358n, R=K+128n;
  const den=unit/n;
  const verify=(v,text)=>{if(!v)throw Error(text)};
  const ceil=(x,d)=>(x+d-1n)/d;
  // X and T are the exact numerators of s=X/32768, t=T/64.
  function endpoints(X,T) {
    let v=-1711n*T*(unit/(64n*million));
    if(X<=8192n) v+=g*X/n;
    else if(X<=K) v+=(g+2n*a)*X/n-a/2n;
    else if(X<=R) {
      const b=(916n*R-26n*n)*(unit/(n*million));
      v+=(X-K)*(1723n*T*(unit/(64n*million))+b)/128n;
    } else v=12n*T*(unit/(64n*million))+(916n*X-26n*n)*(unit/(n*million));
    const A=v-a/3n, D=-2n*A;
    const B=A+a+2n*a*(X<0n?X:0n)/n;
    const E=D-4n*a*(X<0n?0n:X<8192n?X:8192n)/n;
    verify(lo<=A && A<=B && B<=lo+unit && lo<=E && E<=D && D<=lo+unit,'domain');
    const p=v-g*X/n+1711n*T*(unit/(64n*million));
    verify(p>=0n && p<=2n*a*(X>8192n?X-8192n:0n)/n && 2n*p<a,'displacement');
    return [A,B,E,D].map(t=>(t-lo)*Q);
  }
  // On the transition strip v_s is affine in t. Check both extremes
  // against H=g+2a. On the last strip v_s=c, v_t=e+h.
  const H=g+2n*a;
  verify(2n*H*K===a*n && -H<=g && g<=H,'side slopes');
  for (const T of [-80n,48n]) {
    const transition=256n*(1723n*T*(unit/(64n*million))+
      (916n*R-26n*n)*(unit/(n*million)));
    verify(-H<=transition && transition<=H,'transition slope');
  }
  verify(916n*(unit/million)<=H && 12n<=1711n,'last slopes');
  const rows=[];
  for(let i=0;i<=N;i++){
    const X=BigInt(i-12288), a0=endpoints(X,-80n), a1=endpoints(X,-79n);
    const stop=endpoints(X,48n);
    const delta=a1.map((v,h)=>v-a0[h]);
    for(let h=0;h<4;h++) verify(a0[h]+128n*delta[h]===stop[h],'linearity');
    rows.push([a0,delta]);
  }
  let f=new BigUint64Array(size).fill(limit), next=new BigUint64Array(size);
  const prefix=new BigUint64Array(size);
  const abs=t=>t<0n?-t:t;
  const base=2n*n*Q*Q*512n*336557n;
  function primitive(x,j){
    const i=Number(x/Q), k=i+j*W, r=x%Q;
    if(r===0n)return prefix[k]*Q*Q;
    return prefix[k]*Q*Q + r*((2n*Q-r)*f[k]+r*f[k+1]);
  }
  function transfer(left,right,t,factor){
    if(right<=left)return 0n;
    const j=Math.floor(t/512), r=BigInt(t%512);
    let value=(512n-r)*(primitive(right,j)-primitive(left,j));
    if(r) value+=r*(primitive(right,j+1)-primitive(left,j+1));
    return value*500000n/(factor*base);
  }
  for(let pass=0;pass<=last;pass++){
    let Ls=0n,Lt=0n,low=limit,high=0n;
    for(let k=0;k<size;k++){
      const v=f[k];
      if(v<low)low=v;
      if(v>high)high=v;
      if(k%W){
        const diff=abs(v-f[k-1]);
        if(diff>Ls)Ls=diff;
        prefix[k]=prefix[k-1]+v+f[k-1];
      }
      if(k>=W){const diff=abs(v-f[k-W]);if(diff>Lt)Lt=diff;}
    }
    verify(low>0n && high<=limit,'witness range');
    Ls*=n;Lt*=64n;
    const allowance=ceil(7n*Ls+11n*Lt,8n*n*n)+ceil(56n*Ls,million*8n*128n*128n);
    let minimum=limit,fail=0,maximum=0n,at=0,ratio=10n**13n, ratio18=10n**13n;
    for(let i=0;i<=N;i++){
      const [start,step]=rows[i];
      let [A,B,E,D]=start;
      for(let j=0;j<=M;j++){
        const k=i+j*W;
        const value=transfer(ceil(A,den),B/den,28672+i,2n)
          + transfer(ceil(E,den),D/den,65536-2*i,4n);
        const excess=value-allowance-ceil(58050963n*f[k],100000000n);
        if(excess<0n)fail++;
        if(excess<minimum){minimum=excess;at=k;}
        if(value>maximum)maximum=value;
        if(pass===last){
          verify(value>=allowance && allowance>=18n,'positive quotient');
          const lower=(value-allowance)*1000000000000n/f[k];
          if(lower<ratio)ratio=lower;
          const tighter=(value-18n)*1000000000000n/f[k];
          if(tighter<ratio18)ratio18=tighter;
        }
        next[k]=value;
        A+=step[0];B+=step[1];E+=step[2];D+=step[3];
      }
    }
    report({pass,minimum:Number(minimum),fail,at:[at%W,Math.floor(at/W)]});
    if(pass===last){
      return {nodes:size,low:Number(low),high:Number(high),Ls:Number(Ls),Lt:Number(Lt),
        allowance:Number(allowance),minimum:Number(minimum),fail,
        floorTimesTrillion:Number(ratio),tightTimesTrillion:Number(ratio18),sha256:digest(f)};
    }
    verify(maximum>0n,'no positive iterate');
    for(let k=0;k<size;k++) f[k]=next[k]*limit/maximum;
  }
}

// Directed integer rounding for natural logarithms on 1 <= x <= 2.
// With z=(x-1)/(x+1), sum 48 terms of 2*atanh(z).
// The omitted tail is bounded by the first omitted term divided by 1-z^2.
function coefficient(num,den) {
  const scale=10n**54n;
  function bounds(p,q) {
    if (p<=q || p>2n*q) throw Error("log input outside interval");
    const a=p-q,b=p+q;
    let v=a, w=b, sum=0n;
    for(let j=1n; j<97n; j+=2n) {
      sum+=2n*scale*v/(j*w);
      v*=a*a;
      w*=b*b;
    }
    const tail=2n*scale*v*b*b/(97n*w*(b*b-a*a))+1n;
    return [sum,sum+48n+tail];
  }
  const [l,u]=bounds(den,num), [d,e]=bounds(2n,1n);
  const unit=10n**13n;
  let low=2n*unit,high=3n*unit;
  while(high>low+1n){
    const x=(low+high)/2n;
    if(x*x*d>8n*u*unit*unit)high=x;else low=x;
  }
  if(low*low*e>=8n*l*unit*unit || high*high*d<=8n*u*unit*unit)
    throw Error("indeterminate coefficient");
  const decimal=v=>String(v).slice(0,1)+"."+String(v).slice(1);
  return [decimal(low),decimal(high)];
}

function check(b,s){if(!b)throw Error(s);}
const log=o=>console.log(JSON.stringify(o));
check(endianness()==='LE','the pinned byte sequence is little-endian');
const summary=reconstruct(log, f=>createHash('sha256').update(f).digest('hex'));
log(summary);
check(summary.sha256==='e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2','digest');
check(summary.nodes===4227201 && summary.fail===0 && summary.minimum===4,'reproduction');
check(summary.allowance===20 && summary.floorTimesTrillion===580509634243,'ratio');
const A=336557n, k=4679n;
check(3n*A*16384n**2n*10n < 62n*500000n*4n*k*k,'Cs');
check(3n*16384n<11n*k,'Ct');
check(3n*1711n**2n*500000n*10000000n<131n*1000000n**2n*A,'Ctt');
const ls=BigInt(summary.Ls), lt=BigInt(summary.Lt);
const d1=80n*32768n**2n,d2=10000000n*8n*128n**2n;
const allowance=((62n*ls+110n*lt)*d2+524n*ls*d1+d1*d2-1n)/(d1*d2);
check(allowance===18n && summary.tightTimesTrillion===580509635952,'tight allowance');
for(const v of [580509630000,summary.floorTimesTrillion,summary.tightTimesTrillion]) {
  log({lambdaNumerator:v,denominator:1e12,openInterval:coefficient(BigInt(v),1000000000000n)});
}
