"use strict";
// Affine profiles for the Behrend 4c tower. Node.js ES2020, no dependencies.
// Intercepts and slopes in millionths. Routes use the same LaVerdi notch.
const six=[[-238013,1446816],[-238010,1446754],[-238301,1447350],[-239257,1450093],[-237231,1451875],[-206637,1369053],[-125008,1165542]];
const four=[[-238300,1447500],[-239800,1451300],[-237100,1451500],[-207200,1370800],[-124900,1164700]];
const D=1000000, scale=1000000000000;
const args=process.argv.slice(2);
if(args.length && (args.length!==2 || args[0]!=="--export" || !args[1])) {
  throw Error("Usage: node certify.cjs [--export DIR]");
}
function exportProfile(name,u) {
  const fs=require("node:fs"), path=require("node:path");
  fs.mkdirSync(args[1],{recursive:true});
  fs.writeFileSync(path.join(args[1],name),u.join("\n")+"\n");
}

// upper=false builds a subsolution for the six-stage recurrence.
// upper=true builds a supersolution for Kawane v4's particular four-stage recurrence.
function certify(cuts,numerator,upper,log=true,refined=false) {
  const Q=refined?131072:32768, N=3*Q, H=4*Q;
  const denominator=refined?10000000000:1000000000;
  const sign=upper?-1:1,sgn=BigInt(sign);
  const lambda=numerator/denominator;

  function table(cut){
    const [c,s]=cut, a=new Float64Array(N), b=new Float64Array(N);
    for(let i=0;i<N;i++){
      a[i]=c*H+s*(i+(i<Q?Q:-Q));
      b[i]=a[i]+s;
    }
    return {a,b,s};
  }

  // Construct a candidate by iteration at a slightly perturbed parameter.
  // Every constraint will be rechecked with integers.
  function propose(T) {
    let u = new Float64Array(2*N), v = new Float64Array(2*N);
    const pre=new Float64Array(N+1), qd=Q*D;
    function I(m,lo){
      if(m<=0)return 0;
      if(lo && m>=qd) return pre[Q]+(m-qd)/D;
      const i=Math.floor(m/D), r=(m-i*D)/D;
      return pre[i]+r*(u[2*i]+0.5*r*(u[2*i+1]-u[2*i]));
    }
    function osc(l,r,lo){
      let mn=Infinity,mx=-Infinity;
      const start=Math.floor(l/D),end=Math.ceil(r/D);
      for(let j=start;j<end;j++){
        const z=j<0?0:lo&&j>=Q?1:u[2*j], t=j<0?0:lo&&j>=Q?1:u[2*j+1];
        mn=Math.min(mn,z,t); mx=Math.max(mx,z,t);
      }
      return mx-mn;
    }
    const factor=1/(H*(lambda+sign*(refined?1e-11:1e-10)));
    for(let iter=0;iter<200;iter++){
      for(let i=0;i<N;i++) pre[i+1]=pre[i]+0.5*(u[2*i]+u[2*i+1]);
      let delta=0;
      for(let i=0;i<N;i++){
        const l=T.a[i],r=T.b[i],lo=i<Q, n=2*i;
        let err=sign*T.s/(4*D)*(osc(l,r,lo)+(lo?osc(l-qd,r-qd,lo):0));
        let left=lo? I(l,lo)-I(l-qd,lo):pre[N]-I(l,lo);
        let right=lo? I(r,lo)-I(r-qd,lo):pre[N]-I(r,lo);
        const f=(lo?2:1)*factor;
        v[n]=Math.max(0,f*(left-err));
        v[n+1]=Math.max(0,f*(right-err));
        delta=Math.max(delta,Math.abs(v[n]-u[n]),Math.abs(v[n+1]-u[n+1]));
      }
      [u,v]=[v,u];
      if(delta<2e-15)break;
    }
    return u;
  }

  // All quantities from here are integers unless explicitly printed as diagnostics.
  function check(p,msg) { if(!p) throw Error(msg); }
  const d=BigInt(D), h=BigInt(H), qd=Q*D, L=BigInt(numerator), R=BigInt(denominator), Z=BigInt(scale);
  const units=2n*d*d*h;
  function cell(m) {
    // Confirm the proposed index by integer comparisons even at exact cell boundaries.
    const i=Math.floor(m/D);
    check(Number.isSafeInteger(m) && i*D<=m && m<(i+1)*D,"cell index");
    return i;
  }
  function quadrature(u,F) {
    check(u.length===2*N && u.every(x=>typeof x==="bigint" && x>=0n),"bad profile");
    const pre=[0n];
    for(let i=0;i<N;i++)pre.push(pre[i]+u[2*i]+u[2*i+1]);
    const mass=pre[N]*d*d;
    // Primitive of the extension by zero below 0, and by F above 1/4 for low rows.
    // Arguments are in steps of 1/(HD). Primitive is scaled by 2 D^2 H Z.
    function I(m,lo){
      if(m<=0)return 0n;
      if(lo && m>=qd)return pre[Q]*d*d+2n*d*BigInt(m-qd)*F;
      if(m===3*qd)return mass;
      check(m<3*qd,"primitive domain");
      const i=cell(m), r=BigInt(m-i*D);
      return pre[i]*d*d+2n*d*r*u[2*i]+r*r*(u[2*i+1]-u[2*i]);
    }
    // Includes both traces of every cell visited on an interval of positive length.
    function error(l,r,lo){
      if(l>r)[l,r]=[r,l];
      if(l===r)return 0n;
      const start=cell(l),end=cell(r-1)+1;
      let mn=null,mx=0n;
      for(let j=start;j<end;j++){
        const z=j<0?0n:lo&&j>=Q?F:u[2*j], t=j<0?0n:lo&&j>=Q?F:u[2*j+1];
        if(mn===null || z<mn)mn=z;
        if(t<mn)mn=t;
        if(z>mx)mx=z;
        if(t>mx)mx=t;
      }
      return d*BigInt(r-l)*(mx-mn)/2n;
    }
    return {I,error,mass};
  }

  function bound(u,F,T) {
    const {I,error,mass}=quadrature(u,F),v=[];
    for(let i=0;i<N;i++){
      const l=T.a[i],r=T.b[i],lo=i<Q;
      const e=sgn*(error(l,r,lo)+(lo?error(l-qd,r-qd,lo):0n));
      for(const m of [l,r]){
        v.push(lo?2n*(I(m,lo)-I(m-qd,lo)-e):mass-I(m,lo)-e);
      }
    }
    return v;
  }

  function apex(u,cut) {
    // Active branch tau_a=beta+s/8-1/4, g=phi_raw+(1/4-2w)/(1+8w).
    const [c,s]=cut, start=c*H+s*Q-qd;
    check(start+s*Q/2>0 && start<=0 && s<4*D,"inactive notch");
    const {I,error}=quadrature(u,0n);
    const M=u.slice(0,2*Q).reduce((a,b)=>a>b?a:b,0n);
    const bend=upper?0n:(16n*d*d*M+h-1n)/h;
    let n=0n;
    function top(j) {
      return start+s*j+Number((BigInt(Q-2*j)*BigInt(qd)+(upper?BigInt(Q+2*j-1):0n))/BigInt(Q+2*j));
    }
    for(let j=0;j<Q/2;j++){
      const a=start+s*j,b=a+s,l=top(j),r=top(j+1);
      check(l<=qd && r<=qd,"notch top");
      const e=sgn*(bend+error(l,r,true)+error(a,b,true));
      const term=I(l,true)+I(r,true)-I(a,true)-I(b,true)-2n*e;
      check(term>=0n||!upper,"negative upper integral");
      if(term>0n)n+=term;
    }
    return n;
  }

  function verify(u) {
    check(0n<L && L<R && Q%2===0 && D%2===0 && 8*H*D<2**52,"parameter range");
    for(const [c,s] of cuts) {
      check(Number.isSafeInteger(c) && Number.isSafeInteger(s) && Math.abs(c)<=D && 0<s && s<=2*D && 4*c+s>=0 && 2*c+s<=D,"inadmissible cut");
    }
    const t=cuts.map(table);
    check(u.every(z=>z>0n),"nonpositive b");
    // A line dominates another line on a closed cell iff both endpoint tests pass.
    const v=bound(u,Z,t[0]);
    let slack=null;
    for(let j=0;j<2*N;j++){
      let r=sgn*(v[j]*R-u[j]*L*units);
      check(r>=0n,"main violation at "+j);
      if(slack===null||r<slack)slack=r;
    }
    let x=u, notch;
    const K=t.length-1;
    for(let k=1;k<=K;k++){
      if(k===K)notch=apex(x,cuts[k]);
      const m=BigInt(k-1);
      const F=(Z*L**m+(upper?R**m-1n:0n))/R**m;
      x=bound(x,F,t[k]).map(z=>{check(z>=0n,"negative affine side");return (z+(upper?units-1n:0n))/units;});
    }
    // notch has units 2 H times finer than the final primitive.
    const RHS=Z*L**BigInt(K+1)*2n*h*units;
    const LHS=(quadrature(x,0n).mass*2n*h+notch)*R**BigInt(K+1);
    if(log)console.log({K,Q,numerator,upper,mainSlack:String(slack),sideSlack:String(sgn*(LHS-RHS)),mainSlackApprox:Number(slack)/Number(R*units*Z),sideRelativeApprox:Number(sgn*(LHS-RHS))/Number(RHS)});
    check(sgn*(LHS-RHS)>=0n,"side violation");
  }
  const proposed=propose(table(cuts[0]));
  const u=Array.from(proposed,x=>BigInt(Math.floor(x*scale)));
  verify(u);
  if(log && args.length)exportProfile(refined?"fine.txt":upper?"four.txt":"six.txt",u);
}
certify(six,560302983,false);
certify(four,560302961,true);
certify(six,5603029834,false,true,true);

// Fixed-point bounds for log(a/b) when a>b>0 by the atanh series.
// All intervals share the same scale. Integer division is exact floor for x>=0.
function encloseLog(a,b) {
  const x=a-b,y=a+b,S=10n**40n;
  let p=x,q=y,lo=0n,hi=0n;
  for(let j=1n;j<=59n;j+=2n){
    const floor=2n*S*p/(j*q);
    lo+=floor;
    hi+=floor+1n;
    p*=x*x;
    q*=y*y;
  }
  hi+=1n+2n*S*p*y*y/(61n*q*(y*y-x*x));
  return {lo,hi,S};
}

function checkConstants(refined) {
  const a=refined?encloseLog(10000000000n,5603029834n):encloseLog(1000000000n,560302983n);
  const b=encloseLog(2n,1n);
  const unit=refined?10n**24n:10n**20n;
  function bracket(label,x,y,L,H) {
    if(!(8n*a.lo*unit>L*L*y && 8n*a.hi*unit<H*H*x)){
      throw Error("logarithm bracket failed for "+label);
    }
    console.log(label, "strictly between", String(L), "and", String(H), refined?"in units of 1e-12":"in units of 1e-10");
  }
  if(refined) {
    bracket("refined base 2",b.lo,b.hi,2585685086002n,2585685086003n);
    bracket("refined natural",a.S,a.S,2152724041353n,2152724041354n);
    return;
  }
  bracket("base 2",b.lo,b.hi,25856850875n,25856850876n);
  bracket("natural",a.S,a.S,21527240426n,21527240427n);
}
checkConstants(false);
checkConstants(true);

function rejects(f,expected) {
  try { f(); }
  catch(e) { if(e.message.includes(expected))return; throw e; }
  throw Error("negative control failed: "+expected);
}
rejects(()=>certify(six,560303000,false,false),"side violation");
rejects(()=>certify(four,560302950,true,false),"side violation");
console.log("Both deliberately over-strong side bounds rejected.");
