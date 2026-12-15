// Exact domain and AP checks for the adaptive lower bound in OneGap.tex.
// Units are 1/32 of a period. Use rational interior sample parameters.
// The probability estimates and selection argument are mathematical proofs.
function run(d, K, mode) {
  const b = d-2, U = 200n << BigInt(5*K+4);
  const z = n => BigInt(n)*U, dy = k => U >> BigInt(k);
  const low = z(8), half = z(16), period = z(32), top = z(24);
  const wrap = t => t >= half ? t-half : t;
  const k = Array(b).fill(0);
  if (b>1 && mode===1) k[b-1]=K;
  if (b>1 && mode===2) for(let l=0;l<K;l++) k[1+l%(b-1)]++;
  const J = k.reduce((a,c)=>a+c,0);
  const p = i => z(i===1 ? 5 : i===2 ? 6 : 7) + 7n*dy(k[i-1])/40n;
  const P = Array.from({length:b},(_,j)=>p(j+1));
  let triples=0, members=0;
  const cache = new Set();
  const check = (cond,xs) => { if(!cond) throw Error('case '+[d,K,mode]+' point '+xs); };
  function valid(xs) {
    const key = xs.join(',');
    if(cache.has(key))return;
    check(xs.every(v=>v>=0n && v<period),xs);
    const j=xs.length, s=xs.at(-1), t=xs.at(-2), v=wrap(t);
    check(s<top, xs);
    if(j===2) {
      check(s<low ? (v<low && 5n*(v-s)<half) : (t<half && 5n*(s-t)<=z(64)), xs);
    } else {
      const beta15 = z(j===3 ? 60 : j===4 ? 72 : 80);
      if(s>=low) {
        check(15n*(t-s+half)>=beta15,xs);
        valid(xs.slice(0,-1));
      } else {
        check(15n*(v-s+low)>=beta15 && 15n*(v-s)<beta15,xs);
        // Every low row used in this proof is inherited.
        check(v<low,xs);
        valid([...xs.slice(0,-2),v]);
      }
    }
    if(j===d) members++;
    cache.add(key);
  }
  function ap(x,y,r) {
    for(const v of [x,y,r]) { check(v.length===d,v); valid(v); }
    check(x.every((v,i)=>(v+r[i]-2n*y[i])%period===0n),[x,y,r]);
    triples++;
  }
  const twins=(x,y)=>{ ap(x,y,x); ap(y,x,y); };
  function frame(F,p0,r,m) {
    const q=p0+low, h=r>>BigInt(m);
    for(let j=-3;j<8;j++)ap(F(p0+z(j-1),0n),F(p0+z(j),0n),F(p0+z(j+1),0n));
    for(const [v,sign] of [[p0,-1n],[p0,1n],[q,1n]]) {
      for(let j=0;j<m;j++)ap(F(v,0n),F(v,sign*(r>>BigInt(j+1))),F(v,sign*(r>>BigInt(j))));
    }
    const shift=F(p0+half,-h);
    twins(F(p0,-h),shift);
    ap(shift,F(q,0n),F(p0,h));
    ap(shift,F(p0-z(4),0n),F(q,h));
  }
  const A=z(d===3?6:7)+3n*U/40n, w=low+3n*dy(2*K)/2n;
  const S=11n*U/40n, level=i=>w+(S>>BigInt(K-i));
  const target=(t,h)=>[...P,t,h];
  frame((t,v)=>target(t,w+v),A,U,2*K-2);
  const anchor=t=>{
    const end=A-z(4), width=z(12);
    check(end<=t && t<=end+width,[t]);
    for(let j=0;j<2*K;j++){
      const next=end+(2n*(t-end))%width;
      const endpoint=2n*t-next;
      check(endpoint===end || endpoint===end+width,[endpoint]);
      ap(target(endpoint,w),target(t,w),target(next,w));
      t=next;
    }
  };
  const depth=i=>4*K+i-J;
  const center=(i,backup)=>low+3n*dy(depth(i))*BigInt(backup?K:1)/20n;
  for(const backup of [false,true]) {
    const t=center(0,backup), v=2n*A-t;
    anchor(v);
    for(let j=0;j<K;j++)ap(target(v,w),target(v,w-(S>>BigInt(j+1))),target(v,w-(S>>BigInt(j))));
    ap(target(v,w-(S>>BigInt(K))),target(A,w),target(t,level(0)));
  }
  for(let i=0;i<K;i++){
    const r=187n*U/200n, l=32n*(U-r), m=depth(i);
    for(const reserve of [false,true]){
      const t=center(i,reserve);
      const F=(x,v)=>[...P.slice(0,-1),x,t+v,level(i)];
      const G=v=>F(p(b),v), B=v=>F(p(b)+low,v), shift=v=>F(p(b)+half,v);
      ap(G(-r),G(0n),G(r));
      for(const v of [-r,r,-l]) for(const next of [false,true]) {
        const t1=center(i+1,next), v0=2n*(t+v)-t1;
        anchor(v0); ap(target(v0,w),G(v),target(t1,level(i+1)));
      }
      if(reserve)continue;
      frame(F,p(b),r,m);
      twins(shift(-l),G(-l)); twins(shift(-r),G(-r));
      ap(shift(-l),B(16n*r),G(0n));
      ap(shift(-r),F(p(b)-z(4),0n),B(r));
      for(let j=1n;j<=8n;j*=2n)ap(B(0n),B(j*r),B(2n*j*r));
      for(let j=2;j<=b;j++){
        const padding=Array.from({length:b-j},(_,h)=>low+7n*dy(k[j+h])/40n);
        const Z=low+7n*dy(k[j-1])/40n;
        const E=(x,v)=>[...P.slice(0,j-2),x,Z+v,...padding,t,level(i)];
        frame(E,p(j-1),U,k[j-1]);
        // Bridge from this floor to the next, also for j=b.
        const row=(off,v)=>E(p(j-1)+z(off),z(v));
        for(const v of [-2,-1])twins(row(16,v),row(0,v));
        ap(row(16,-2),row(8,15),row(0,0));
        ap(row(16,-1),row(-4,0),row(8,1));
        for(let v=1;v<15;v++)ap(row(8,v-1),row(8,v),row(8,v+1));
      }
    }
  }
  return {members,triples};
}
let cases=0, sites=0, comparisons=0;
for(let d=3;d<=9;d++)for(const K of [4,8,16])for(let mode=0;mode<(d===3?1:3);mode++) {
  const out=run(d,K,mode);
  sites+=out.members; comparisons+=out.triples; cases++;
}
console.log(JSON.stringify({cases,sites,comparisons}));
