// SPDX-License-Identifier: Apache-2.0 OR MIT
// Alexander Stephen Donahue | Interval SA3 | Node.js, no dependencies
// Counts include repeated representatives. All comparisons are exact.
"use strict";
function check(p,msg){if(!p) throw new Error(msg)}
const table = {
  "D2_4_3": 5,
  "D3_2_4": 5,
  "D1_2_6": 8,
  "D2_1_6": 5,
  "D3_1_8": 2,
  "D3_5_4": 2,
  "D1_2_1": 12,
  "D1_2_9": 2,
  "D3_13_8": 4,
  "D3_5_16": 2,
  "D3_14_7": 2,
  "D3_7_14": 5,
  "D1_2_21": 5,
  "D2_1_21": 3,
  "D1_2_4": 6,
  "D2_6_3": 1,
  "D1_7_4": 4,
  "D4_1_7": 5,
  "D2_14_7": 1,
  "D5_2_14": 5,
  "D1_2_14": 5,
  "D2_1_13": 7,
  "D2_1_2": 4,
  "D1_3_8": 2,
  "D1_3_6": 1,
  "D3_1_5": 2,
  "D1_7_16": 3,
  "D7_1_16": 3,
  "D1_7_14": 5,
  "D7_1_13": 1,
  "D1_2_5": 3,
  "D2_1_7": 3,
  "D1_6_1": 9,
  "D1_7_1": 2
};
const coeff = {unit:416,a:160,b:50,c:10,c2:20,c3:12,c7:16,s0:0,s2:2,s3:0,s7:1,X:0,...table};
const dualRows = [[13,[2,3,4],[2],[0,1 ]],
[2,[6,7,8],[8],[0,4 ]],
[4,[9,10,11],[10],[0,5 ]],
[1,[0,5,10],[],[1,7,8 ]],
[4,[3,6,9],[0,2,9],[ ]],
[1,[2,4,6],[0,6],[5 ]],
[4,[0,3,6],[0,1,4],[ ]],
[4,[2,7,12],[],[0,3,9 ]],
[1,[0,5,10],[1,7,8],[]]];
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function tag(x,y,z){
  if(x>y)[x,y]=[y,x]; if(y>z)[y,z]=[z,y]; if(x>y)[x,y]=[y,x];
  let r=y-x,s=z-y;
  if(!r||!s)return 'b'; // queried only with at least two distinct sites
  if(r>s)[r,s]=[s,r];
  if(r===s)return 'X';
  const t=typeof r==='bigint' ? 2n:2;
  if(s===r*t)return 'c2';
  if(s===r*t+r)return 'c3';
  if(s===r*t*t*t-r)return 'c7';
  return 'c';
}
function shape(x,y,z,e,faces,full){
  if(faces.includes('X'))return 'X';
  const marked=faces.filter(t=>t!=='c');
  if(!full && marked.length<2)return marked.length===0?'s0':'s'+marked[0][1];
  let [a,b,c,d]=[x,y,z,e].sort((i,j)=>i<j?-1:i>j?1:0);
  let u=b-a,v=c-b,w=d-c;
  if(u>w)[u,w]=[w,u];
  const g=gcd(gcd(u,v),w);
  return 'D'+[u/g,v/g,w/g].join('_');
}
function classify([x,y,z],E,full=false){
  const t=tag(x,y,z);
  return [['unit','a','a','b','a','b','b',t],...E.map(e=>{
    const i=tag(x,y,e),j=tag(x,z,e),k=tag(y,z,e);
    const q=(x===e||y===e||z===e)?t:shape(x,y,z,e,[t,i,j,k],full);
    return ['a',x===e?'a':'b',y===e?'a':'b',i,z===e?'a':'b',j,k,q]
  })];
}
function atoms(v){
  for(let b=1;b<v.length;b*=2)
    for(let i=0;i<v.length;i++)if(!(i&b))v[i]-=v[i|b];
  return v;
}
function lifts([m,x,y,z],f){
  return atoms(m.map((s,i)=>2*f(s)-f(x[i])-f(y[i])-f(z[i])));
}
function val(s){
  if(s.startsWith('D')&&!(s in table))return 0;
  check(Object.hasOwn(coeff,s),'unknown moment '+s);return coeff[s]
}
function dual(){
  const total={};
  for(const [w,E,P,Q] of dualRows){
    const U=P.concat(Q),m=(1<<P.length)-1;
    check(w>0&&Number.isSafeInteger(w)&&U.length===3&&new Set(U).size===3,'invalid row');
    check(E.length===3&&E[0]<E[1]&&E[0]+E[2]===2*E[1]&&U.concat(E).every(i=>Number.isInteger(i)&&0<=i&&i<13),'illegal edge or multiplier');
    const R=classify(U,E,true);
    for(const s of new Set(R.flat()))if(s!=='X')total[s]=(total[s]??0)+w*lifts(R,k=>Number(k===s))[m];
    check(lifts(classify(U,E),val)[m]===0,'row not tight');
  }
  check(total.D1_3_2===-3&&val('D1_3_2')===0&&total.unit===10&&total.a===-26,'dual normalizer');
  for(const [k,v] of Object.entries(total))if(!['unit','a'].includes(k))check(v===(k==='D1_3_2'?-3:0),'dual residual '+k);
  console.log('Nine-row dual in the triple-ratio class',total);
}
// The final column is the right-hand side. The anchors are 0,1,2.
function planes(){
  const rows=new Map();
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let k=j+1;k<6;k++){
    const S=[i,j,k];
    for(const p of S)for(const q of S)if(p!==q)for(const r of [1,2,3,7]){
      const u=Array(6).fill(0);u[p]=1;u[q]=r;u[i+j+k-p-q]=-1-r;
      const v=[u[0],u[1],u[2],-u[4]-2*u[5]];
      rows.set(v.join(),v);
    }
  }
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){
    const v=[0,0,0,j];v[i]=1;rows.set(v.join(),v);
  }
  check(rows.size===219,'plane count');
  return [...rows.values()];
}
function det(a,b,c,d,e,f,g,h,i){return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)}
// The 219 ordinary rows use integers of magnitude <=16. The three generic
// coordinate rows, when used, force the whole determinant calculation to BigInt.
function verify(){
  const M=planes(),K=M.length, B=262144n;
  const big=M.map(r=>r.map(BigInt));
  for(let i=0;i<3;i++){const v=[0n,0n,0n,B**BigInt(i+1)];v[i]=1n;big.push(v)}
  const counts=[0,0,0,0],seen=new Set(),used=new Set(),mins=[Infinity,Infinity,Infinity,Infinity];
  let amin=Infinity, families=0;
  for(let i=2;i<big.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
    const A=i<K?M:big, [a,b,c,r]=A[i],[d,e,f,s]=A[j],[g,h,l,t]=A[k];
    const m=det(a,b,c,d,e,f,g,h,l);if(!m)continue;
    const x=det(r,b,c,s,e,f,t,h,l),y=det(a,r,c,d,s,f,g,t,l),z=det(a,b,r,d,e,s,g,h,t);
    if(x===y||y===z||z===x)continue;
    const E=[m-m,m,m+m],U=[x,y,z],o=E.filter(t=>U.includes(t)).length;
    counts[o]++;
    const p=classify(U,E),key=p.join('/');
    if(seen.has(key))continue;seen.add(key);
    for(const s of p.flat())if(s.startsWith('D'))used.add(s);
    const row=lifts(p,val);
    for(let b=0;b<8;b++){
      check(row[b]>=0,'negative lift at '+U+' step '+m+' mask '+b);
      mins[o]=Math.min(mins[o],row[b]);
    }
    for(let h=0;h<3;h++)if(!U.includes(E[h])){
      const v=atoms(p[0].concat(p[h+1]).map(val));
      check(v.reduce((a,b)=>a+b,0)===416&&Math.min(...v)>=0,'invalid local atoms');
      amin=Math.min(amin,...v);families++;
    }
  }
  console.log({counts,patterns:seen.size,quadShapes:used.size,atomFamilies:families,amin,mins});
  check(seen.size===163856&&used.size===67&&families===470019,'classification counts');
  check(counts.join()==='899548,148695,12306,174'&&amin===0,'bad sample counts');
  check(Object.keys(table).every(k=>used.has(k)),'unused shape');
}
dual();
verify();
check(13*coeff.a===5*coeff.unit&&138*coeff.a>53*coeff.unit,'density check');
console.log('PASS: all intervals >= 5/13; triple-ratio class exactly 5/13 for N >= 13.');
