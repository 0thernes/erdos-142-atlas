// SPDX-License-Identifier: MIT OR Apache-2.0
// Alexander Stephen Donahue | Arithmetic progression relaxation on intervals
// Run with node SixRatios.mjs. No files, libraries, or solver calls are needed.
// All numbers represent integer numerators. A missing D entry has value W.none.
'use strict';
const W={
  "T1_2": 2376,
  "T1_3": 1408,
  "T1_7": 1936,
  "a": 19040,
  "b": 5948,
  "ordinary": 1236,
  "X": 0,
  "mass": 49500,
  "T1_6": 1172,
  "T2_7": 1140,
  "T3_4": 1172,
  "D2_1_5": 88,
  "D3_7_14": 891,
  "one_1_7": 618,
  "D1_2_4": 827,
  "D6_7_14": 345,
  "one_2_7": 13,
  "D3_5_16": 471,
  "one_1_6": 13,
  "D1_2_1": 1320,
  "D3_14_7": 345,
  "D1_4_2": 345,
  "D6_14_7": 345,
  "one_1_3": 13,
  "D3_21_4": 203,
  "D7_49_16": 203,
  "D1_6_1": 759,
  "D1_7_42": 203,
  "D2_4_21": 345,
  "D2_1_9": 40,
  "D9_49_14": 203,
  "D2_7_63": 203,
  "D1_2_18": 345,
  "D1_4_3": 203,
  "D2_4_3": 382,
  "D21_3_25": 203,
  "D2_6_3": 203,
  "D2_14_7": 203,
  "D1_6_3": 345,
  "D4_14_7": 345,
  "D1_7_1": 492,
  "D6_42_7": 203,
  "D1_7_2": 203,
  "D1_2_6": 1024,
  "D5_2_14": 432,
  "D2_1_6": 758,
  "D3_4_14": 345,
  "D4_28_21": 203,
  "D1_3_6": 203,
  "D1_7_14": 671,
  "D1_6_12": 345,
  "D2_7_14": 345,
  "D1_6_42": 203,
  "D2_7_49": 203,
  "D2_14_49": 203,
  "D3_21_28": 203,
  "D21_3_32": 203,
  "D3_2_4": 872,
  "D3_1_5": 364,
  "D7_6_8": 345,
  "D7_1_13": 432,
  "D2_1_13": 912,
  "D1_3_2": 88,
  "D3_4_28": 203,
  "D1_2_12": 345,
  "D1_7_28": 203,
  "D1_7_4": 446,
  "D1_3_8": 345,
  "D2_12_7": 345,
  "one_1_2": 212,
  "D4_14_9": 345,
  "D6_8_7": 345,
  "D6_1_14": 345,
  "D2_1_2": 779,
  "D7_2_14": 203,
  "D2_1_4": 345,
  "D14_2_47": 203,
  "D1_2_14": 811,
  "D1_2_7": 345,
  "D2_1_7": 891,
  "D3_6_8": 345,
  "D4_1_7": 891,
  "D16_7_49": 203,
  "D8_4_9": 345,
  "one_3_4": 13,
  "D7_2_12": 345,
  "D4_3_25": 203,
  "D9_4_14": 345,
  "D9_14_49": 203,
  "D4_8_9": 345,
  "D1_7_6": 203,
  "D3_4_8": 345,
  "D4_3_14": 345,
  "D2_1_21": 673,
  "D3_1_7": 88,
  "D4_2_7": 345,
  "D2_1_18": 345,
  "D3_1_8": 212,
  "D9_7_56": 203,
  "D1_2_9": 345,
  "D3_4_17": 203,
  "D1_2_5": 437,
  "D1_5_2": 88,
  "D4_3_6": 345,
  "D7_1_16": 533,
  "D7_2_18": 345,
  "D5_3_6": 345,
  "D3_5_4": 345,
  "D17_4_28": 203,
  "D6_1_11": 345,
  "D4_3_5": 345,
  "D1_7_16": 570,
  "D3_21_32": 203,
  "D1_6_14": 345,
  "D2_7_18": 345,
  "D2_1_11": 345,
  "D7_1_41": 203,
  "D7_5_9": 345,
  "D3_11_7": 345,
  "D6_1_49": 203,
  "D3_13_8": 446,
  "D4_2_21": 345,
  "D7_1_28": 203,
  "D6_1_41": 203,
  "D7_2_47": 203,
  "D7_2_63": 203,
  "D4_3_49": 203,
  "D7_41_8": 203,
  "D1_2_21": 774,
  "D1_7_48": 203,
  "D1_6_49": 203,
  "D3_4_49": 203,
  "D7_25_24": 203,
  "D9_47_16": 203,
  "none": 13,
  "D7_17_32": 203
};
const tags=[[1,2],[1,3],[1,7],[1,6],[2,7],[3,4]];
const dual19=[
[122,0,1,[0,6,8],[]],
[92,0,5,[],[1,7,8]],
[306,0,2,[0],[1,8]],
[16,0,3,[0,8,9],[]],
[106,6,3,[0,8,9],[]],
[122,0,4,[],[1,3,9]],
[2,5,2,[5],[0,6]],
[168,0,2,[0],[9,18]],
[8,3,3,[0,4,9],[]],
[112,0,3,[0],[7,14]],
[92,0,5,[1,7,8],[]],
[112,0,6,[0],[7,14]],
[8,3,12,[],[0,5,9]],
[96,6,3,[8,12],[0]],
[244,0,3,[0,2,9],[]],
[1109,0,1,[2],[3,4]],
[10,0,3,[],[8,9,12]],
[244,2,5,[],[0,3,9]],
[122,2,3,[0,6,8],[]]
];
const global36=[
[268,0,15,[],[12,14,18]],
[800,1,3,[4],[0,8]],
[452,0,5,[1,7,8],[]],
[380,0,9,[0,6,8],[]],
[170,5,2,[7],[0,14]],
[452,0,5,[],[1,7,8]],
[890,5,1,[6],[0,12]],
[464,0,3,[0,1,4],[]],
[1286,0,1,[0],[4,8]],
[340,1,4,[],[0,6,8]],
[7764,0,1,[2],[3,4]],
[156,0,1,[0,3],[9]],
[142,2,3,[5],[0,10]],
[1116,2,5,[],[0,3,9]],
[14,0,2,[4,5,12],[]],
[200,0,6,[],[3,5,9]],
[340,0,3,[0,2,8],[]],
[408,0,1,[0,6],[4]],
[636,0,3,[],[8,9,12]],
[340,0,1,[0,6,8],[]],
[636,0,3,[3,4,12],[]],
[636,0,2,[0],[9,18]],
[256,0,3,[0,4,9],[]],
[14,0,6,[0],[7,14]],
[1540,0,3,[0,2,9],[]],
[224,0,9,[0,6],[2]],
[14,0,11,[],[2,6,8]],
[14,0,11,[],[4,12,16]],
[28,0,5,[0],[8,16]],
[7,4,3,[7],[0,14]],
[28,0,3,[0],[7,14]],
[28,0,3,[6],[10,14]],
[28,0,11,[0,14,16],[]],
[14,3,4,[7],[0,14]],
[28,0,13,[],[4,10,12]],
[28,0,10,[],[4,6,9]]
];
function requireTrue(b,msg){if(!b)throw new Error(msg)}
function gcd(a,b){return b?gcd(b,a%b):a}
function key(s){
  let v=[...new Set(s)].sort((a,b)=>a-b);
  if(v.length<3)return ['M','a','b'][v.length];
  for(let i=0;i<v.length;i++)for(let j=0;j<i;j++)if(v.includes(2*v[i]-v[j]))return null;
  let gaps=v.slice(1).map((x,i)=>x-v[i]),g=gaps.reduce(gcd);
  if(gaps[0]>gaps.at(-1))gaps.reverse();
  return (v.length===3?'T':'Q')+gaps.map(x=>x/g).join('_');
}
function residue(list,all=false){
  const r={};
  function add(s,v){let k=key(s);if(k!==null)r[k]=(r[k]??0)+v}
  function expand(E,P,Q,w){
    if(Q.length){expand(E,P,Q.slice(1),w);expand(E,P.concat(Q[0]),Q.slice(1),-w);return}
    add(P,2*w);for(let e of E)add(P.concat(e),-w)
  }
  for(let [w,x,d,P,Q] of list){
    requireTrue([x,d,w,...P,...Q].every(t=>Number.isSafeInteger(t)&&t>=0&&t<1000000000)&&w>0&&d>0,'invalid coefficients');
    requireTrue(P.length+Q.length<=3&&new Set([...P,...Q]).size===P.length+Q.length,'multiplier support');
    expand([x,x+d,x+2*d],P,Q,w);
  }
  for(let k in r){requireTrue(Number.isSafeInteger(r[k]),'overflow');if(!all&&r[k]===0)delete r[k]}
  return r
}
function equal(r,s){return Object.keys({...r,...s}).every(k=>r[k]===s[k])}

const expected={M:952,a:-2475,T1_8:158,T4_5:152,T5_7:112,T3_11:112,
  T2_5:-120,T3_5:-122,T1_5:-252,T2_3:-24,T2_9:-8,T5_22:-8,
  Q1_5_3:-16,Q5_4_6:8,Q5_4_18:8};
function checkDual(L,target){
  const r=residue(L);
  requireTrue(equal(r,target),'coefficient mismatch');
  for(let i=0;i<L.length;i++){
    const alt=L.map(t=>t.slice());alt[i][0]++;
    requireTrue(!equal(residue(alt),target),'mutation missed')
  }
  console.log(L.length,'weighted rows',r);
}
function tri(a,b,c){
  if(a>b)[a,b]=[b,a];if(b>c)[b,c]=[c,b];if(a>b)[a,b]=[b,a];
  let u=b-a,v=c-b;if(u>v)[u,v]=[v,u];
  if(!u)return 'b';if(u===v)return 'X';
  if(typeof u==='bigint'){
    for(let [i,j] of tags)if(u*BigInt(j)===v*BigInt(i))return 'T'+i+'_'+j
  }else for(let [i,j] of tags)if(u*j===v*i)return 'T'+i+'_'+j
  return 'ordinary';
}
const used=new Set();
function four(A,T){
  if(T.includes('X'))return 0;
  const marked=T.filter(s=>s!=='ordinary');
  if(!marked.length)return W.none;
  if(marked.length===1)return W['one_'+marked[0].slice(1)];
  const [a,b,c,d]=A.sort((i,j)=>i<j?-1:i>j?1:0);
  let u=b-a,v=c-b,w=d-c;if(u>w)[u,w]=[w,u];
  const g=gcd(gcd(u,v),w);
  const k='D'+[u/g,v/g,w/g].join('_');
  used.add(k);
  return W[k]??W.none;
}
function moments(U,E){
  const [x,y,z]=U,t=tri(x,y,z),{mass,a,b}=W;
  return [[mass,a,a,b,a,b,b,W[t]],...E.map(e=>{
    const h=tri(x,y,e),i=tri(x,z,e),j=tri(y,z,e);
    const q=U.includes(e)?W[t]:four([x,y,z,e],[t,h,i,j]);
    return [a,x===e?a:b,y===e?a:b,W[h],z===e?a:b,W[i],W[j],q]
  })]
}
function transform(v){
  for(let b=1;b<v.length;b*=2)
    for(let i=0;i<v.length;i++)if(!(i&b))v[i]-=v[i|b];
  return v
}
function lifts([a,b,c,d]){return transform(a.map((x,i)=>2*x-b[i]-c[i]-d[i]))}
function planes(){
  const R=new Map();
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let k=j+1;k<6;k++){
    const S=[i,j,k];
    for(const p of S)for(const q of S)if(p!==q)for(const [u,v] of [[1,1],...tags]){
      const r=Array(6).fill(0);r[p]=u;r[q]=v;r[i+j+k-p-q]=-u-v;
      const row=[r[0],r[1],r[2],-r[4]-2*r[5]];
      R.set(row.join(),row);
    }
  }
  for(let i=0;i<3;i++)for(let a=0;a<=2;a++){
    const r=[0,0,0,a];r[i]=1;R.set(r.join(),r)
  }
  requireTrue(R.size===399,'plane count');
  return [...R.values()];
}
function det(a,b,c,d,e,f,g,h,i){return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)}
function verify(){
  const M=planes(),K=M.length,B=1048576n, big=M.map(row=>row.map(BigInt));
  for(let j=0;j<3;j++){let r=[0n,0n,0n,B**BigInt(j+1)];r[j]=1n;big.push(r)}
  let families=0,atoms=0,minLift=Infinity,minAtom=Infinity;
  const overlaps=[0,0,0,0];
  for(let i=2;i<big.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
    const A=i<K?M:big,[a,b,c,r]=A[i],[d,e,f,s]=A[j],[g,h,l,t]=A[k];
    const m=det(a,b,c,d,e,f,g,h,l);if(!m)continue;
    const x=det(r,b,c,s,e,f,t,h,l),y=det(a,r,c,d,s,f,g,t,l),z=det(a,b,r,d,e,s,g,h,t);
    if(x===y||x===z||y===z)continue;
    // Only the ordinary arrangement is closed under sorting and reflection.
    if(i<K&&!(m>0?x<y&&y<z&&x+z<=m+m:x>y&&y>z&&x+z>=m+m))continue;
    const U=[x,y,z],E=[m-m,m,m+m],F=moments(U,E);
    const row=lifts(F);families++;overlaps[E.filter(e=>U.includes(e)).length]++;
    minLift=Math.min(minLift,...row);
    requireTrue(minLift>=0,'negative lift at '+U+' step '+m);
    for(let l=0;l<3;l++)if(!U.includes(E[l])){
      const v=transform(F[0].concat(F[l+1]));atoms++;
      minAtom=Math.min(minAtom,...v);
      requireTrue(minAtom>=0&&v.reduce((s,b)=>s+b,0)===W.mass,'bad atom at '+U);
    }
  }
  requireTrue(used.size===250&&overlaps.join()==='666341,50530,2239,29'&&families===719139&&atoms===2102322,'coverage');
  requireTrue(Object.keys(W).filter(k=>k.startsWith('D')).every(k=>used.has(k)),'unused gap');
  console.log({families,overlaps,atoms,shapes:used.size,minLift,minAtom});
}
checkDual(dual19,expected);
checkDual(global36,{M:6192,a:-16057});
for(let [w,a,d,P,Q] of dual19){
  const v=lifts(moments(P.concat(Q),[a,a+d,a+d+d]));
  requireTrue(v[(1<<P.length)-1]===0,'dual slack')
}
requireTrue(2475*W.a===952*W.mass&&13*W.a>5*W.mass,'density');
verify();
console.log('PASS: 952/2475 <= limiting interval density <= 6192/16057.');

// Round two. The infinite argument is in the paper.
const certificates = {
  3:[[2,4,6,8],[1,4,4,6],[3,5,5,10],[1,5,6,9]],
  5:[[1,2,6,10],[1,2,2,8],[3,2,5,10],[2,2,3,6],[10,2,6,8],[3,1,0,6],[3,2,2,10],[3,2,5,8]],
  7:[[15,3,15,18],[1,3,3,21],[3,2,8,9],[6,2,7,8],[2,3,18,21],[3,3,9,21],
     [3,1,12,13],[3,2,12,16],[3,2,7,14],[2,3,4,18],[2,3,7,21],[3,1,2,12],
     [4,3,6,15],[1,3,3,18],[3,1,1,13]]
}

function sa2(k) {
  const c=new Map(), tally=[0,0,0]
  function row(w,start,d,u,v) {
    requireTrue(u!==v && d>0 && w>0,'Malformed AP')
    const ap=Array.from({length:k},(_,i)=>start+i*d)
    const n=Number(ap.includes(u))+Number(ap.includes(v))
    const sign=n===1?-1:1
    tally[n]+=w
    for(const r of ap) if(r!==u && r!==v) {
      const [a,b,t]=[u,v,r].sort((x,y)=>x-y)
      const x=Math.min(b-a,t-b), y=t-a, g=gcd(x,y)
      const key=(x/g)+'/'+(y/g)
      c.set(key,(c.get(key)||0)+w*sign)
    }
  }
  // High(j) follows from one 11 and one 10 row.
  function high(j,w){row(w,0,1,0,j);row(w,1,1,0,j)}
  if(certificates[k]) {
    for(const [w,d,u,v] of certificates[k]) row(w,0,d,u,v)
  } else if(k%2===0){
    row(1,1-k,2,0,k);row(1,2-k,2,0,k);row(1,1-k,1,0,k)
    for(let j=1;j<k;j++)high(j,1)
  } else {
    let h=(k-1)/2
    for(let j=1;j<k;j++){
      row(2,k,k,0,2*j)
      high(j,j%2===1?2:6)
    }
    for(let i=3;i<=k;i++)row(2,0,2,0,i*k)
    for(let j=-h;j<=h;j++)if(j)row(1,(-k+2)*k,2*k,0,2*j)
    for(let i=2-k;i<=k;i+=2)if(Math.abs(i)!==1)row(1,-2*h,2,0,i*k)
    row(2,1-k,1,0,k)
  }
  for(const [key,v] of c)requireTrue(v===0,'Uncancelled '+key+' at k='+k+': '+v)
  const [C,B,A]=tally
  requireTrue(A*(k-2)+C*k===B*(k-1),'Incorrect centering')
  requireTrue(A*(k*k-3*k+3)>C*(k*k-k+1),'Insufficient strength')
  if(k<=9)console.log('k, F/G/H multiplicities, shapes',k,[A,B,C],c.size)
}
for(let k=3;k<=101;k++)sa2(k)
console.log('SA2 dual identities passed for k = 3 through 101')
