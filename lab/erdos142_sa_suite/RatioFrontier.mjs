// SPDX-License-Identifier: MIT OR Apache-2.0
// Alexander Stephen Donahue | Arithmetic progression relaxation on intervals
// Run with node RatioFrontier.mjs. No files, libraries, or solver calls are needed.
// All numbers represent integer numerators. For two or more marked faces, missing D entries are zero.
'use strict';
const W={
  "mass": 24749,
  "a": 9536,
  "b": 2997,
  "T1_3": 722,
  "T3_5": 548,
  "ordinary": 678,
  "T1_2": 1226,
  "T1_5": 613,
  "D2_1_5": 68,
  "T1_7": 1008,
  "T2_7": 548,
  "D3_7_14": 459,
  "T1_6": 613,
  "T3_4": 548,
  "D1_2_4": 359,
  "D6_7_14": 3,
  "T4_5": 678,
  "D3_5_10": 59,
  "T3_11": 743,
  "D9_11_22": 92,
  "D3_5_16": 321,
  "one_1_6": 0,
  "one_2_7": 0,
  "one_1_5": 0,
  "one_3_11": 0,
  "one_1_3": 4,
  "one_1_7": 339,
  "D3_4_14": 206,
  "D1_2_1": 654,
  "D3_14_7": 455,
  "D1_4_2": 254,
  "D3_10_5": 92,
  "D9_22_11": 201,
  "D3_21_8": 304,
  "D7_49_8": 139,
  "D1_6_1": 549,
  "D2_1_9": 386,
  "D1_2_18": 160,
  "D2_4_3": 230,
  "D1_5_2": 68,
  "D2_11_3": 77,
  "D3_5_4": 227,
  "D3_1_8": 183,
  "D2_6_3": 120,
  "D2_14_7": 359,
  "D1_6_3": 149,
  "D4_14_7": 3,
  "D2_10_5": 218,
  "D6_22_11": 92,
  "D1_7_1": 459,
  "D1_7_2": 157,
  "D1_2_6": 495,
  "D5_2_14": 455,
  "D2_1_6": 318,
  "D3_2_10": 227,
  "D5_6_22": 90,
  "D1_5_3": 50,
  "D1_3_6": 227,
  "D1_7_14": 455,
  "D1_6_12": 120,
  "D3_11_22": 455,
  "D1_7_49": 139,
  "D3_11_77": 191,
  "D3_1_5": 227,
  "D7_1_13": 455,
  "D6_1_11": 105,
  "D7_2_12": 206,
  "D11_3_19": 108,
  "D3_2_4": 451,
  "D2_1_13": 455,
  "D4_3_5": 82,
  "D4_1_7": 424,
  "D8_7_49": 8,
  "D9_8_10": 223,
  "one_1_2": 223,
  "D1_3_2": 68,
  "D1_2_12": 89,
  "D1_7_4": 455,
  "D1_3_8": 158,
  "D4_14_9": 93,
  "D4_5_18": 40,
  "D6_8_7": 224,
  "D6_1_14": 294,
  "D1_7_56": 139,
  "D3_11_7": 198,
  "D8_10_9": 117,
  "D2_1_2": 459,
  "D7_2_14": 339,
  "D5_10_6": 109,
  "D5_10_8": 352,
  "D2_1_4": 189,
  "D1_2_14": 455,
  "D2_1_7": 451,
  "D1_2_10": 101,
  "D3_6_10": 104,
  "D3_6_22": 288,
  "D2_4_5": 339,
  "one_3_5": 0,
  "D5_1_12": 46,
  "D8_4_9": 57,
  "one_3_4": 0,
  "D9_5_10": 41,
  "D9_5_28": 107,
  "D2_1_11": 254,
  "D7_3_11": 194,
  "D2_3_11": 459,
  "D1_5_12": 79,
  "D5_10_9": 213,
  "D5_4_28": 4,
  "D4_3_14": 3,
  "D4_2_21": 223,
  "D5_3_7": 201,
  "D2_1_21": 455,
  "D3_1_7": 263,
  "D4_2_7": 3,
  "D5_4_18": 455,
  "D1_2_9": 223,
  "D7_2_18": 3,
  "D7_1_56": 139,
  "D1_2_5": 227,
  "D7_1_7": 107,
  "D1_2_21": 455,
  "D4_3_6": 183,
  "D6_3_19": 455,
  "D6_3_11": 455,
  "D1_3_28": 46,
  "D4_5_23": 324,
  "D3_1_28": 46,
  "D1_6_14": 339,
  "D7_1_10": 69,
  "one_4_5": 0,
  "D10_5_12": 106,
  "D8_4_15": 133,
  "D7_1_16": 455,
  "D5_3_16": 192,
  "D11_3_28": 385,
  "D5_4_6": 227,
  "D5_10_12": 27,
  "D4_8_15": 80,
  "D1_7_16": 455,
  "D4_5_10": 28,
  "D5_4_8": 22,
  "D2_1_15": 68,
  "D7_5_9": 26,
  "D3_13_8": 357,
  "D7_1_48": 74,
  "D3_6_5": 288,
  "D9_19_14": 113,
  "D1_2_11": 288,
  "D3_11_10": 3,
  "D8_7_9": 224,
  "none": 219,
  "X": 0
};
const tags=[[1,2],[1,3],[1,7],[1,6],[2,7],[3,4],[1,5],[3,5],[3,11],[4,5]];
const restricted=[
[162,2,6,[14],[0,7]],
[746,6,3,[],[0,3,4]],
[332,7,1,[0,1,8],[]],
[2456,3,3,[0,2,9],[]],
[2802,6,1,[8],[0,4]],
[851,7,2,[9],[0,18]],
[498,5,2,[3,9],[0]],
[332,8,8,[0,7,24],[]],
[331,10,3,[10],[0,5]],
[11233,2,1,[2],[0,1]],
[498,3,3,[0,4,9],[]],
[572,0,5,[],[1,7,8]],
[248,0,9,[0,6,8],[]],
[634,0,3,[0,1,4],[]],
[1958,2,5,[],[0,3,9]],
[166,8,3,[0,12,14],[]],
[166,8,3,[14],[0,7]],
[662,6,1,[0,2,8],[]],
[240,0,5,[1,7,8],[]],
[1018,8,3,[8],[0,4]],
[662,2,3,[0,6,8],[]],
[634,4,1,[0,6],[2]],
[1352,5,1,[6],[0,12]],
[332,15,1,[0,14,17],[]],
[248,14,2,[18],[0,9]],
[746,6,3,[0,8,9],[]],
[166,3,2,[0,1,7],[]],
[662,1,4,[],[0,6,8]],
[332,14,5,[],[0,16,17]],
[332,3,5,[],[0,1,9]],
[166,4,7,[],[0,12,14]]
];
const universal=[
[1816,0,1,[0],[4,8]],
[408,0,9,[0,6],[2]],
[438,0,3,[0,1,4],[]],
[9523,0,1,[2],[3,4]],
[908,0,3,[3,4,12],[]],
[574,1,4,[],[0,6,8]],
[108,0,7,[],[4,6,18]],
[1920,0,3,[0,2,9],[]],
[179,2,3,[5],[0,10]],
[658,0,3,[],[8,9,12]],
[486,0,5,[],[1,7,8]],
[486,0,5,[1,7,8],[]],
[341,5,2,[7],[0,14]],
[280,0,15,[],[12,14,18]],
[1095,5,1,[6],[0,12]],
[837,1,3,[4],[0,8]],
[330,0,1,[0,6],[4]],
[250,0,3,[0,4],[12]],
[574,0,1,[0,6,8],[]],
[574,0,3,[0,2,8],[]],
[1478,2,5,[],[0,3,9]],
[250,0,3,[0,4,9],[]],
[108,0,11,[],[4,12,16]],
[34,0,6,[],[3,5,9]],
[658,0,2,[0],[9,18]],
[108,0,6,[0],[7,14]],
[408,0,9,[0,6,8],[]],
[108,0,3,[0],[7,14]],
[108,0,5,[0],[8,16]],
[108,0,10,[],[4,6,9]],
[108,0,2,[2,5,16],[]],
[54,0,1,[0],[12,24]],
[108,0,7,[2,6,7],[]],
[54,0,15,[],[6,7,9]],
[54,0,3,[4,6,27],[]]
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

const expected={"a":-24749,"T5_7":162,"M":9536,"T1_8":-1410,"T2_9":1702,"Q7_9_8":-332,"T5_6":331,"T3_10":331,"T2_3":1018,"T3_8":1018,"Q2_1_14":-332,"T2_5":-828,"T2_17":-332,"T3_16":-332,"T1_16":-664,"Q2_1_16":332,"T4_9":-332,"T1_12":-332,"Q1_8_4":332,"T1_4":-166,"T1_11":-166};
function checkDual(L,target){
  const r=residue(L);
  requireTrue(equal(r,target),'coefficient mismatch');
  for(let i=0;i<L.length;i++){
    const alt=L.map(t=>t.slice());alt[i][0]++;
    requireTrue(!equal(residue(alt),target),'mutation missed')
  }
  console.log(L.length,'weighted rows',r);
}

function certify(W,tags,restricted,expected,stats){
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
  return W[k]??0;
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
  requireTrue(R.size===39+60*tags.length,'plane count');
  return [...R.values()];
}
function det(a,b,c,d,e,f,g,h,i){return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)}
function verify(){
  const M=planes(),K=M.length,B=tags.length>8?4194304n:1048576n, big=M.map(row=>row.map(BigInt));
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
  requireTrue(Object.keys(W).filter(k=>k.startsWith('D')).every(k=>used.has(k)),'unused gap');
  requireTrue(families===stats.families && atoms===stats.atoms && used.size===stats.shapes &&
    overlaps.join()===stats.overlaps.join(),"arrangement counts");
  console.log({families,overlaps,atoms,shapes:used.size,minLift,minAtom});
}
checkDual(restricted,expected);

  requireTrue(expected.M*W.mass===-expected.a*W.a,'ratio mismatch');
  requireTrue(W.X===0&&Object.values(W).every(v=>Number.isSafeInteger(v)&&v>=0&&v<=W.mass)&&
    W.mass>0&&W.mass<10000000, 'numerator out of bounds');
  if(tags.length===10){
    requireTrue(W.T4_5===W.ordinary&&W.D5_4_18===455&&W.one_1_2===223,'four-site separation');
    for(const [U,d,expectedSlack] of [[[8,12,17],14,0],[[12,18,19],30,100]]){
      requireTrue(lifts(moments(U,[0,d,2*d]))[0]===expectedSlack,'regression lift');
    }
  }
  let tc=0,qc=0;
  for(let [k,v] of Object.entries(expected)){
    if(k[0]==='T'){
      let [p,q]=k.slice(1).split('_').map(Number);
      requireTrue(tri(0,p,p+q)==='ordinary','not a common triple');tc+=v;
    }
    if(k[0]==='Q'){
      const [p,q,r]=k.slice(1).split('_').map(Number);
      const U=[0,p,p+q,p+q+r];
      const faces=U.map((x,i)=>tri(...U.filter((y,j)=>j!==i)));
      requireTrue(faces.filter(t=>t!=='ordinary').join()==='T1_2','wrong quadruple');qc+=v;
    }
  }
  requireTrue(tc===0&&qc===0,'residual sum');
for(let [w,a,d,P,Q] of restricted){
  const v=lifts(moments(P.concat(Q),[a,a+d,a+d+d]));
  requireTrue(v[(1<<P.length)-1]===0,'dual slack')
}
verify();

}
checkDual(universal,{M:7776,a:-20165,Q4_2_21:-54});
certify(W,tags,restricted,expected,{"families":2707477,"overlaps":[2578933,125082,3433,29],"atoms":7990396,"shapes":722,"minLift":0,"minAtom":0});

// 7 marked ratios. Same proof, with the smaller arrangement.
certify(
{"mass":6484,"a":2496,"b":782,"T1_3":188,"ordinary":174,"T1_2":316,"T1_5":142,"D2_1_5":8,"T1_7":256,"T2_7":142,"D3_7_14":140,"T1_6":174,"T3_4":142,"D1_2_4":99,"D3_5_10":50,"D3_5_16":92,"one_1_6":1,"one_2_7":0,"one_1_5":0,"D1_2_1":180,"D3_14_7":82,"D1_4_2":65,"D6_14_7":34,"D3_10_5":10,"D4_21_7":8,"one_1_7":83,"one_1_3":34,"D7_49_8":8,"D1_6_1":173,"D2_1_9":32,"D1_2_18":24,"D1_4_3":25,"D2_4_3":66,"D1_5_2":8,"D2_6_3":78,"D2_14_7":74,"D1_6_3":40,"D2_10_5":48,"D1_7_1":83,"D1_7_2":48,"D1_2_6":136,"D5_2_14":74,"D2_1_6":76,"D3_4_14":76,"D3_2_10":10,"D1_3_6":74,"D1_7_14":96,"D1_6_12":34,"D1_7_49":18,"D3_2_4":100,"D3_1_5":46,"D7_1_13":96,"D2_1_13":100,"D1_3_2":8,"D1_2_12":10,"D1_7_4":99,"D1_3_8":50,"D2_12_7":31,"one_1_2":74,"D6_8_7":42,"D6_1_14":100,"D1_5_3":32,"D4_3_21":14,"D2_1_2":114,"D7_2_14":26,"D2_1_4":43,"D1_2_14":96,"D2_1_7":100,"D4_1_7":109,"D8_4_9":42,"one_3_4":0,"D7_2_12":66,"D9_4_14":10,"D6_1_11":56,"D2_1_11":75,"D3_4_8":16,"D4_2_21":8,"D2_1_21":100,"D3_1_7":40,"D3_1_8":38,"D1_2_9":74,"D7_1_56":10,"D1_2_5":100,"D7_1_7":10,"D1_2_21":100,"D4_3_6":26,"D7_1_16":100,"D3_5_4":28,"D4_3_5":43,"D1_7_16":100,"D1_6_14":14,"D3_1_17":12,"D7_1_48":19,"D3_13_8":70,"D1_7_56":10,"none":34,"X":0},
[[1,2],[1,3],[1,7],[1,6],[2,7],[3,4],[1,5]],
[[10,5,1,[5],[0,9]],[10,6,3,[],[0,3,4]],[186,6,1,[8],[0,4]],[2,8,3,[8],[0,4]],[28,0,15,[],[12,14,18]],[68,0,5,[],[1,7,8]],[98,14,2,[18],[0,9]],[745,2,1,[2],[0,1]],[50,1,4,[],[0,6,8]],[56,3,6,[0,5,9],[]],[50,5,1,[6],[0,12]],[28,3,12,[],[0,5,9]],[50,2,3,[0,6,8],[]],[128,3,3,[0,2,9],[]],[28,0,6,[],[3,5,9]],[50,6,1,[0,2,8],[]],[68,0,5,[1,7,8],[]],[78,6,3,[0,8,9],[]],[96,8,3,[14],[0,7]],[100,2,5,[],[0,3,9]],[68,6,3,[8,12],[0]]],
{"a":-1621,"T2_5":-40,"T4_5":70,"M":624,"T1_8":88,"T2_3":-110,"T3_8":2,"T3_5":-50,"Q5_4_6":-28,"T2_9":-28,"T5_22":-28,"Q5_4_18":28,"T3_11":96},
{"families":1063243,"overlaps":[993706,66936,2572,29],"atoms":3117562,"shapes":340,"minLift":0,"minAtom":0});

// 8 marked ratios. Same proof, with the smaller arrangement.
certify(
{"mass":12766,"a":4916,"b":1542,"T1_3":372,"T3_5":284,"ordinary":342,"T1_2":626,"T1_5":308,"D2_1_5":18,"T1_7":508,"T2_7":284,"D3_7_14":170,"T1_6":318,"T3_4":296,"D1_2_4":201,"D3_5_16":204,"one_1_6":23,"one_2_7":0,"one_1_5":0,"one_1_3":88,"one_1_7":171,"D1_2_1":354,"D3_14_7":144,"D1_4_2":117,"D6_14_7":172,"D3_10_5":46,"D1_6_1":295,"D2_1_9":78,"D1_2_18":62,"D2_4_3":144,"D1_5_2":18,"D2_6_3":9,"D2_14_7":166,"D1_6_3":30,"D2_10_5":140,"D1_7_1":213,"D1_7_2":82,"D1_2_6":260,"D5_2_14":136,"D2_1_6":140,"D3_4_14":104,"D3_2_10":22,"D1_5_3":48,"D1_3_6":84,"D1_7_14":204,"D1_7_49":20,"D3_1_5":112,"D7_1_13":186,"D6_1_11":31,"D7_2_12":104,"D5_1_9":22,"D4_3_9":112,"D3_2_4":204,"D7_6_8":6,"D2_1_13":204,"D4_3_5":95,"D4_1_7":225,"D8_7_49":48,"D4_3_21":76,"D1_3_2":18,"D1_2_12":87,"D1_7_4":171,"D1_3_8":86,"D2_12_7":28,"one_1_2":138,"D6_8_7":12,"D6_1_14":204,"D3_5_4":38,"D3_1_8":82,"D1_7_56":20,"D2_1_2":252,"D7_2_14":56,"D2_1_4":88,"D1_2_14":204,"D2_1_7":254,"D3_6_8":34,"one_3_5":0,"D8_4_9":46,"one_3_4":0,"D9_4_14":26,"D2_1_11":117,"D1_5_12":10,"D3_4_8":52,"D2_1_21":204,"D3_1_7":110,"D1_2_9":102,"D3_4_17":52,"D7_1_56":20,"D1_2_5":204,"D1_2_21":194,"D6_3_7":80,"D4_3_6":16,"D5_3_7":50,"D7_1_16":186,"D5_3_16":8,"D1_7_16":204,"D3_13_8":99,"D1_2_15":24,"none":24,"X":0},
[[1,2],[1,3],[1,7],[1,6],[2,7],[3,4],[1,5],[3,5]],
[[282,2,3,[0,6,8],[]],[72,6,3,[],[0,3,4]],[379,5,1,[6],[0,12]],[141,10,3,[10],[0,5]],[432,6,3,[8,12],[0]],[980,3,3,[0,2,9],[]],[504,6,3,[0,8,9],[]],[5966,2,1,[2],[0,1]],[686,2,5,[],[0,3,9]],[72,0,9,[0,6,8],[]],[758,8,3,[14],[0,7]],[758,14,2,[18],[0,9]],[536,0,5,[],[1,7,8]],[294,0,6,[],[3,5,9]],[1354,6,1,[8],[0,4]],[122,0,3,[0,1,4],[]],[282,6,1,[0,2,8],[]],[588,3,6,[0,5,9],[]],[294,0,15,[],[12,14,18]],[536,0,5,[1,7,8],[]],[294,3,12,[],[0,5,9]],[282,1,4,[],[0,6,8]],[122,4,1,[0,6],[2]]],
{"M":4916,"a":-12766,"T1_8":614,"T4_5":392,"T5_6":141,"T3_10":141,"T3_11":758,"T2_3":-1176,"Q5_4_6":-294,"T2_9":-294,"T5_22":-294,"Q5_4_18":294,"T2_5":-282},
{"families":1501821,"overlaps":[1414344,84589,2859,29],"atoms":4415069,"shapes":448,"minLift":0,"minAtom":0});

// 9 marked ratios. Same proof, with the smaller arrangement.
certify(
{"mass":2679,"a":1032,"b":324,"T1_3":78,"T3_5":60,"ordinary":72,"T1_2":132,"T1_5":66,"D2_1_5":6,"T1_7":108,"T2_7":60,"D3_7_14":54,"T1_6":66,"T3_4":60,"D1_2_4":37,"D3_5_10":14,"T3_11":82,"D9_11_22":42,"D3_5_16":27,"one_1_6":0,"one_2_7":0,"one_1_5":0,"one_3_11":2,"one_1_3":0,"one_1_7":36,"D1_2_1":72,"D3_14_7":34,"D1_4_2":29,"D6_14_7":18,"D3_10_5":6,"D9_22_11":16,"D1_6_1":65,"D2_1_9":18,"D1_2_18":12,"D2_4_3":30,"D1_5_2":6,"D2_6_3":5,"D2_14_7":36,"D1_6_3":36,"D2_10_5":30,"D6_22_11":40,"D1_7_1":36,"D1_7_2":18,"D1_2_6":54,"D5_2_14":30,"D2_1_6":30,"D3_4_14":18,"D3_2_10":6,"D5_6_22":42,"D1_5_3":18,"D3_11_3":70,"D1_3_6":18,"D1_7_14":42,"D3_11_22":42,"D1_7_49":6,"D3_1_5":24,"D7_1_13":42,"D6_1_11":6,"D7_2_12":24,"D5_1_9":6,"D3_2_4":42,"D2_1_13":42,"D4_3_5":11,"D4_1_7":43,"D8_7_49":12,"D4_3_21":12,"D1_3_2":6,"D1_7_4":42,"D1_3_8":18,"D2_12_7":6,"one_1_2":30,"D6_8_7":4,"D6_1_14":12,"D3_5_4":13,"D3_1_8":18,"D1_7_56":6,"D3_11_7":14,"D2_1_2":58,"D7_2_14":12,"D5_10_6":18,"D2_1_4":23,"D1_2_14":42,"D2_1_7":49,"D3_6_8":2,"D3_6_22":42,"one_3_5":0,"D5_1_12":6,"D8_4_9":6,"one_3_4":0,"D9_5_28":22,"D2_1_11":29,"D7_3_11":30,"D2_3_11":40,"D5_10_9":18,"D3_4_8":12,"D2_1_21":42,"D3_1_7":24,"D1_2_9":17,"D3_4_17":12,"D7_1_56":6,"D1_2_5":31,"D1_2_21":42,"D6_3_19":9,"D5_3_7":9,"D6_3_11":33,"D7_1_16":42,"D5_3_16":3,"D11_3_28":30,"D1_7_16":42,"D3_11_28":8,"D2_1_15":6,"D3_13_8":29,"D3_6_5":42,"D1_2_11":42,"none":2,"X":0},
[[1,2],[1,3],[1,7],[1,6],[2,7],[3,4],[1,5],[3,5],[3,11]],
[[2,6,3,[],[0,3,4]],[122,5,1,[6],[0,12]],[131,8,3,[8],[0,4]],[122,6,3,[0,8,9],[]],[1185,2,1,[2],[0,1]],[56,8,8,[0,7,24],[]],[122,6,1,[0,2,8],[]],[18,2,6,[14],[0,7]],[56,3,6,[0,5,9],[]],[2,5,1,[5],[0,9]],[36,0,5,[],[1,7,8]],[56,3,12,[],[0,5,9]],[306,6,1,[8],[0,4]],[61,10,3,[10],[0,5]],[244,3,3,[0,2,9],[]],[122,1,4,[],[0,6,8]],[140,14,2,[18],[0,9]],[244,2,5,[],[0,3,9]],[120,6,3,[8,12],[0]],[36,0,5,[1,7,8],[]],[56,14,5,[],[0,16,17]],[122,2,3,[0,6,8],[]],[56,15,1,[0,14,17],[]]],
{"M":1032,"a":-2679,"T1_8":138,"T4_5":84,"T2_3":-37,"T3_8":131,"Q7_9_8":-56,"T5_7":18,"T2_5":-120,"T2_9":-56,"T5_22":-56,"Q5_4_18":56,"T5_6":61,"T3_10":61,"T2_17":-56,"T3_16":-56,"T1_16":-112,"Q2_1_16":56,"Q2_1_14":-56},
{"families":2046094,"overlaps":[1939587,103332,3146,29],"atoms":6028571,"shapes":579,"minLift":0,"minAtom":0});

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
