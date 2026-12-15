// SPDX-License-Identifier: Apache-2.0 OR MIT
// Alexander Stephen Donahue. Exact affine row cancellation. Node.js, no dependencies.
// [positive integer multiplier, first site, common difference, ones, zeros].
const nine=[[13,2,1,[2],[0,1 ]],
[2,6,1,[8],[0,4 ]],
[4,9,1,[10],[0,5 ]],
[1,0,5,[],[1,7,8 ]],
[4,3,3,[0,2,9],[ ]],
[1,2,2,[0,6],[5 ]],
[4,0,3,[0,1,4],[ ]],
[4,2,5,[],[0,3,9 ]],
[1,0,5,[1,7,8],[]]];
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
const expected={M:10,a:-26,Q1_3_2:-3,T1_4:4,T1_9:4,T1_10:4,T1_5:3,T1_6:-5,T2_7:-5,T3_4:-5};
requireTrue(equal(residue(nine),expected),'seven-shape identity failed');
const globalRows=[[268,0,15,[],[12,14,18 ]],
[800,1,3,[4],[0,8 ]],
[452,0,5,[1,7,8],[ ]],
[380,0,9,[0,6,8],[ ]],
[170,5,2,[7],[0,14 ]],
[452,0,5,[],[1,7,8 ]],
[890,5,1,[6],[0,12 ]],
[464,0,3,[0,1,4],[ ]],
[1286,0,1,[0],[4,8 ]],
[340,1,4,[],[0,6,8 ]],
[7764,0,1,[2],[3,4 ]],
[156,0,1,[0,3],[9 ]],
[142,2,3,[5],[0,10 ]],
[1116,2,5,[],[0,3,9 ]],
[14,0,2,[4,5,12],[ ]],
[200,0,6,[],[3,5,9 ]],
[340,0,3,[0,2,8],[ ]],
[408,0,1,[0,6],[4 ]],
[636,0,3,[],[8,9,12 ]],
[340,0,1,[0,6,8],[ ]],
[636,0,3,[3,4,12],[ ]],
[636,0,2,[0],[9,18 ]],
[256,0,3,[0,4,9],[ ]],
[14,0,6,[0],[7,14 ]],
[1540,0,3,[0,2,9],[ ]],
[224,0,9,[0,6],[2 ]],
[14,0,11,[],[2,6,8 ]],
[14,0,11,[],[4,12,16 ]],
[28,0,5,[0],[8,16 ]],
[7,4,3,[7],[0,14 ]],
[28,0,3,[0],[7,14 ]],
[28,0,3,[6],[10,14 ]],
[28,0,11,[0,14,16],[ ]],
[14,3,4,[7],[0,14 ]],
[28,0,13,[],[4,10,12 ]],
[28,0,10,[],[4,6,9]]];
const globalExpected={M:6192,a:-16057};
requireTrue(equal(residue(globalRows),globalExpected),'affine identity failed');
for(const [list,target] of [[nine,expected],[globalRows,globalExpected]]){
  console.log(list.length,'rows, exact residual',residue(list));
  for(let i=0;i<list.length;i++){
    const alt=list.map(t=>t.slice());alt[i][0]++;
    requireTrue(!equal(residue(alt),target),'mutated weight passed')
  }
  console.log(list.length,'single-weight mutations rejected');
}
requireTrue(globalRows.every(([,a,d,p,q])=>Math.max(a+2*d,...p,...q)<=30),'span');
requireTrue(6192*13-5*16057===211&&6192*487<188*16057,'comparison failed');
console.log('PASS: interval limit <= 6192/16057. Gap to 5/13 = 211/208741.');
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
