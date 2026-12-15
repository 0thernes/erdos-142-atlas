// Independent tangent test for interval SA3; no imports, node TangentDev.mjs.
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
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
const delta={"12":-396,"13":-2068,"17":3344,"a":160,"b":-158,"c":4794,"T1_6":-1862,"T2_7":-5190,"T3_4":-1862,"D2_1_5":9152,"D3_7_14":836,"Q7":20281,"D1_2_4":535,"D3_5_16":35364,"D1_2_1":-11220,"D2_1_9":4160,"D2_4_3":-931,"D1_7_1":26418,"D1_2_6":7496,"D2_1_6":-4259,"D1_7_14":4576,"D3_2_4":3229,"D3_1_5":13106,"D7_1_13":37238,"D2_1_13":3538,"D1_3_2":9152,"Q5":-2702,"D2_1_2":12381,"D1_2_14":3538,"D2_1_7":39940,"D4_1_7":6244,"D2_1_21":36200,"D3_1_7":9152,"D3_1_8":-2702,"D1_2_5":1874,"D1_5_2":9152,"D7_1_16":37238,"D1_7_16":4576,"D1_2_21":36200};
function verify(){
const tags=[[1,6],[2,7],[3,4]];
let sampleCount=0,atoms=0,lifts=0,minFactor=0,bounds=[0,0]
function test(f,t,isAtom){
 if(isAtom)atoms++;else lifts++;
 for(let b=1;b<f.length;b*=2)for(let k=0;k<f.length;k++)if(!(b&k)){f[k]-=f[b+k];t[k]-=t[b+k]}
 for(let i=0;i<f.length;i++){
 if(f[i]<0||(!f[i]&&t[i]<0))throw Error('negative base or tangent');
 if(f[i]>0&&f[i]*minFactor< -t[i]){minFactor=Math.ceil(-t[i]/f[i]);bounds=[f[i],t[i]]}
 }
}
let m=0,V=new Map(),Y=[],names=[]
function col(k,y){
 if(!V.has(k)){V.set(k,m++);Y.push(y);names.push(k)}
 return V.get(k)
}
let a=col('a',160),b=col('b',50),c=col('c',10),X=col('X',0),n=col('n',416),t2=col('12',20),t3=col('13',12),t7=col('17',16)
let T=tags.map(([v,w])=>[v,w,col('T'+v+'_'+w,10)])
function tr(i,j,k){
 if(i>j)[i,j]=[j,i];if(j>k)[j,k]=[k,j];if(i>j)[i,j]=[j,i];
 let p=j-i,q=k-j;if(!p||!q)return b
 if(p>q)[p,q]=[q,p]
 if(p===q)return X
 let big=typeof p==="bigint";if((big?2n:2)*p===q)return t2
 if((big?3n:3)*p===q)return t3
 if((big?7n:7)*p===q)return t7
 for(let [r,s,t] of T)if(p*(big?BigInt(s):s)===q*(big?BigInt(r):r))return t
 return c
}
function q4(x,y,z,e,ts){
 if(e===x||e===y||e===z)return ts[0]
 if(ts.includes(X))return X
 let a1=ts.filter(u=>u!==c),a2=a1.filter(u=>u<=t7),weight=a2.length===0?0:a2[0]===t2?2:a2[0]===t3?0:1
 if(a1.length<2)return col('Q'+a1,weight)
 let [i,j,k,l]=[x,y,z,e].sort((a,b)=>a<b?-1:a>b?1:0),u=j-i,v=k-j,w=l-k,g=gcd(gcd(u,v),w)
 let key='D'+[(u<w?u:w)/g,v/g,(u<w?w:u)/g].join('_')
 return col(key,a2.length>=2?table[key]||0:weight)
}
function add(x,y,z,a0,d){
 let t=tr(x,y,z),s=[n,a,a,b,a,b,b,t],arr=[s]
 for(let e of [a0,a0+d,a0+d+d]){
 let i=tr(x,y,e),j=tr(x,z,e),k=tr(y,z,e),q=q4(x,y,z,e,[t,i,j,k])
 arr.push([a,x===e?a:b,y===e?a:b,i,z===e?a:b,j,k,q])
 }
 sampleCount++
 
 const deltaAt=arr.map(A=>A.map(i=>delta[names[i]]??0)),oldAt=arr.map(A=>A.map(i=>Y[i]))
 const [A,B,C,D]=oldAt,[W,X,Y1,Z]=deltaAt
 test(A.map((v,i)=>2*v-B[i]-C[i]-D[i]),W.map((v,i)=>2*v-X[i]-Y1[i]-Z[i]),false);
 let k=0
 for(let e of [a0,a0+d,a0+d+d]){k++;if(e!==x&&e!==y&&e!==z)test(A.concat(oldAt[k]),W.concat(deltaAt[k]),true)}
}
function planes(){
  const rows=new Map();
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let k=j+1;k<6;k++){
    const S=[i,j,k];
    for(const p of S)for(const q of S)if(p!==q)for(const [r,t] of [[1,1],[1,2],[1,3],[1,7],...tags]){
      const u=Array(6).fill(0);u[p]=r;u[q]=t;u[i+j+k-p-q]=-r-t;
      const v=[u[0],u[1],u[2],-u[4]-2*u[5]];
      rows.set(v.join(),v);
    }
  }
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){
    const v=[0,0,0,j];v[i]=1;rows.set(v.join(),v);
  }
  
  return [...rows.values()];
}
function det(a,b,c,d,e,f,g,h,i){return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)}
// The 399 ordinary rows use integers of magnitude <=18. The three generic
// coordinate rows, when used, force the whole determinant calculation to BigInt.

  const M=planes(),K=M.length, B=1048576n;
  const big=M.map(r=>r.map(BigInt));
  for(let i=0;i<3;i++){const v=[0n,0n,0n,B**BigInt(i+1)];v[i]=1n;big.push(v)}
  

  for(let i=2;i<big.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
    const A=i<K?M:big, [a,b,c,r]=A[i],[d,e,f,s]=A[j],[g,h,l,t]=A[k];
    const m=det(a,b,c,d,e,f,g,h,l);if(!m)continue;
    const x=det(r,b,c,s,e,f,t,h,l),y=det(a,r,c,d,s,f,g,t,l),z=det(a,b,r,d,e,s,g,h,t);
    if(x===y||y===z||z===x)continue;
if(i<K&&(!(m>0?x<y&&y<z:x>y&&y>z)||(m>0?x+z>2*m:x+z<2*m)))continue;
add(x,y,z,m-m,m)
}

check(K===399 && sampleCount===719139 && atoms===2102322 && lifts===719139,'unexpected coverage');
check(minFactor===37959 && 13*(160*minFactor+160)>5*416*minFactor && (160*minFactor+160)*37959===14600*416*minFactor,'bound mismatch');
console.log({K,sampleCount,atoms,lifts,minFactor,bounds,num:160*minFactor+160,den:416*minFactor})
}
verify();
