// SPDX-License-Identifier: MIT OR Apache-2.0
// Alexander Stephen Donahue, Independent Researcher, Spokane, Washington.
// Run with node EndpointCheck.mjs. No packages or network required.
// The search only proposes top sets. verifyTop independently checks each one.
function check(ok,msg){if(!ok)throw Error(msg)}
function range(n){return Array.from({length:n},(_,i)=>i)}
const G=[6,8,9,10,12,16,17,18,19,21,22,24,25,26,27,31,33,34,35,37];
const G23=[3,5,6,7,9,10,12,13,14,16,17,20,22];
function block(A,k,x){
  for(let y of A){let d=y-x;if(d===0)continue
    if(range(k-1).every(i=>A.has(x+(i+1)*d)))return d
  }
  return null
}
function greedy(k,m){
 const A=new Set()
 for(let x=m-1;x>=0;x--)if(block(A,k,x)===null)A.add(x)
 return Array.from(A).sort((a,b)=>a-b)
}
function verifyTop(k,m,a){
 const A=new Set(a)
 check(A.size===a.length && a.every(x=>Number.isInteger(x)&&x>=0&&x<m),'range')
 for(let x=0;x<=m;x++)check((block(A,k,x)===null)===A.has(x),'cover/freeness at '+x)
}
function good(k,m,n){const [p,q]=k===4?[15n,22n]:[11n,14n];return (2n*BigInt(n))**q<3n**q*BigInt(m)**p}
function interval(k,a){
 const A=new Set(a)
 if(a.some(x=>block(A,k,x)!==null))return null
 const l=Math.min(...a),u=Math.max(...a)
 for(let x=l;x<=u;x++)if(!A.has(x)&&block(A,k,x)===null)return null
 let p=l-1,q=u+1
 while(block(A,k,p)!==null)p--
 while(block(A,k,q)!==null)q++
 return [l-p-1,q-u-1]
}
function tops(k){
 let limit=(k-1)*(k===4?5:45),out=Array(limit).fill(null)
 function add(a){
 const c=interval(k,a);if(!c)return
 let [l,r]=c
 const min=Math.min(...a),max=Math.max(...a)
 for(let m=max-min+1;m<limit &&m<=max-min+l+r;m++){
  let y=a.map(x=>x-min+Math.min(l,m-1-(max-min)))
  if(Math.max(...y)+r<m)continue
  if(!out[m]||out[m].length>y.length)out[m]=y
 }
 }
 const B=k===4?[[5,[1,2,3]]]:[[45,G],[23,G23],[5,[0,1,2,3]],[31,[3,6,7,9,11,12,13,14,17,18,19,20,22,24,25,28]],[37,[3,4,5,6,9,11,12,13,14,17,18,19,20,22,25,26,27,28]]]
 for(let m=1;m<=limit;m++){
 const s=greedy(k,m);add(s)
 for(let [b,g] of B)if(b*m<=limit+2*b)add(s.flatMap(x=>g.map(y=>x*b+y)))
 }
 for(let [a,m,s] of [[4,11,[0,2,3,4,8,9,10]],[5,14,[0,1,2,3,5,6,8,9,10,11,13]],[5,17,[0,1,2,3,5,6,8,9,10,11,13,15,16]],[5,18,[0,1,2,3,5,6,7,10,11,12,14,15,16,17]],[5,19,[0,1,2,3,5,6,7,10,11,12,14,15,16,17]],[5,20,[0,1,2,3,5,6,8,9,10,11,13,15,16,18,19]],[5,49,[0,2,3,4,6,10,11,12,13,15,16,18,19,20,21,25,27,28,29,31,40,41,42,43,45,46,47,48]]])if(a===k)add(s)
 return out
}

function checkGenerator(k,b,g,p,q) {
  const A=new Set(g)
  check(A.size===g.length && g.every(x=>Number.isInteger(x)&&0<=x&&x<b),'digit list')
  let cycles=0, omitted=[],steps=[]
  for(let x=0;x<b;x++){
    for(let d=1;d<b;d++){
      check(range(k).some(i=>!A.has((x+i*d)%b)),'cyclic progression '+[x,d])
      cycles++
    }
    if(!A.has(x)){
      const d=block(A,k,x)
      check(Number.isInteger(d)&&d!==0 && range(k-1).every(i=>A.has(x+(i+1)*d)),'missing step')
      omitted.push(x);steps.push(d)
    }
  }
  check(BigInt(A.size)**q>BigInt(b)**p,'exponent lower comparison')
  const all=tops(k)
  let count=0
  for(let m=k-1;m<(k-1)*b;m++){
    const a=all[m]
    verifyTop(k,m,a)
    check(good(k,m,a.length),'size '+m)
    count++
  }
  for(let m=1;m<k-1;m++)check(good(k,m,m),'small interval')
  console.log({k,b,cycles,omitted,steps,topCases:count})
  return all
}
function direct(k,b,g,tops,N){
  let m=N,t=0
  while(m>=(k-1)*b){m=Math.floor(m/b);t++}
  let a=m<k-1?range(m):tops[m]
  for(let i=0;i<t;i++)a=a.flatMap(q=>g.map(r=>q*b+r))
  const S=new Set(a)
  check(S.size===a.length && a.every(x=>x>=0&&x<N),'interval range')
  const B=new Set()
  for(let y of a)for(let z of a)if(y!==z){
    const d=z-y
    if(range(k-3).every(i=>S.has(z+(i+1)*d)))B.add(y-d)
  }
  for(let x=0;x<N;x++)check(S.has(x)!==B.has(x),'direct fail '+N+' '+x)
  console.log('Direct check',k,N,S.size)
}
const A=checkGenerator(4,5,[1,2,3],15n,22n)
const C=checkGenerator(5,45,G,11n,14n)
check(20n**19n<45n**15n && 3n**3n>5n**2n && 20n**14n>45n**11n,'powers')
for(let n of [1,2,3,4,5,14,15,16,24,25,26,74,75,76,124,125,126])direct(4,5,[1,2,3],A,n)
for(let n of [1,2,3,4,5,44,45,46,179,180,181,224,225,226,2024,2025,2026,8099,8100,8101])direct(5,45,G,C,n)
for(let [k,b,g] of [[4,5,[1,2,3]],[5,45,G]])for(let x of g){
  const a=new Set(g.filter(y=>y!==x))
  check(block(a,k,x)===null,'unexpectedly redundant digit')
}
check([1,4,1,4,1].every((v,i)=>v===(1+i*3)%6),'periodic control')
console.log("PASS")
