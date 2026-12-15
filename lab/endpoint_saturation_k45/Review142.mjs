// SPDX-License-Identifier: MIT OR Apache-2.0
// Alexander Stephen Donahue. Run node Review142.mjs with the other three files beside it.
import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
const read = file => readFileSync(new URL(file,import.meta.url),'utf8').replaceAll('\r','')
const files=['Endpoint142.tex','Endpoint142.lean','EndpointCheck.mjs']
const [paper,lean,work]=files.map(read)
for (const file of files)console.log(createHash("sha256").update(read(file)).digest("hex"),file)
function ok(b,why){if(!b)throw Error(why)}
function seq(n){return Array.from({length:n},(_,i)=>i)}
function gcd(a,b){return b?gcd(b,a%b):a}
function ratio(a,b){const g=gcd(a,b);return [a/g,b/g].join('/')}
const v=lean.match(/def G5 : List Nat := (\[.*?\])/)[1]
ok(JSON.stringify(JSON.parse(v))===v && work.includes('const G='+v+';')&&paper.includes(v.slice(1,-1)),'digit list mismatch')
ok(!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(lean),'proof bypass')
const rows=[...paper.matchAll(/^([45]) & (\d+) & (\d+) & (\d+) & \\texttt\{([0-9a-f]+)\}/gm)]
let end={4:2,5:3},num=0
for(const [,K,L,R,W,H] of rows){
 const k=+K,l=+L,r=+R,w=+W,mask=BigInt("0x"+H)
 const bit=x=>(mask>>BigInt(x))&1n
 const [p,q]=k===4?[15n,22n]:[11n,14n]
 ok(l===end[k]+1&&r>=l&&mask<(1n<<BigInt(l)),'gap or overflow')
 ok(seq(l).filter(bit).length===w && (2n*BigInt(w))**q<3n**q*BigInt(l)**p,'size')
 let covered=mask
 for(let d=1;d*(k-1)<=r;d++)for(let a=0;a+(k-1)*d<=r;a++){
   const path=seq(k).map(i=>bit(a+i*d))
   ok(!path.every(Boolean),'non-free mask')
   if(path.slice(1).every(Boolean))covered|=1n<<BigInt(a)
   if(path.slice(0,-1).every(Boolean))covered|=1n<<BigInt(a+(k-1)*d)
 }
 ok(covered+1n===(1n<<BigInt(r+1)),'failed to cover')
 end[k]=r;num++
}
ok(num===47&&end[4]>=14&&end[5]>=179,'band endpoints')
console.log('Masks accepted',num,end)
// Independently test the explicit witness table in the paper.
const g=JSON.parse(v),all=new Set(g)
const xs=[0,1,2,3,4,5,7,11,13,14,15,20,23,28,29,30,32,36,38,39,40,41,42,43,44]
const ds=[6,8,8,7,2,7,5,5,3,-2,1,-1,1,-3,2,-6,-5,-5,-7,-2,-7,-8,-8,-6,-9]
for(const list of [xs,ds])for(const t of [list.slice(0,13),list.slice(13)])ok(paper.includes('&'+t.join('&')),'paper witness list')
ok(seq(45).filter(x=>!all.has(x)).join()===xs.join(),'omissions')
for(const [i,x] of xs.entries())ok(ds[i]!==0&&[1,2,3,4].every(j=>all.has(x+j*ds[i])),'incorrect step')
for(let d=1;d<45;d++)for(const x of g)ok([1,2,3,4].some(j=>!all.has((x+j*d)%45)),'cyclic failure')
console.log('Signed table and cycle test accepted')
// Source checks using the exact lab presets and the submitted beta table.
const presets=[["k3_d4",3,9,"0,1,3,4"],["k3_d13",3,19,"0,1,3,12,14,15"],["k3_d19",3,27,"0,1,3,4,9,10,12,13"],["k3_d27a",3,28,"0,1,3,4,9,10,12,13"],["k3_d27b",3,28,"0000010001100010000010100101"],["k3_d28",3,29,"0,1,3,4,9,10,12,13"],["k3_d39",3,52,"0,1,3,7,8,10,18,32,37,38,41,43"],["k3_d52",3,65,"0,3,11,12,16,23,27,28,36,39,41,47,57,63"],["k4_d27",4,35,"11101101010010100000101000100110000"],["k5_d7",5,25,"1110110101111011110001001"]]
for(const [name,k,p,s] of presets){
 const A=new Set(s.includes(',')?s.split(',').map(Number):seq(p).filter(j=>s[j]==='1'))
 let d=1
 while(d<=p&&![...A].some(x=>seq(k).every(i=>A.has((x+i*d)%p))))d++
 console.log(name,'period',p,'weight',A.size,'first step',d)
}
const ranges=[[1,2,2,3],[3,3,1,2],[4,8,4,9],[9,9,2,5],[10,10,4,11],[11,11,1,3],[12,12,56,177],[13,18,6,19],[19,26,8,27],[27,27,2,7],[28,28,8,29],[29,36,10,37],[37,38,10,39],[39,51,3,13],[52,64,14,65],[65,68,14,69],[69,84,1,5]]
const b=[]
for(const [l,r,p,q] of ranges)for(let j=l;j<=r;j++)b[j]=[p,q]
const ratios=[]
for(let i=1;i<=42;i++)ratios.push(ratio(b[i*2][0]*b[i][1],b[i*2][1]*b[i][0]))
ok(ratios.slice(25).join()==='189/260,49/65,203/260,259/325,259/325,259/325,259/325,259/345,259/345,37/50,37/50,39/50,39/50,13/15,13/15,13/15,13/15','Atlas CSV drift')
console.log('Doubling arithmetic',ratios.slice(25))
// Enumerate triples by the greatest newly added point, with an independent on/off branch.
let best=0,profiles=new Map(),maxima=0
function walk(x,mask,size){
 if(x===24){
  if(size>best){best=size;maxima=0}
  if(size===best)maxima++
  let left=mask&4095
  profiles.set(left,Math.max(profiles.get(left)||0,size))
  return
 }
 walk(x+1,mask,size)
 for(let d=1;2*d<=x;d++)if((mask&(1<<(x-d)))&&(mask&(1<<(x-2*d))))return
 walk(x+1,mask|(1<<x),size+1)
}
walk(0,0,0)
let count={}
for(const [s,n] of profiles)if(seq(12).filter(x=>s&(1<<x)).length===6)count[n]=(count[n]||0)+1
ok(best===10&&count[8]===16&&count[9]===9&&!count[10],'left halves')
console.log('r3(24)',best,'optima',maxima,'best achievable from each size-six left half',count)
const a=Math.log(2),t=Math.log(69),u=Math.sqrt(2*t/a)
console.log('N=69',u,'nearest scaled loss',a*(3-u)**2/3*Math.sqrt(t),'other choice',a*(4-u)**2/4*Math.sqrt(t))
for(let j of [1,2,4]){
 const x=j*Math.exp(-0.3*(Math.sqrt(1+Math.log(j))-1))
 console.log('Countermodel',j,Math.floor(x),Math.ceil(x))
}
ok(9536*2475>952*24749&&9536*21>8*24749&&9536*20165<7776*24749,'interval fractions')
console.log('PASS. This review checks arithmetic and finite certificates. It does not compile Lean or TeX.')
