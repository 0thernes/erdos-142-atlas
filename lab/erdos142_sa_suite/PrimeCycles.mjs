// SPDX-License-Identifier: MIT OR Apache-2.0
// Alexander Stephen Donahue | Exact round-three Sherali-Adams certificates.
// Run with node PrimeCycles.mjs. All arithmetic is exact; no solver imports.
// For M=mass, a and b are the common singleton and pair numerators.
// Dual rows are [positive weight, atom flag (0 = lifted edge 012), P, Q].
const certificates = [
{"p":5,"a":2,"m":5,"W":{"M":10,"a":4,"b":1},"dual":[[3,0,[0],[3,4]],[1,0,[],[0,3,4]]]},
{"p":7,"a":3,"m":7,"W":{"M":14,"a":6,"b":2,"t3":1},"dual":[[1,1,[0,3],[1,2]],[6,0,[],[3,4,5]],[13,0,[3],[4,5]]]},
{"p":11,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[2,0,[0,5,7],[]],[4,0,[],[3,4,10]],[8,0,[],[3,4,5]],[45,0,[0],[9,10]]]},
{"p":13,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[2,0,[],[3,4,7]],[30,0,[0],[11,12]],[1,0,[0,6,8],[]],[6,0,[0,5,6],[]],[6,0,[],[3,10,11]]]},
{"p":17,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[4,0,[1,5,6],[]],[4,0,[0],[4,10]],[11,0,[0],[15,16]],[4,0,[],[4,12,14]],[2,0,[0,3,7],[]]]},
{"p":19,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[2,0,[0],[6,16]],[3,0,[],[6,8,9]],[13,0,[0],[17,18]],[1,0,[0,9,13],[]],[1,0,[4,11,14],[]],[1,0,[],[3,13,15]],[5,0,[0,3,7],[]]]},
{"p":23,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[16,0,[0],[4,18]],[192,0,[5,11,19],[]],[14,0,[0,3,10],[]],[24,0,[3,15,17],[]],[40,0,[],[4,17,18]],[743,0,[0],[21,22]],[216,0,[],[3,7,10]],[4,0,[],[4,5,11]],[216,0,[0],[4,10]]]},
{"p":29,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[4,0,[],[9,13,14]],[12,0,[0],[4,8]],[5,0,[1],[13,18]],[4,0,[0,20,22],[]],[4,0,[],[7,10,15]],[2,0,[1,10,14],[]],[2,0,[],[5,21,22]],[2,0,[0,14,20],[]],[6,0,[0,11,16],[]],[4,0,[1,10,17],[]],[4,0,[0,3,12],[]],[4,0,[0],[4,24]],[4,0,[],[6,14,24]],[37,0,[0],[27,28]],[2,0,[],[7,9,10]],[2,0,[1],[6,25]]]},
{"p":31,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[10,0,[0,21,22],[]],[14,0,[0,8,11],[]],[2,0,[],[7,10,17]],[2,0,[0,11,15],[]],[2,0,[0,20,25],[]],[6,0,[0,17,22],[]],[2,0,[],[9,13,19]],[2,0,[0,3,8],[]],[4,0,[],[6,14,24]],[5,0,[1],[13,20]],[6,0,[1],[6,27]],[26,0,[0],[4,8]],[10,0,[],[4,13,19]],[4,0,[],[5,24,27]],[2,0,[],[5,16,23]],[53,0,[0],[29,30]]]},
{"p":37,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[18,0,[],[7,10,17]],[18,0,[],[10,23,28]],[18,0,[1,12,13],[]],[18,0,[0,20,26],[]],[16,0,[],[5,11,16]],[16,0,[5,11,16],[]],[18,0,[0],[4,8]],[147,0,[0],[35,36]],[18,0,[0],[4,32]],[12,0,[0],[9,23]],[18,0,[10,23,28],[]]]},
{"p":41,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[1,0,[1],[10,33]],[14,0,[0],[4,8]],[4,0,[],[4,26,30]],[4,0,[0,15,22],[]],[6,0,[],[6,18,32]],[2,0,[1,7,31],[]],[4,0,[0,28,30],[]],[2,0,[],[4,26,33]],[3,0,[0],[17,24]],[27,0,[0],[39,40]],[2,0,[0,3,15],[]],[4,0,[6,18,32],[]]]},
{"p":43,"a":282,"m":739,"W":{"M":1478,"a":564,"b":175,"t3":68,"t4":46,"t5":38,"t9":30,"t6":44,"t7":26,"t10":38,"q133":37,"q136":13,"q137":13,"q138":23,"q140":19,"q141":21,"q142":21,"q143":7,"q144":13,"q145":17,"q146":7,"q147":22,"q153":9,"q154":13,"q155":25,"q156":13,"q157":7,"q159":19,"q161":13,"q162":7,"q163":19,"q164":3,"q165":14,"q167":9,"q168":19,"q170":16,"q185":9,"q192":15,"q197":9,"q203":17,"q204":13,"q212":9,"q252":13,"q265":13,"q294":1},"dual":[[238,0,[0,8,33],[]],[60,0,[],[4,12,17]],[1828,0,[0],[4,8]],[717,0,[0,23,30],[]],[164,0,[1],[10,35]],[424,0,[],[7,21,31]],[60,0,[],[3,7,31]],[55,0,[0,30],[4]],[30,0,[0],[7,14]],[3310,0,[0],[41,42]],[424,0,[0,29,30],[]],[238,0,[],[7,29,34]],[60,0,[0,10,26],[]],[107,0,[],[10,24,29]],[345,0,[0,15,17],[]],[212,0,[0,23,39],[]],[238,0,[],[8,20,34]],[238,0,[0,3,17],[]],[424,0,[],[8,17,20]],[120,0,[0,15,39],[]],[498,0,[0],[5,24]]]},
{"p":47,"a":8,"m":21,"W":{"M":21,"a":8,"b":2},"dual":[[2,0,[0,32,36],[]],[4,0,[0,6,32],[]],[2,0,[],[5,31,38]],[4,0,[0],[4,8]],[2,0,[],[3,8,34]],[2,0,[0],[7,14]],[9,0,[0],[45,46]]]},
{"p":53,"a":5756,"m":15059,"W":{"M":30118,"a":11512,"b":3584,"t3":1412,"t4":964,"t5":706,"t11":738,"t6":738,"t7":674,"t12":706,"t8":896,"q163":894,"q166":518,"q167":148,"q168":534,"q169":154,"q170":136,"q171":184,"q172":353,"q173":204,"q174":346,"q175":214,"q176":136,"q178":170,"q179":522,"q180":170,"q181":332,"q182":170,"q183":346,"q184":536,"q189":156,"q191":492,"q193":6,"q194":104,"q195":184,"q197":204,"q198":374,"q199":492,"q200":130,"q201":156,"q202":72,"q203":504,"q205":328,"q207":30,"q208":378,"q210":474,"q226":214,"q227":374,"q229":202,"q235":184,"q237":364,"q245":234,"q273":170,"q287":332,"q312":170,"q388":328,"q449":369,"q454":364},"dual":[[128,0,[],[6,14,21]],[6631,0,[0],[51,52]],[128,0,[],[7,23,43]],[400,0,[0],[5,10]],[584,0,[],[7,19,23]],[108,0,[],[8,37,38]],[128,0,[0,36,40],[]],[344,0,[],[6,16,48]],[584,0,[0,26,36],[]],[568,0,[],[8,22,33]],[128,0,[0,3,16],[]],[1498,0,[0,19,28],[]],[702,0,[1],[7,48]],[216,0,[],[9,22,25]],[202,0,[0,19],[4]],[2548,0,[0],[4,8]],[108,0,[1,18,26],[]],[546,0,[1],[24,31]],[108,0,[0,3,19],[]],[1364,0,[0,3,20],[]],[216,0,[0,3,7],[]],[802,0,[],[4,33,38]],[16,0,[1],[11,44]]]}
];
function check(b,s){if(!b)throw Error(s)}
function primes(max){let a=[];for(let p=5;p<=max;p++){let ok=true;for(let d=2;d*d<=p;d++)if(p%d===0)ok=false;if(ok)a.push(p)}return a}
function verify({p,a,m,W,dual}){
  check(p>=5&&p<=100&&Object.values(W).every(t=>Number.isSafeInteger(t)&&t>=0&&t<1000000),'data');
  check(W.M>0&&W.a*m===W.M*a,'objective');
  const inv=Array(p).fill(0);
  for(let i=1;i<p;i++)for(let j=1;j<p;j++)if((i*j)%p===1)inv[i]=j;
  check(inv.slice(1).every(t=>t),'field');
  const cache=new Map(),used=new Set();
  function label(S){
    const U=[...new Set(S)].sort((x,y)=>x-y);
    if(U.length<=2)return ['M','a','b'][U.length];
    // Cache on a translation-normalized tuple. The initial 1 encodes length.
    let code=1;for(let t of U)code=code*p+(t-U[0]);
    if(cache.has(code))return cache.get(code);
    for(let b of U)for(let x of U)if(b!==x&&U.includes((2*b-x+p)%p)){
      cache.set(code,'AP');return 'AP'
    }
    // The ordered images (0,1) of two chosen sites specify a unique affine map.
    let best=Infinity;
    for(let x of U)for(let y of U)if(x!==y){
      const d=inv[(y-x+p)%p];
      const J=U.map(t=>((t-x+p)*d)%p).sort((i,j)=>i-j);
      const val=U.length===3?J[2]:p*J[2]+J[3];
      if(val<best)best=val;
    }
    const k=(U.length===3?'t':'q')+best;cache.set(code,k);used.add(k);return k
  }
  function expand(P,Q,atom,emit,c=1){
    if(Q.length){const [q,...tail]=Q;expand(P,tail,atom,emit,c);expand([...P,q],tail,atom,emit,-c);return}
    emit(label(P),c*(atom?1:2));
    if(!atom)for(let e=0;e<=2;e++)emit(label([...P,e]),-c)
  }
  function residual(D){
    const r={};
    for(let [w,type,P,Q] of D){
      const S=P.concat(Q);
      check((type===0||type===1)&&S.length===3+type&&S.every(t=>Number.isInteger(t)&&t>=0&&t<p)&&
        S.length===new Set(S).size&&w>0&&Number.isSafeInteger(w)&&w<=10000000,'malformed dual');
      expand(P,Q,type,(k,c)=>{if(k!=='AP')r[k]=(r[k]??0)+w*c})
    }
    return Object.fromEntries(Object.entries(r).filter(([k,v])=>v!==0))
  }
  const r=residual(dual);
  const valid=v=>v.M>0&&v.a<0&&v.M*m===-v.a*a&&Object.entries(v).every(([k,c])=>k==='M'||c<=0);
  check(valid(r),'upper bound '+p+' '+JSON.stringify(r));
  for(let i=0;i<dual.length;i++){
    const alt=dual.map(row=>row.slice());alt[i][0]++;
    check(JSON.stringify(residual(alt))!==JSON.stringify(r),'mutation '+p+' '+i)
  }
  let minAtom=Infinity,minLift=Infinity,lifts=0,atoms=0;
  function distribution(U,atom){
    let f=[];
    for(let mask=0;mask<1<<U.length;mask++){
      let S=U.filter((v,i)=>mask&(1<<i));
      let v=W[label(S)]??0;
      if(!atom){v*=2;for(let e of [0,1,2])v-=W[label(S.concat(e))]??0}
      f.push(v)
    }
    for(let s=1;s<f.length;s*=2)for(let m=0;m<f.length;m++)if(!(m&s))f[m]-=f[m|s];
    check(Math.min(...f)>=0,'negative '+[p,U,atom]);
    if(atom){minAtom=Math.min(minAtom,...f);atoms+=f.length;check(f.reduce((a,b)=>a+b,0)===W.M,'mass')}
    else{minLift=Math.min(minLift,...f);lifts+=f.length}
  }
  for(let x=0;x<p;x++)for(let y=x+1;y<p;y++)for(let z=y+1;z<p;z++)distribution([x,y,z],false);
  // Every four-set maps to one containing 0 and 1.
  for(let u=2;u<p;u++)for(let v=u+1;v<p;v++)distribution([0,1,u,v],true);
  check(Object.keys(W).every(k=>['M','a','b'].includes(k)||used.has(k)),'unmapped coefficient');
  check(lifts===8*p*(p-1)*(p-2)/6&&atoms===16*(p-2)*(p-3)/2,'coverage');
  for(let [w,t,P,Q] of dual){
    let s=0;expand(P,Q,t,(k,c)=>{s+=c*(W[k]??0)});check(s===0,'loose dual row')
  }
  return {p,density:a+'/'+m,dual:dual.length,lifts,atoms,minAtom,minLift,residual:r};
}
check(certificates.map(x=>x.p).join()===primes(53).join(),'missing prime');
for(let C of certificates)console.log(verify(C));
console.log('PASS. Every prime from 5 to 53. Each single-weight mutation changed the coefficient vector.');
