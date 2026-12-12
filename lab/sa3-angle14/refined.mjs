#!/usr/bin/env node
// SPDX-License-Identifier: MIT OR Apache-2.0
// Exact certificate for the interval 3-AP Sherali–Adams relaxation, round 3.
// Run with Node.js: node refined.mjs
// Adapted from the collaborative SA3Ratio7.mjs affine-arrangement checker.
// No LP solver, network access, packages, randomness, or floating-point tests.
//
// Affine reduction. Normalize the lifted edge E to (0,1,2). For a multiplier
// on three distinct sites U, the lift uses only triples U and U_i,U_j,e,
// and quadruples U plus e. Their moment types are determined by vanishing
// tests on these triples, together with U_i=e. Include U_i=U_j as tests
// required to be false. They need no rows in the enumerated systems.
// Every attainable zero pattern has a representative here. Take any
// basis of its vanishing equations and
// complete the coefficient rows to rank 3 with coordinate rows. Assign these
// added coordinates B,B^2,B^3 (matching coordinate indices), B=524288.
// A test not forced on the resulting affine flat has a nonzero augmented
// determinant polynomial. Each of its coefficients is at most
// 4! * 9^3 * 18 = 314928 in absolute value. A nonzero such polynomial cannot
// vanish at B (divide out powers of X and reduce modulo B). Thus specialization
// adds no false equalities. The edge and U are scaled by the same determinant.
//
// A four-site atom needs only U and one external e; the same enumeration
// covers it by extending that e to a rational progression. Lower orders follow
// by marginalization. For fewer than four sites one can restrict from Q.

function check(ok, why) {
  if (!ok) throw new Error(why)
}

const types = [
  'unit','a','b','c','c2','c3','c7','c6','c34','c27',
  'd200','d210','d120','d110','d220','d101','d020','d011','d002','d100','d010','d001','d000',
  'q132','q215','q243','q216','q124','q126','q318','only2'
]
const weights = [
  49500,19040,5948,1236,2376,1408,1936,1172,1172,1140,
  872,968,364,364,1320,672,88,88,968,364,88,88,88,
  88,88,572,568,808,1024,212,212
]
const zero = -1   // AP-containing moment
function tri(x,y,z) {
  if (x > y) [x,y] = [y,x]
  if (y > z) [y,z] = [z,y]
  if (x > y) [x,y] = [y,x]
  if (x === y || y === z) return 2
  const p = y-x, q = z-y
  if (p === q) return zero
  if (p === 2n*q || q === 2n*p) return 4
  if (p === 3n*q || q === 3n*p) return 5
  if (p === 7n*q || q === 7n*p) return 6
  if (p === 6n*q || q === 6n*p) return 7
  if (3n*p === 4n*q || 3n*q === 4n*p) return 8
  if (2n*p === 7n*q || 2n*q === 7n*p) return 9
  return 3
}

// All seven exceptional gap vectors have at least two special faces.
// The labelled equations on two such faces determine the other points
// uniquely from their common pair. Thus membership in the exceptions
// is already decided by the plane tests, without extra planes.
function quad(faces,sites) {
  if (faces.includes(zero)) return zero
  const i = faces.filter(k => k === 4).length
  const j = faces.filter(k => k === 5).length
  if (i===1 && faces.filter(k=>k!==3).length===1) return types.indexOf('only2')
  const [a,b,c,d] = sites.sort((x,y)=>x<y?-1:x>y?1:0)
  const p = b-a < d-c ? b-a : d-c
  const q = c-b
  const r = b-a < d-c ? d-c : b-a
  if (q===3n*p && r===2n*p) return types.indexOf('q132')
  if (p===2n*q && r===5n*q) return types.indexOf('q215')
  if (q===2n*p && 2n*r===3n*p) return types.indexOf('q243')
  if (p===2n*q && r===6n*q) return types.indexOf('q216')
  if (q===2n*p && r===4n*p) return types.indexOf('q124')
  if (q===2n*p && r===6n*p) return types.indexOf('q126')
  if (p===3n*q && r===8n*q) return types.indexOf('q318')
  const id = types.indexOf('d'+i+j+faces.filter(k => k === 6).length)
  check(id >= 0, 'Unexpected quadruple shape '+i+','+j)
  return id
}

// Masks 0 through 7 index subsets of ordered U, with the first site in bit 0.
// For each e we include the eight products x_e x_S, S contained in U.
// Labels refer to moment types, NOT to their numerical values.
function pattern(E,[x,y,z]) {
  const h = tri(x,y,z)
  const base = [0,1,1,2,1,2,2,h]
  const extensions = E.map(e => {
    const i = tri(x,y,e), j = tri(x,z,e), k = tri(y,z,e)
    const last = x===e || y===e || z===e ? h : quad([h,i,j,k],[x,y,z,e])
    return [1, x===e?1:2, y===e?1:2, i, z===e?1:2, j, k, last]
  })
  return [base,...extensions]
}

// Boolean Möbius transform. Output entry P is the moment with positives P
// and negatives the complement of P in the support.
function atoms(v) {
  for (let bit=1; bit<v.length; bit*=2)
    for (let p=0; p<v.length; ++p)
      if (!(p & bit)) v[p] -= v[p | bit]
  return v
}
function lifts([b,x,y,z], values) {
  const f = i => i === zero ? 0 : values[i]
  return atoms(b.map((s,j) => 2*f(s)-f(x[j])-f(y[j])-f(z[j])))
}

function planes() {
  const triples = [[0,1,2]]
  for (const e of [3,4,5]) triples.push([0,1,e],[0,2,e],[1,2,e])
  const rows = new Map()
  for (const [i,j,k] of triples)
    for (const [s,t] of [[1n,1n],[1n,2n],[1n,3n],[1n,7n],[1n,6n],[3n,4n],[2n,7n]])
      for (const [u,v,w] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]]) {
        const c = [0n,0n,0n,0n,0n,0n]
        c[u]=s; c[v]=t; c[w]=-s-t
        const row = [c[0],c[1],c[2],-c[4]-2n*c[5]]
        rows.set(row.join(','), row)
      }
  const A = [...rows.values()]
  for (const i of [0,1,2])
    for (const h of [0n,1n,2n,524288n**BigInt(i+1)]) {
      const row = [0n,0n,0n,h]
      row[i]=1n
      A.push(row)
    }
  check(A.length === 402,'Plane count')
  return A
}
function det(a,b,c,d,e,f,g,h,i) {
  return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
}
function enumerate() {
  const A = planes(), counts = [0,0,0,0]
  const cases = new Map()
  for (let i=0; i<A.length; ++i)
    for (let j=0; j<i; ++j)
      for (let k=0; k<j; ++k) {
        const [a,b,c,r]=A[i], [d,e,f,s]=A[j], [g,h,l,t]=A[k]
        const m=det(a,b,c,d,e,f,g,h,l)
        if (m === 0n) continue
        const x=det(r,b,c,s,e,f,t,h,l)
        const y=det(a,r,c,d,s,f,g,t,l)
        const z=det(a,b,r,d,e,s,g,h,t)
        if (x===y || x===z || y===z) continue
        const E=[0n,m,2n*m], U=[x,y,z]
        const overlap=U.filter(q => E.includes(q)).length
        counts[overlap]++
        const p=pattern(E,U)
        cases.set(p.join('/'), [p,overlap])
      }

  check(counts.join()==='5965672,539523,23214,174','System count')
  console.log('Independent systems with distinct multiplier sites by overlap',counts)
  return cases
}
function primal() {
  const cases = enumerate()
  const mins = Array.from({length:4}, () => Array(8).fill(Infinity))
  let atomMin = Infinity
  for (const [p,overlap] of cases.values()) {
    const slack = lifts(p,weights)
    for (let j=0;j<8;++j) {
      check(slack[j]>=0,'Negative lift '+p+' at '+j)
      mins[overlap][j]=Math.min(mins[overlap][j],slack[j])
    }
    for (const ext of p.slice(1)) {
      if (ext.includes(1,1)) continue  // e in U
      const v = p[0].concat(ext).map(i => i===zero ? 0 : weights[i])
      const av = atoms(v)
      check(Math.min(...av)>=0,'Negative atom '+p)
      check(av.reduce((a,b)=>a+b,0)===weights[0],'Atom sum')
      atomMin=Math.min(atomMin,...av)
    }
  }
  check(cases.size===240098 && atomMin===0,'Pattern count or atom minimum')
  check(mins.flat().join()==='0,1732,1732,1936,1732,1936,1936,0,5068,0,0,0,0,0,0,0,10716,2604,2604,0,2604,0,0,0,20448,7144,7144,0,7144,0,0,0','Lift minima')
  console.log('Distinct moment patterns', cases.size)
  console.log('Least four-site atom numerator',atomMin)
  console.log('Least lifted numerators by overlap and mask', mins)
}


// The finite upper certificate is conditional on symmetry. Allow an independent
// unknown per primitive gap vector, identifying reversal. Erase only moments
// containing an AP. The twelve indicated triple shapes must have a common
// value. The three residual quadruples must obey q546 + q5418 = 2*q153,
// where the strings encode gaps (5,4,6), (5,4,18) and (1,5,3). The combination
// is then exactly 952*unit - 2475*a. This does not imply an unconditional
// upper bound for the interval problem.
//
// Each entry is [weight, lifted edge, positives, negatives].
const dualRows = [
  [112,[2,8,14],[14],[0,7]],
  [8,[3,15,27],[],[0,5,9]],
  [1109,[2,3,4],[2],[0,1]],
  [306,[0,4,8],[0],[1,2]],
  [2,[5,7,9],[5],[0,6]],
  [92,[0,5,10],[],[1,7,8]],
  [122,[6,7,8],[0,2,8],[]],
  [16,[3,6,9],[0,1,9],[]],
  [8,[3,6,9],[0,4,9],[]],
  [96,[0,6,12],[0,4],[3]],
  [244,[2,7,12],[],[0,3,9]],
  [10,[6,9,12],[],[0,3,4]],
  [122,[2,5,8],[0,6,8],[]],
  [244,[3,6,9],[0,2,9],[]],
  [112,[0,7,14],[0],[3,6]],
  [122,[1,5,9],[],[0,6,8]],
  [106,[6,9,12],[0,8,9],[]],
  [168,[0,9,18],[0],[7,14]],
  [92,[0,5,10],[1,7,8],[]]
]

function gcd(a,b) {
  return b === 0 ? a : gcd(b,a%b)
}

function affineKey(sites) {
  const A = [...new Set(sites)].sort((a,b)=>a-b)
  if (A.length < 3) return ['unit','a','b'][A.length]
  for (const u of A) for (const v of A) {
    if (u < v && A.includes(2*v-u)) return null
  }
  const gaps = A.slice(1).map((x,i)=>x-A[i])
  const g = gaps.reduce(gcd)
  const v = gaps.map(x=>x/g)
  if (v[0] > v[v.length-1]) v.reverse()
  return (v.length === 2 ? 't' : 'q') + v.join(',')
}

function dual() {
  const total = new Map()
  function add(sites, coefficient) {
    const key = affineKey(sites)
    if (key !== null) total.set(key, (total.get(key)||0) + coefficient)
  }
  for (const [weight,E,P,Q] of dualRows) {
    const U = P.concat(Q)
    check(weight>0 && Number.isInteger(weight),'Weight')
    check(E.length===3 && E[0]<E[1] && E[0]+E[2]===2*E[1],'Edge')
    check(U.length===3 && new Set(U).size===3,'Multiplier')
    check([...E,...U].every(x=>Number.isInteger(x) && x>=0 && x<=27),'Support')
    const p = pattern(E.map(BigInt),U.map(BigInt))
    check(lifts(p,weights)[(1<<P.length)-1]===0,'Row is not tight')
    function expand(sites,i,w) {
      if (i===Q.length) {
        add(sites,2*w)
        for (const e of E) add(sites.concat(e),-w)
      } else {
        expand(sites,i+1,w)
        expand(sites.concat(Q[i]),i+1,-w)
      }
    }
    expand(P,0,weight)
  }
  const expected = {
    a:-2475, unit:952, 't5,7':112, 't2,3':-24, 't2,9':-8,
    't5,22':-8, 't4,5':-16, 'q5,4,6':8, 'q5,4,18':8, 't2,5':-120,
    't1,5':-252, 't1,8':-10, 'q1,5,3':-16, 't3,11':112,
    't3,5':-122, 't5,9':168, 't7,11':168
  }
  for (const [k,v] of total) check(v===(expected[k]||0),'Residual '+k)
  for (const [k,v] of Object.entries(expected)) check(total.get(k)===v,'Missing '+k)
  check(Object.entries(expected).filter(([k])=>k[0]==='t')
    .reduce((sum,[,v])=>sum+v,0)===0,'Residual triples fail to cancel')
  check(Object.keys(expected).filter(k=>k[0]==='t').length===12, 'Triple count')
  console.log('19 tight rows, full affine residual', expected)
}
dual()
primal()
console.log('PASS | unrestricted SA3/N >= 952/2475; restricted optimum 952/2475 for N >= 28')
