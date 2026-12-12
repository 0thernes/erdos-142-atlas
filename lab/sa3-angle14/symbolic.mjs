#!/usr/bin/env node
// SPDX-License-Identifier: MIT OR Apache-2.0
// Independent exact checker for a degree-four 3-AP SA witness.
// Usage: node symbolic.mjs. No solver, dependencies, random choices, or
// large-base specialization. Every coefficient and slack is an exact integer.
//
// Normalize an edge to sites 3,4,5 at 0,1,2. Sites 0,1,2 are a multiplier
// triple X of distinct unknown rational positions. The necessary tests are
// equality of X_i with an edge site and gap ratios 1,2,3,7,6,4/3,7/2 on
// X and on (X_i,X_j,e). These 399 affine planes suffice even for the seven
// four-site exceptions. In increasing order the normalized shapes are
//   0,1,4,6    forced by 0,1,4 (1:3) and 0,4,6 (2:1)
//   0,2,3,8    forced by 0,2,3 (2:1) and 0,2,8 (1:3)
//   0,2,6,9    forced by 0,2,6 (1:2) and 0,6,9 (2:1).
//   0,2,3,9    forced by 0,2,3 (2:1) and 0,3,9 (1:2)
//   0,1,3,7    forced by 0,1,3 (1:2) and 0,1,7 (1:6)
//   0,1,3,9    forced by 0,1,3 (1:2) and 0,3,9 (1:2)
//   0,3,4,12   forced by 0,3,4 (3:1) and 0,4,12 (1:2)
// These tests include every labeling and reversal. A true exception forces
// two independent ratios, so is retained on the entire affine flat.
//
// To cover each realizable equality pattern, take a basis of its true plane
// equations and complete their normals to rank three with coordinate rows.
// Give each completion row its own formal variable. A test is true in the
// original pattern iff it holds identically in this parametrization: all
// true equations follow from the basis (the system is consistent), and the
// original point lies on the flat. Equality between distinct X sites cannot
// be forced. Conversely an accidental extra equality is avoided generically
// because a finite union of proper affine subspaces cannot cover Q^d.
//
// Cramer's rule is used without division. Positions are represented by a
// common nonzero determinant times the affine function, coefficientwise.
// Every real row has normals bounded by 9 and RHS bounded by 18. Constant
// numerators and scaled edge coordinates are bounded by 6*18*9*9 = 8748,
// parameter coefficients by 2*9*9 = 162. All arithmetic is thus safely
// below 2^53. Lexicographic order of coefficient vectors is only used to
// test exact shapes up to reversal, which are invariant under affine maps.
//
// Every local four-site atom occurs as X plus one edge site by extending
// that site to an arbitrary rational 3-AP. Every lower lift or atom is a
// marginal (pad with fresh sites in Q, then sum both Boolean choices).
// Restriction gives the same witness on each integer interval.

function requireTrue(test, message) {
  if (!test) throw new Error(message)
}

const singleton = 19040
const small = [49500, singleton, 5948]
// A tag identifies a ratio x:y or its reciprocal.
const ratios = [[1,1,1],[2,1,2],[3,1,3],[7,1,7],[6,1,6],[4,3,34],[7,2,27]]
const triple = {0:1236, 1:0, 2:2376, 3:1408, 7:1936, 6:1172, 34:1172, 27:1140}
// 100*i+10*j+k counts the faces of ratios 2,3,7. The single 2 case
// also depends on whether any face has one of the three newer tags.
const quadruple = {200:872,210:968,120:364,110:364,220:1320,101:672,2:968,100:364}
const overrides = [null,88,88,572,568,808,1024,212]
const roles = [0,1,2]
const edge = [3,4,5]

// Coefficient form A.X = b. The last three positions are fixed at 0,1,2.
function arrangement() {
  const rows = new Map()
  for (const i of roles) for (let j=i+1; j<3; ++j) for (let k=j+1; k<6; ++k) {
    const S = [i,j,k]
    for (const [x,y] of ratios) for (const a of S) for (const b of S) {
      if (a === b) continue
      const c = i+j+k-a-b
      const v = [0,0,0,0,0,0]
      v[a] = x+y
      v[b] = -x
      v[c] = -y
      const row = [v[0], v[1], v[2], -v[4]-2*v[5]]
      rows.set(row.join(','),row)
    }
  }
  const A = [...rows.values()]
  for (const i of roles) for (const t of [0,1,2]) {
    const v = [0,0,0,t]
    v[i] = 1
    A.push(v)
  }
  requireTrue(A.length === 399, 'incorrect test count')
  for (const i of roles) {
    const v = [0,0,0,0]
    v[i] = 1 // formal coordinate, distinct indeterminate per added row
    A.push(v)
  }
  return A
}

// Each p in pts is one coefficient of the six scaled affine functions.
// Lexicographic sorting is valid because positive integer scaling preserves
// that order. Equalities are always checked on ALL coefficients.
function classify(pts) {
  function compare(i,j) {
    for (const p of pts) if (p[i] !== p[j]) return p[i]-p[j]
    return 0
  }
  if (!compare(0,1) || !compare(0,2) || !compare(1,2)) return null
  function ratio(i,j,k) {
    if (!compare(i,k) || !compare(j,k)) return 9 // repeated site
    const [a,b,c] = [i,j,k].sort(compare)
    for (const [x,y,tag] of ratios) {
      if (pts.every(p => y*(p[b]-p[a]) === x*(p[c]-p[b])) ||
          pts.every(p => y*(p[c]-p[b]) === x*(p[b]-p[a]))) return tag
    }
    return 0
  }
  function exception(e) {
    const [a,b,c,d] = [0,1,2,e].sort(compare)
    function shape(x,y,z) {
      return pts.every(p =>
        x*(p[c]-p[b]) === y*(p[b]-p[a]) &&
        x*(p[d]-p[c]) === z*(p[b]-p[a]))
    }
    if (shape(1,3,2) || shape(2,3,1)) return 1
    if (shape(2,1,5) || shape(5,1,2)) return 2
    if (shape(2,4,3) || shape(3,4,2)) return 3
    if (shape(2,1,6) || shape(6,1,2)) return 4
    if (shape(1,2,4) || shape(4,2,1)) return 5
    if (shape(1,2,6) || shape(6,2,1)) return 6
    if (shape(3,1,8) || shape(8,1,3)) return 7
    return 0
  }
  const bins = [ratio(0,1,2)]
  for (const e of edge) {
    const site = roles.find(i => compare(i,e) === 0) ?? e
    bins.push(site, ratio(0,1,e), ratio(0,2,e), ratio(1,2,e),
              site===e ? exception(e) : 0)
  }
  return bins
}

function enumerate() {
  const A = arrangement()
  const profiles = new Map()
  const overlaps = [0,0,0,0]
  const ranks = [0,0,0,0]
  for (let i=0; i<A.length; ++i) for (let j=0; j<i; ++j) for (let k=0; k<j; ++k) {
    const [a,b,c,h]=A[i], [e,f,g,u]=A[j], [r,s,t,v]=A[k]
    const co1=[f*t-g*s, g*r-e*t, e*s-f*r]
    const co2=[s*c-t*b, t*a-r*c, r*b-s*a]
    const co3=[b*g-c*f, c*e-a*g, a*f-b*e]
    const det=a*co1[0]+b*co1[1]+c*co1[2]
    if (det===0) continue
    const base=roles.map(z => h*co1[z]+u*co2[z]+v*co3[z])
    const pts=[[...base,0,det,2*det]]
    if (i>=399) pts.push([...co1,0,0,0])
    if (j>=399) pts.push([...co2,0,0,0])
    if (k>=399) pts.push([...co3,0,0,0])
    const bins=classify(pts)
    if (!bins) continue
    ranks[4-pts.length]++
    overlaps[roles.filter(t => bins[1+5*t]<3).length]++
    profiles.set(bins.join(','),bins)
  }
  return {profiles, overlaps, ranks}
}

function verify() {
  const {profiles, overlaps, ranks} = enumerate()
  let atomCount=0, rowCount=0, minAtom=Infinity, minRow=Infinity
  const exceptions=Array(8).fill(0)
  for (const bins of profiles.values()) {
    const faces = new Map([['012',bins[0]]])
    const sites = [], special = new Map()
    for (const t of roles) {
      const [e,a,b,c,q]=bins.slice(1+5*t,6+5*t)
      sites.push(e)
      if (e<3) continue
      faces.set('01'+e,a)
      faces.set('02'+e,b)
      faces.set('12'+e,c)
      special.set(e,q)
      exceptions[q]++
    }
    function moment(s) {
      const S = [...new Set(s)].sort()
      if (S.length <= 2) return small[S.length]
      if (S.length === 3) return triple[faces.get(S.join(''))]
      const labels = S.map(j => faces.get(S.filter(i=>i!==j).join('')))
      if (labels.includes(1)) return 0
      const q = special.get(S[3])
      if (q) return overrides[q]
      const id = labels.reduce((sum,g) => sum+({2:100,3:10,7:1}[g] ?? 0),0)
      if (id===100 && labels.filter(g=>g!==0).length===1) return 212
      return quadruple[id] ?? 88
    }
    // Recursive inclusion-exclusion, deduplicating each monomial only at
    // the leaf. Overlaps with positive and negative literals are included.
    function mass(P,Q) {
      if (Q.length===0) return moment(P)
      const [q,...rest]=Q
      return mass(P,rest)-mass([...P,q],rest)
    }
    for (let t=0; t<8; ++t) {
      const P=roles.filter(j=>t&(1<<j)), Q=roles.filter(j=>!(t&(1<<j)))
      let row=2*mass(P,Q)
      for (const e of sites) {
        const v=mass([...P,e],Q), w=mass(P,[...Q,e])
        minAtom=Math.min(minAtom,v,w)
        atomCount+=2
        requireTrue(v>=0 && w>=0, 'atom failure: '+bins+' mask '+t)
        row-=v
      }
      minRow=Math.min(minRow,row)
      rowCount++
      requireTrue(row>=0, 'lift failure: '+bins+' mask '+t+' slack '+row)
    }
  }
  return {ranks, overlaps, profiles:profiles.size, exceptions,
          atomCount, rowCount, minAtom, minRow}
}
const result=verify()
requireTrue(2475*singleton === 952*small[0], 'incorrect density')
requireTrue(result.profiles === 240098 && result.rowCount === 1920784, 'profile count')
requireTrue(result.overlaps.join() === '5965672,539523,23214,174', 'overlap counts')
requireTrue(result.ranks.join() === '1,828,180432,6347322', 'rank counts')
requireTrue(result.minAtom === 0 && result.minRow === 0 && result.atomCount === 11524704, 'minima or atom count')
console.log(result)
console.log('PASS | SA3 interval lower bound 952/2475')
