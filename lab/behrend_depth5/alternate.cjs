// SPDX-License-Identifier: Apache-2.0
// Usage: node alternate.cjs profile.txt
// Second implementation of the K=5 inequalities, written after reading
// verify.py. This checks the growth rate. The logarithms are separate.
// Use BigInt for the arithmetic and Number only for small array indices.
'use strict';

const { readFileSync } = require('node:fs');
const assert = require('node:assert/strict');
const N = 98304;
const H = BigInt(4 * N);
const D = 1000000n;
const S = 10n ** 15n;
const P = 5603029833n;
const R = 10n ** 10n;
const cuts = [
  [-238015n, 1446816n], [-238297n, 1447348n], [-239234n, 1450021n],
  [-237238n, 1451892n], [-206626n, 1369039n], [-125007n, 1165520n],
];
const min = (a, b) => a <= b ? a : b;
const max = (a, b) => a >= b ? a : b;
const abs = a => a < 0n ? -a : a;

// b is a list of vertex heights times S. Keep independent traces at 1/4.
// A free scalar replaces the upper branch only in the low-row formula.
function density(b, free) {
  function ends(i) {
    if (i < 0) return [0n, 0n];
    if (i < N) return [b[i], b[i + 1]];
    if (free !== null) return [free, free];
    return [b[i + 1], b[i + 2]];
  }
  const sums = [0n];
  for (let i = 0; i < 3 * N; ++i) {
    const [a, c] = ends(i);
    sums.push(sums[i] + a + c);
  }
  // Return 2 H S den^2 times the integral to x/(H den).
  function primitive(x, den = D) {
    if (x <= 0n) return 0n;
    assert(x <= BigInt(3 * N) * den);
    const i = Number(x / den);
    const r = x % den;
    const whole = sums[i] * den * den;
    if (!r) return whole;
    const [a, c] = ends(i);
    return whole + r * (a * (2n * den - r) + c * r);
  }
  // Bound essential oscillation by directly enumerating both traces
  // of every affine cell intersecting the open interval (u,v)/(H D).
  // This uses local extrema, in place of cumulative total variation.
  function range(u, v) {
    let lo = null, hi = 0n;
    const first = u >= 0n ? u / D : (u - D + 1n) / D;
    for (let j = first; j * D < v; ++j) {
      for (const y of ends(Number(j))) {
        hi = max(hi, y);
        lo = lo === null ? y : min(lo, y);
      }
    }
    return hi - lo;
  }
  return { mass: sums[3 * N], primitive, range };
}

function lift(b, free, [c, k]) {
  const out = [];
  const quarter = D * BigInt(N);
  for (const high of [false, true]) {
    const { mass, primitive, range } = density(b, high ? null : free);
    let x = H * c + (high ? 0n : k * BigInt(N));
    let previous = null;
    for (let i = 0; i < (high ? 2 * N : N); ++i, x += k) {
      let osc = range(x, x + k);
      if (!high) osc = 2n * (osc + range(x - quarter, x + k - quarter));
      // The two average slopes on either side of a point can differ
      // by at most k*osc/(D*S). On a cell of width 1/H, the chord
      // excess is thus at most k*osc/(4*H*D*S).
      function lower(t) {
        const value = high
          ? D * D * mass - primitive(t)
          : 2n * (primitive(t) - primitive(t - quarter));
        const numerator = 2n * value - D * k * osc;
        assert(numerator > 0n);
        return numerator / (4n * H * D * D);
      }
      const left = lower(x);
      out.push(previous === null ? left : min(left, previous));
      previous = lower(x + k);
    }
    out.push(previous);
  }
  assert(out.length === b.length && out.every(x => x > 0n));
  return out;
}

function notch(b) {
  const { primitive } = density(b, 0n);
  const [c, k] = cuts[5];
  assert(c === -125007n && k === 1165520n);
  const beta = 166373n, tau = 62063n;
  assert(4n * beta === 4n * c + k && 8n * tau === 8n * beta + k - 2n * D);
  // On [0,1/8], g is a convex combination of tau and beta-k*w
  // in units 1/D. Both heights are in [0,1/4]. Where phi is positive,
  // (g-phi)(1+8w) = (1-8w)/4. Use one uniform mesh across the kink.
  const m = 262144n, T = 16n * m;
  const floorArea = (x, den) => primitive(x * H, den) / (den * den);
  let sum = 0n;
  for (let u = 1n; u < T / 8n; u += 2n) {
    // w = u/T, with u odd. Subtract one unit to cover the upper
    // rounding of the integral to phi. Negative phi maps to zero.
    const g = (T - 8n * u) * ((beta - tau) * T - k * u)
      + tau * T * (T + 8n * u);
    const phi = (beta - D / 4n) * T + k * u;
    sum += floorArea(g, T * (T + 8n * u) * D) - floorArea(phi, D * T) - 1n;
  }
  assert(sum > 0n);
  let sup = 0n, lip = 0n;
  for (let i = 0; i <= N; ++i) {
    sup = max(sup, b[i]);
    if (i > 0) lip = max(lip, H * abs(b[i] - b[i - 1]));
  }
  // Write J(t) for the primitive of the low branch in scaled units.
  // With s=k/D the explicit formula gives |g'| <= 16d+s < 4 and
  // |g''| <= 256d+32s < 70, where d=max|beta/D - tau/D - s*w|.
  const d = max(abs(beta - tau), abs(beta - tau - k / 8n));
  assert(16n * d + k < 4n * D && 256n * d + 32n * k < 70n * D && k < 2n * D);
  // In J(phi), split off b[0]*max(0,beta/D+s*w-1/4). The remainder
  // has Lipschitz derivative with constant <= lip*s^2, even at the kink.
  // Thus the smooth difference has derivative Lipschitz constant <= L.
  // Over length 1/8 the midpoint error is <= L * delta^2/192, where
  // delta=1/(8m). Only one panel can straddle the hinge, whose separate
  // error is at most b[0]*s*delta^2/8 <= b[0]*delta^2/4.
  const L = 20n * lip + 70n * sup;
  const loss = (L + 48n * b[0]) / (192n * (8n * m) ** 2n) + 1n;
  return { midpoint: sum / (16n * m * H), loss };
}

function check(profile) {
  assert(profile.length === 3 * N + 2 && profile.every(x => x > 0n && x < 10n * S));
  for (const [c, k] of cuts) {
    assert(k > 0n && 4n * c + k >= 0n && 4n * c + k <= D && 2n * c + k <= D);
  }
  const main = lift(profile, S, cuts[0]);
  let slack = null;
  for (let i = 0; i < profile.length; ++i) {
    const t = R * main[i] - P * profile[i];
    assert(t >= 0n, 'Main inequality failed at vertex ' + i);
    slack = slack === null ? t : min(slack, t);
  }
  let z = profile, prev;
  for (let j = 1; j <= 5; ++j) {
    prev = z;
    const exponent = BigInt(j - 1);
    z = lift(z, S * P ** exponent / R ** exponent, cuts[j]);
  }
  const base = density(z, null).mass / (2n * H);
  const { midpoint, loss } = notch(prev);
  const side = base + midpoint - loss - (P ** 6n * S / R ** 6n + 1n);
  assert(side > 0n, 'Side inequality failed');
  console.log('Minimum main slack numerator over 10^25:', String(slack));
  console.log('Base, notch midpoint, error allowance, side slack (10^-15 units):',
    String(base), String(midpoint), String(loss), String(side));
  console.log('PASS K=5, lambda = ' + P + '/' + R);
}

assert(process.argv.length === 3, 'Usage: node alternate.cjs profile.txt');
const input = readFileSync(process.argv[2], 'ascii').trim().split(/\s+/);
assert(input.every(s => /^[0-9]+$/.test(s)), 'Expected nonnegative decimal integers');
check(input.map(BigInt));
