// Verify all ordered torus midpoint triples in a finite three-dimensional grid.
// No floating-point logarithms. The interval widths include the series tail.
// Run with node adaptive.mjs. The common potential shift cancels.
const B = 10n ** 18n;
function logRange(n, d) {
  if (!(n >= d && d > 0)) throw Error('log argument below one');
  // At 1 <= y <= 2 use log y = 2 sum t^(2j+1)/(2j+1), t=(y-1)/(y+1).
  // 24 terms. Remaining tail <= 2*(1/3)^49/(49*(1-1/9)) < 1/B.
  function reduced(p, q) {
    const a = BigInt(p-q), b = BigInt(p+q);
    let x = a, y = b, lo = 0n;
    for (let j = 1n; j < 49n; j += 2n) {
      lo += 2n * B * x / (j*y);
      x *= a*a;
      y *= b*b;
    }
    return [lo, lo+25n];
  }
  let k = 0n;
  while (n > 2*d) { d *= 2; k++; }
  const [l,h] = reduced(n,d), [l2,h2] = reduced(2,1);
  return [l+k*l2, h+k*h2];
}

function checkGrid(W, den) {
  // P = 1/den. All coordinates are integer numerators with denominator W.
  const a = W/4, half = W/2, three = 3*a;
  const fold = x => x >= half ? x-half : x;
  const [jl,jh] = logRange(den,1);
  const index = (u,t,w) => (u*W+t)*W+w;
  const points = [], grid = new Array(W**3);
  for (let w=0; w<three; w++) for (let t=0; t<W; t++) for (let u=0; u<W; u++) {
    const v = w<a ? fold(t) : t, z = fold(u);
    // T3, gamma=2/5, beta=1/8. Compare by cross multiplication.
    if (w<a) {
      if (v < w-W/8 || v >= w+W/8) continue;
      if (v>=a && z>=a) continue;
    } else {
      if (v>=three || v<w-3*W/8) continue;
      if (v>=a && (u>=half || 5*u < 5*v-2*W)) continue;
    }
    if (v<a && (z>=a || 10*z>=10*v+W)) continue;
    const s = Math.abs(w-a), x = Math.max(0,a-v);
    if (s*den<W || (x>0 && s*x*den<W*W)) continue;
    const [l,h] = logRange(s*den,W-x);
    const q = 2*(w*w+v*v+z*z) - (x>0 ? 10*W*W : 0);
    const alpha = BigInt(100*den*s*W), beta = BigInt(200*den*w*W);
    const lo = BigInt(q)*B + alpha*l - beta*jh;
    const hi = BigInt(q)*B + alpha*h - beta*jl;
    // Check Adaptive.lean's dyadic alternative on the identical grid.
    let n=0;
    while (2**(n+2)<den) n++;
    let sum=den*s;
    for (let j=0;j<=n;j++) sum+=Math.max(0,den*s-2**j*(W-x));
    const val = BigInt(q) + 64n*BigInt(W)*BigInt(sum-2*(n+2)*den*w)
      + BigInt(10+128*(n+2)*den)*BigInt(W*W);
    if (val<0n || val>BigInt(13+192*(n+2)*den)*BigInt(W*W)) throw Error('height');
    const p = {u,t,w,v,s,x,q,lo,hi,val};
    grid[index(u,t,w)] = p;
    points.push(p);
  }
  let triples=0, symbolic=0, cross=0, outerWrap=0, innerWrap=0;
  for (const y of points) for (const p of points) {
    const r = grid[index((2*y.u-p.u+W)%W,(2*y.t-p.t+W)%W,(2*y.w-p.w+W)%W)];
    if (!r) continue;
    triples++;
    const dw = p.w+r.w-2*y.w;
    if (dw===W) throw Error('forbidden outer wrap');
    if (dw===-W) outerWrap++;
    if ((p.w<a)!==(r.w<a)) cross++;
    if (p.w>=a && y.w>=a && r.w>=a && p.v+r.v-2*y.v===-W) innerWrap++;
    const cost = (p.u-r.u)**2+(p.t-r.t)**2+(p.w-r.w)**2;
    if (p.val+r.val-2n*y.val<BigInt(cost)) throw Error('dyadic potential');
    if (p.lo+r.lo-2n*y.hi >= B*BigInt(cost)) continue;
    // A Jensen equality can give exactly zero slack. Check common log
    // arguments and both linear coefficients symbolically before accepting.
    const sameLog = a => a.s*(W-y.x)===y.s*(W-a.x);
    if (dw===0 && p.s+r.s===2*y.s && sameLog(p) && sameLog(r)
        && p.q+r.q-2*y.q>=cost) { symbolic++; continue; }
    throw Error('law failed or unresolved at ' + [W,den,p.u,p.t,p.w,y.u,y.t,y.w]);
  }
  if (!triples || !points.length) throw Error('empty test');
  return {W, den, points:points.length, triples, symbolic, cross, outerWrap, innerWrap};
}
for (const args of [[16,64],[24,128],[32,256]]) console.log(JSON.stringify(checkGrid(...args)));
