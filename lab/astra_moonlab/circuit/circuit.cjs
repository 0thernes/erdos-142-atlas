// One layer of alternating cost and mixer gates for finite 3-AP avoidance.
const fs = require("node:fs");
const path = require("node:path");

async function main() {
  const [bundle, nText, gammaText, betaText, mode] = process.argv.slice(2);
  const n = Number(nText), gamma = Number(gammaText), beta = Number(betaText);
  const loadMoonlab = require(path.join(bundle, "moonlab.js"));
  const module = await loadMoonlab({wasmBinary: fs.readFileSync(path.join(bundle, "moonlab.wasm"))});
  const state = module._malloc(256);
  if (!state) throw Error("state allocation failed");
  module.HEAPU8.fill(0, state, state + 256);
  if (module._quantum_state_init(state, n) !== 0) {
    module._free(state);
    throw Error("state initialization failed");
  }
  const counts = {};
  function apply(name, ...args) {
    if (module["_gate_" + name](state, ...args) !== 0) throw Error("gate failed: " + name);
    counts[name] = (counts[name] || 0) + 1;
  }
  function parityPhase(wires, angle) {
    const target = wires[wires.length - 1];
    const controls = wires.slice(0, -1);
    for (const bit of controls) apply("cnot", bit, target);
    apply("phase", target, angle);
    for (const bit of controls.reverse()) apply("cnot", bit, target);
  }
  try {
    for (let q = 0; q < n; q++) apply("hadamard", q);
    for (let q = 0; q < n; q++) apply("phase", q, -gamma);
    for (let d = 1; 2 * d < n; d++) {
      for (let a = 0; a + 2 * d < n; a++) {
        if (mode === "omit-first" && d === 1 && a === 0) continue;
        const triple = [a, a + d, a + 2 * d];
        // 4xyz = x+y+z - (x xor y) - (x xor z) - (y xor z) + (x xor y xor z).
        for (let mask = 1; mask < 8; mask++) {
          const wires = triple.filter((_, bit) => mask & (1 << bit));
          parityPhase(wires, (wires.length === 2 ? -1 : 1) * gamma / 2);
        }
      }
    }
    for (let q = 0; q < n; q++) apply("rx", q, 2 * beta);
    const header = new Uint32Array(module.HEAPU8.buffer, state, 3);
    if (header[0] !== n || header[1] !== 2 ** n) throw Error("unexpected WASM state layout");
    const amplitudeBuffer = new Float64Array(module.HEAPU8.buffer, header[2], 2 * header[1]);
    console.log(JSON.stringify({counts, amplitudes: Array.from(amplitudeBuffer)}));
  } finally {
    module._quantum_state_free(state);
    module._free(state);
  }
}
main().catch(err => { console.error(err); process.exitCode = 1; });
