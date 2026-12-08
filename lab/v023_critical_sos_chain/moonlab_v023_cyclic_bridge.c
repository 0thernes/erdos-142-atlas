/* SPDX-License-Identifier: Apache-2.0
 * Native C11 Tsotchke Quantum Bridge for Erdős #142 Atlas v0.23.0 (STRICTLY QUARANTINED in lab/v023_critical_sos_chain/):
 * Links BOTH Tsotchke Moonlab (`libquantumsim.dll`) AND Tsotchke Quantum RNG (`quantum_rng.o`),
 * plus exact QGTL Fubini-Study susceptibility:
 *   Part 1 (11-, 13-, and 17-Qubit Moonlab + QGTL on Cyclic 3-AP Hypergraphs H_3(Z/pZ), p in {11, 13, 17}):
 *     Up to 2^17 = 131,072 quantum amplitudes! Prepares the exact uniform superposition over all
 *     maximum 3-AP-free subsets of Z/pZ (r_3(Z/11Z)=4, r_3(Z/13Z)=4, r_3(Z/17Z)=5) inside the
 *     floor-tightness regime of Link 2, computes exact bipartite reduced density matrix via Moonlab
 *     `quantum_state_partial_trace`, verifies trace=1 and marginal accuracy < 1e-14, computes purity
 *     and Renyi-2 entanglement entropy S_2, and evaluates QGTL Fubini-Study susceptibility peak g_{beta,beta}.
 *   Part 2 (Pre-Registered `tsotchke/quantum_rng` vs SplitMix64 Honest Null RCT on Z/23Z and [49]):
 *     Zero quantum-advantage hype: paired randomized greedy trials on the exact Link 2 (p=23, r_3=6)
 *     and Link 4 (N=49, r_3=16) domains, verifying 3-AP-freeness of the best sets found.
 *
 * EPISTEMIC HYGIENE: Strictly isolated inside lab/v023_critical_sos_chain/; NEVER cited or claimed
 * in pure-math Paper 13 (`papers/journal/paper13-critical-sos-and-exact-frontiers/`).
 */
#include "state.h"
#include "quantum_rng.h"

#include <complex.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int has_3ap_mod_u32(int p, uint32_t mask) {
    int elems[24], ne = 0;
    for (int x = 0; x < p; ++x)
        if ((mask >> x) & 1u) elems[ne++] = x;
    for (int i = 0; i < ne; ++i) {
        int a = elems[i];
        for (int j = 0; j < ne; ++j) {
            if (i == j) continue;
            int b = elems[j];
            int c = (2 * b + p - a) % p;
            if (c != a && c != b && ((mask >> c) & 1u)) return 1;
        }
    }
    return 0;
}

static int run_moonlab_cyclic_p(int p, int expected_r3) {
    uint32_t dim = 1u << p;
    /* Enumerate all non-trivial cyclic 3-AP triples {a, a+d, a+2d} mod p */
    uint32_t edges[512];
    int n_edges = 0;
    for (int a = 0; a < p; ++a) {
        for (int d = 1; d <= (p - 1) / 2; ++d) {
            int b = (a + d) % p;
            int c = (a + 2 * d) % p;
            uint32_t em = (1u << a) | (1u << b) | (1u << c);
            int dup = 0;
            for (int i = 0; i < n_edges; ++i) if (edges[i] == em) { dup = 1; break; }
            if (!dup) edges[n_edges++] = em;
        }
    }

    int *viol = (int *)calloc(dim, sizeof(int));
    uint32_t *ext = (uint32_t *)calloc(dim, sizeof(uint32_t));
    if (!viol || !ext) return 10;

    int best_a = -1, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        int v = 0;
        for (int i = 0; i < n_edges; ++i)
            if ((m & edges[i]) == edges[i]) ++v;
        viol[m] = v;
        if (v == 0) {
            int pc = __builtin_popcount(m);
            if (pc > best_a) { best_a = pc; deg = 0; ext[deg++] = m; }
            else if (pc == best_a) { ext[deg++] = m; }
        }
    }
    if (best_a != expected_r3) return 11;

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) return 12;
    double amp = 1.0 / sqrt((double)deg);
    for (int i = 0; i < deg; ++i) amps[ext[i]] = amp;

    quantum_state_t st = {0};
    if (quantum_state_from_amplitudes(&st, amps, dim) != QS_SUCCESS) return 13;

    int keep = p / 2;
    int rem_n = p - keep;
    int removed[16];
    for (int i = 0; i < rem_n; ++i) removed[i] = keep + i;

    uint32_t rdim = 1u << keep;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) return 14;
    if (quantum_state_partial_trace(&st, removed, rem_n, rho) != QS_SUCCESS) return 15;

    uint32_t lmask = rdim - 1;
    int *lcnt = (int *)calloc(rdim, sizeof(int));
    for (int i = 0; i < deg; ++i) lcnt[ext[i] & lmask]++;

    double tr = 0.0, purity = 0.0, max_err = 0.0;
    for (uint32_t i = 0; i < rdim; ++i) {
        double diag = creal(rho[(size_t)i * rdim + i]);
        tr += diag;
        double err = fabs(diag - (double)lcnt[i] / (double)deg);
        if (err > max_err) max_err = err;
        for (uint32_t j = 0; j < rdim; ++j) {
            complex_t val = rho[(size_t)i * rdim + j];
            purity += creal(val) * creal(val) + cimag(val) * cimag(val);
        }
    }
    double s2 = -log(purity) / log(2.0);

    double peak_gbb = 0.0, peak_beta = 0.05;
    for (int step = 1; step <= 40; ++step) {
        double beta = 0.05 * step;
        double z = 0.0, e1 = 0.0, e2 = 0.0;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = (double)viol[m];
            double w = exp(-beta * e);
            z += w; e1 += w * e; e2 += w * e * e;
        }
        double mean = e1 / z;
        double var = e2 / z - mean * mean;
        double gbb = 0.25 * var;
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    printf("H_3(Z/%2dZ),%2d,%3d,%2d,%4d,%.12f,%.12f,%.8f,%.3e,%.6f,%.2f\n",
           p, p, n_edges, best_a, deg, tr, purity, s2, max_err, peak_gbb, peak_beta);

    quantum_state_free(&st);
    free(lcnt); free(rho); free(amps); free(ext); free(viol);
    return (fabs(tr - 1.0) < 1e-12 && max_err < 1e-14) ? 0 : 16;
}

static uint64_t sm64_state = 0x20261207ULL;
static uint64_t sm64_next(void) {
    uint64_t z = (sm64_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int greedy_z23(int use_qrng, qrng_ctx *qrng, uint32_t *out_mask) {
    int perm[23];
    for (int i = 0; i < 23; ++i) perm[i] = i;
    for (int i = 22; i > 0; --i) {
        uint64_t r = use_qrng ? qrng_uint64(qrng) : sm64_next();
        int j = (int)(r % (uint64_t)(i + 1));
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    uint32_t mask = 0;
    int sz = 0;
    for (int k = 0; k < 23; ++k) {
        uint32_t cand = mask | (1u << perm[k]);
        if (!has_3ap_mod_u32(23, cand)) { mask = cand; sz++; }
    }
    if (out_mask) *out_mask = mask;
    return sz;
}

static int has_3ap_int49(const uint8_t s[49]) {
    for (int a = 0; a < 49; ++a) if (s[a])
        for (int c = a + 2; c < 49; c += 2) if (s[c])
            if (s[(a + c) / 2]) return 1;
    return 0;
}

static int greedy_int49(int use_qrng, qrng_ctx *qrng, uint8_t out_s[49]) {
    int perm[49];
    for (int i = 0; i < 49; ++i) perm[i] = i;
    for (int i = 48; i > 0; --i) {
        uint64_t r = use_qrng ? qrng_uint64(qrng) : sm64_next();
        int j = (int)(r % (uint64_t)(i + 1));
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    uint8_t s[49] = {0};
    int sz = 0;
    for (int k = 0; k < 49; ++k) {
        int x = perm[k];
        s[x] = 1;
        if (has_3ap_int49(s)) s[x] = 0;
        else sz++;
    }
    if (out_s) memcpy(out_s, s, 49);
    return sz;
}

int main(void) {
    printf("=== PART 1: MOONLAB (libquantumsim.dll) + QGTL ON CYCLIC H_3(Z/pZ) (UP TO 17 QUBITS / 131,072 AMPS) ===\n");
    printf("system    ,N ,edges,r3,deg ,moonlab_trace,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");
    if (run_moonlab_cyclic_p(11, 4) != 0) return 1;
    if (run_moonlab_cyclic_p(13, 4) != 0) return 2;
    if (run_moonlab_cyclic_p(17, 5) != 0) return 3;

    printf("\n=== PART 2: PRE-REGISTERED TSOTCHKE QUANTUM_RNG vs SPLITMIX64 HONEST NULL RCT (Z/23Z & [49]) ===\n");
    qrng_ctx *qrng = NULL;
    if (qrng_init(&qrng, NULL, 0) != QRNG_SUCCESS) { fprintf(stderr, "qrng init failed\n"); return 4; }
    const int T = 200;
    double q23 = 0, p23 = 0, q49 = 0, p49 = 0;
    int q23_best = 0, p23_best = 0, q49_best = 0, p49_best = 0;
    uint32_t best23_mask = 0;
    uint8_t best49[49] = {0}, cur49[49];
    for (int t = 0; t < T; ++t) {
        uint32_t m = 0;
        int vq = greedy_z23(1, qrng, &m); q23 += vq;
        if (vq > q23_best) { q23_best = vq; if (vq >= p23_best) best23_mask = m; }
        int vp = greedy_z23(0, NULL, &m); p23 += vp;
        if (vp > p23_best) { p23_best = vp; if (vp >= q23_best) best23_mask = m; }

        int wq = greedy_int49(1, qrng, cur49); q49 += wq;
        if (wq > q49_best) { q49_best = wq; if (wq >= p49_best) memcpy(best49, cur49, 49); }
        int wp = greedy_int49(0, NULL, cur49); p49 += wp;
        if (wp > p49_best) { p49_best = wp; if (wp >= q49_best) memcpy(best49, cur49, 49); }
    }
    qrng_free(qrng);
    int ok23 = !has_3ap_mod_u32(23, best23_mask);
    int ok49 = !has_3ap_int49(best49);
    printf("Z/23Z (T=%d): QRNG mean=%.3f best=%d | PRNG mean=%.3f best=%d | best_3ap_free=%s\n",
           T, q23 / T, q23_best, p23 / T, p23_best, ok23 ? "TRUE" : "FALSE");
    printf("[49]  (T=%d): QRNG mean=%.3f best=%d | PRNG mean=%.3f best=%d | best_3ap_free=%s\n",
           T, q49 / T, q49_best, p49 / T, p49_best, ok49 ? "TRUE" : "FALSE");
    printf("HONEST_NULL_RCT: zero quantum-advantage claim; quarantined from pure-math Paper 13\n");
    if (!ok23 || !ok49) return 5;
    printf("MOONLAB_QGTL_QRNG_V023_ALL_PASS\n");
    return 0;
}
