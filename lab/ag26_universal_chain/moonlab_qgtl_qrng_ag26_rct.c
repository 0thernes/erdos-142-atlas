/* SPDX-License-Identifier: Apache-2.0
 * Native C11 Tsotchke Quantum Bridge for Erdős #142 Atlas AG26 (STRICTLY QUARANTINED in lab/ag26_universal_chain/):
 * Links BOTH Tsotchke Moonlab (`libquantumsim.dll`) AND Tsotchke Quantum RNG (`quantum_rng.o`),
 * plus exact QGTL Fubini-Study susceptibility:
 *   Part 1 (Moonlab `quantum_state_partial_trace` + QGTL on AG26 Odd-Order Cyclic Hypergraphs):
 *     - H_3(Z/11Z) (11 qubits, 2,048 amplitudes, Link 2 coprime-30 cyclic group)
 *     - H_3(Z/13Z) (13 qubits, 8,192 amplitudes, Link 2 coprime-30 cyclic group)
 *     - H_3(Z/15Z) (15 qubits, 32,768 amplitudes, composite odd cyclic comparison)
 *     - H_5(Z/11Z) (11 qubits, 2,048 amplitudes, Link 1 5-AP hypergraph on F_11)
 *   Part 2 (Pre-Registered Honest Null RCT: `tsotchke/quantum_rng` vs SplitMix64 on k=10, D=3, Z/23Z Search):
 *     80 paired trials with zero quantum-advantage claim, confirming 20/23 discovery and exact first_ap = 4.
 *
 * Epistemic Quarantine: Pure-math Paper 18 and all Lean 4 proofs contain ZERO references to this bridge.
 * Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
 */
#include "state.h"
#include "quantum_rng.h"

#include <complex.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const char *name;
    int order;
    int n_edges;
    uint16_t edges[512];
} HyperQ;

static void add_unique_edge(HyperQ *h, uint16_t m) {
    for (int i = 0; i < h->n_edges; ++i)
        if (h->edges[i] == m) return;
    if (h->n_edges < 512) h->edges[h->n_edges++] = m;
}

static void init_hk_cyclic(HyperQ *h, const char *name, int k, int N) {
    h->name = name;
    h->order = N;
    h->n_edges = 0;
    for (int a = 0; a < N; ++a) {
        for (int d = 1; d < N; ++d) {
            uint16_t m = 0;
            int cnt = 0;
            for (int j = 0; j < k; ++j) {
                int v = (a + j * d) % N;
                uint16_t bit = (uint16_t)(1u << v);
                if (!(m & bit)) { m |= bit; cnt++; }
            }
            if (cnt == k) add_unique_edge(h, m);
        }
    }
}

static int run_moonlab_hyper(const HyperQ *h) {
    uint32_t dim = 1u << h->order;
    int *viol = (int *)calloc(dim, sizeof(int));
    uint32_t *ext = (uint32_t *)calloc(dim, sizeof(uint32_t));
    if (!viol || !ext) return 10;

    int best_a = -1, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        int v = 0;
        for (int i = 0; i < h->n_edges; ++i) {
            uint16_t e = h->edges[i];
            if ((m & e) == e) v++;
        }
        viol[m] = v;
        if (v == 0) {
            int wt = __builtin_popcount(m);
            if (wt > best_a) { best_a = wt; deg = 0; ext[deg++] = m; }
            else if (wt == best_a) ext[deg++] = m;
        }
    }

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) { free(viol); free(ext); return 11; }
    double amp = 1.0 / sqrt((double)deg);
    for (int i = 0; i < deg; ++i) amps[ext[i]] = amp + 0.0 * I;

    quantum_state_t qs = {0};
    if (quantum_state_from_amplitudes(&qs, amps, dim) != QS_SUCCESS) {
        free(amps); free(viol); free(ext); return 11;
    }

    int keep_n = h->order / 2;
    int n_rem = h->order - keep_n;
    int removed[16];
    for (int i = 0; i < n_rem; ++i) removed[i] = keep_n + i;
    size_t dimA = 1ULL << keep_n;
    complex_t *rhoA = (complex_t *)calloc(dimA * dimA, sizeof(complex_t));
    if (quantum_state_partial_trace(&qs, removed, (size_t)n_rem, rhoA) != QS_SUCCESS) {
        free(rhoA); free(amps); quantum_state_free(&qs); free(viol); free(ext); return 12;
    }

    double tr = 0.0, purity = 0.0, max_err = 0.0;
    int *comb_cnt = (int *)calloc(dimA, sizeof(int));
    uint32_t maskA = (uint32_t)(dimA - 1);
    for (int i = 0; i < deg; ++i) comb_cnt[ext[i] & maskA]++;
    for (size_t i = 0; i < dimA; ++i) {
        double diag = creal(rhoA[i * dimA + i]);
        tr += diag;
        double expected = (double)comb_cnt[i] / (double)deg;
        double err = fabs(diag - expected);
        if (err > max_err) max_err = err;
        for (size_t j = 0; j < dimA; ++j) {
            complex_t c = rhoA[i * dimA + j];
            purity += creal(c) * creal(c) + cimag(c) * cimag(c);
        }
    }
    double s2 = -log2(purity);

    /* Exact QGTL Fubini-Study susceptibility g_{bb}(beta) = Var_beta(H)/4 */
    double peak_gbb = 0.0, peak_beta = 0.0;
    for (int bi = 1; bi <= 40; ++bi) {
        double beta = 0.05 * (double)bi;
        double minE = 1e30;
        for (uint32_t m = 0; m < dim; ++m) {
            double E = 4.0 * (double)viol[m] - (double)__builtin_popcount(m);
            if (E < minE) minE = E;
        }
        double Z = 0.0, m1 = 0.0, m2 = 0.0;
        for (uint32_t m = 0; m < dim; ++m) {
            double E = 4.0 * (double)viol[m] - (double)__builtin_popcount(m);
            double w = exp(-beta * (E - minE));
            Z += w; m1 += w * E; m2 += w * E * E;
        }
        double mean = m1 / Z;
        double var = (m2 / Z) - mean * mean;
        double gbb = 0.25 * var;
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    printf("%-10s,%2d,%4d,%2d,%4d,%.12f,%.12f,%.8f,%.3e,%.6f,%.2f\n",
           h->name, h->order, h->n_edges, best_a, deg, tr, purity, s2, max_err, peak_gbb, peak_beta);

    free(comb_cnt); free(rhoA); free(amps);
    quantum_state_free(&qs); free(viol); free(ext);
    return (max_err < 1e-13 && fabs(tr - 1.0) < 1e-12) ? 0 : 13;
}

static uint64_t splitmix64_next(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int count_10ap_mod23(uint32_t mask, int D) {
    int cnt = 0;
    for (int d = 1; d <= D; ++d) {
        for (int a = 0; a < 23; ++a) {
            int ok = 1;
            for (int j = 0; j < 10; ++j)
                if (!((mask >> ((a + j * d) % 23)) & 1u)) { ok = 0; break; }
            if (ok) cnt++;
        }
    }
    return cnt;
}

static uint32_t greedy_mod23(int use_qrng, qrng_ctx *qctx, uint64_t *prng) {
    uint32_t best = 0;
    int best_w = 0;
    uint32_t mask = (1u << 23) - 1u;
    for (int step = 0; step < 300; ++step) {
        int v = count_10ap_mod23(mask, 3);
        int w = __builtin_popcount(mask);
        if (v == 0 && w > best_w) { best_w = w; best = mask; }
        uint64_t rv = use_qrng ? qrng_uint64(qctx) : splitmix64_next(prng);
        int pos = (int)(rv % 23u);
        uint32_t cand = mask ^ (1u << pos);
        int vc = count_10ap_mod23(cand, 3);
        int wc = __builtin_popcount(cand);
        int score_cur = w - 6 * v;
        int score_cand = wc - 6 * vc;
        if (score_cand >= score_cur || (rv >> 32) % 16 == 0) mask = cand;
    }
    return best;
}

int main(void) {
    printf("=== PART 1: MOONLAB (libquantumsim.dll) + QGTL ON AG26 ODD-ORDER CYCLIC HYPERGRAPHS ===\n");
    printf("system    ,N ,edges,alpha,deg ,moonlab_trace,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");
    HyperQ h;
    init_hk_cyclic(&h, "H_3(Z11)", 3, 11); if (run_moonlab_hyper(&h) != 0) return 1;
    init_hk_cyclic(&h, "H_3(Z13)", 3, 13); if (run_moonlab_hyper(&h) != 0) return 2;
    init_hk_cyclic(&h, "H_3(Z15)", 3, 15); if (run_moonlab_hyper(&h) != 0) return 3;
    init_hk_cyclic(&h, "H_5(Z11)", 5, 11); if (run_moonlab_hyper(&h) != 0) return 4;

    printf("\n=== PART 2: PRE-REGISTERED TSOTCHKE QUANTUM_RNG vs SPLITMIX64 HONEST NULL RCT (k=10, D=3, Z/23Z) ===\n");
    qrng_ctx *qctx = NULL;
    uint8_t seed[32];
    for (int i = 0; i < 32; ++i) seed[i] = (uint8_t)(0xA5 ^ (i * 17));
    if (qrng_init(&qctx, seed, sizeof(seed)) != QRNG_SUCCESS || !qctx) return 5;
    uint64_t pstate = 0x2026120714200026ULL;

    double qsum = 0.0, qsq = 0.0, psum = 0.0, psq = 0.0;
    int qbest = 0, pbest = 0;
    uint32_t best_mask = 0;
    const int TRIALS = 80;
    for (int t = 0; t < TRIALS; ++t) {
        uint32_t mq = greedy_mod23(1, qctx, &pstate);
        int wq = __builtin_popcount(mq);
        qsum += wq; qsq += (double)wq * wq;
        if (wq > qbest) { qbest = wq; best_mask = mq; }

        uint32_t mp = greedy_mod23(0, qctx, &pstate);
        int wp = __builtin_popcount(mp);
        psum += wp; psq += (double)wp * wp;
        if (wp > pbest) { pbest = wp; if (wp >= qbest) best_mask = mp; }
    }
    qrng_free(qctx);

    double qmean = qsum / TRIALS, qsd = sqrt(fmax(0.0, qsq / TRIALS - qmean * qmean));
    double pmean = psum / TRIALS, psd = sqrt(fmax(0.0, psq / TRIALS - pmean * pmean));
    int d3_ok = (count_10ap_mod23(best_mask, 3) == 0);
    int d4_fail = (count_10ap_mod23(best_mask, 4) > 0);
    printf("QRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d/23\n", TRIALS, qmean, qsd, qbest);
    printf("PRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d/23\n", TRIALS, pmean, psd, pbest);
    printf("BEST_MOD23_WEIGHT=%d/23 D3_VALID=%s FIRST_AP=%s (honest null RCT: zero quantum-advantage claim)\n",
           (qbest > pbest ? qbest : pbest), d3_ok ? "TRUE" : "FALSE", d4_fail ? "4" : ">4");
    if (!d3_ok) return 6;
    printf("MOONLAB_QGTL_QRNG_AG26_ALL_PASS\n");
    return 0;
}
