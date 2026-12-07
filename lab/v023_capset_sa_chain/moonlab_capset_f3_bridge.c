/* SPDX-License-Identifier: Apache-2.0
 * Native C11 Tsotchke Quantum Bridge for Erdős #142 Atlas v0.23.0
 * (STRICTLY QUARANTINED in lab/v023_capset_sa_chain/ and Paper 6 only — ZERO citations in pure-math Papers 1-5/7-15):
 * Links BOTH Tsotchke Moonlab (`libquantumsim.dll`) AND Tsotchke Quantum RNG (`quantum_rng.o`),
 * plus exact QGTL Fubini-Study susceptibility:
 *   Part 1 (9-Qubit, 512-Amplitude Moonlab + QGTL on the Affine-Line Cap-Set Hypergraph H_3(F_3^2)
 *           from Lasserre3CapSetBarrier.lean vs Cyclic H_3(Z_9) and Interval H_3([9])):
 *     H_3(F_3^2) has 9 points, 12 affine lines, alpha_3(F_3^2) = 4, deg = 9 extremal caps.
 *     Computes exact bipartite reduced density matrix (4 vs 5 qubits) via Moonlab
 *     `quantum_state_partial_trace`, trace, purity, Renyi-2 entropy S_2, exact combinatorial
 *     diagonal error, and QGTL peak Fubini-Study susceptibility g_{beta,beta}.
 *   Part 2 (Pre-Registered `tsotchke/quantum_rng` vs SplitMix64 RCT on Cap-Set Search in F_3^4, order 81):
 *     Honest null-hypothesis comparison (zero quantum-advantage hype) verifying exhaustive
 *     3-AP-freeness of the best discovered cap set in F_3^4 (known optimum alpha_3(F_3^4) = 20).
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
    uint16_t edges[128];
} Hyper9;

static void add_edge9(Hyper9 *h, uint16_t m) {
    for (int i = 0; i < h->n_edges; ++i)
        if (h->edges[i] == m) return;
    h->edges[h->n_edges++] = m;
}

static int f3_third(int a, int b, int n) {
    int c = 0, p3 = 1;
    for (int i = 0; i < n; ++i) {
        int da = a % 3; a /= 3;
        int db = b % 3; b /= 3;
        int dc = (6 - da - db) % 3;
        c += dc * p3;
        p3 *= 3;
    }
    return c;
}

static void init_f3_sq(Hyper9 *h) {
    h->name = "H_3(F_3^2)";
    h->order = 9;
    h->n_edges = 0;
    for (int a = 0; a < 9; ++a) {
        for (int b = a + 1; b < 9; ++b) {
            int c = f3_third(a, b, 2);
            if (c > b) add_edge9(h, (uint16_t)((1u << a) | (1u << b) | (1u << c)));
        }
    }
}

static void init_z9(Hyper9 *h) {
    h->name = "H_3(Z_9)";
    h->order = 9;
    h->n_edges = 0;
    for (int a = 0; a < 9; ++a) {
        for (int d = 1; d < 9; ++d) {
            int b = (a + d) % 9;
            int c = (a + 2 * d) % 9;
            if (a != b && a != c && b != c)
                add_edge9(h, (uint16_t)((1u << a) | (1u << b) | (1u << c)));
        }
    }
}

static void init_int9(Hyper9 *h) {
    h->name = "H_3([9])";
    h->order = 9;
    h->n_edges = 0;
    for (int a = 0; a < 9; ++a) {
        for (int d = 1; a + 2 * d < 9; ++d) {
            add_edge9(h, (uint16_t)((1u << a) | (1u << (a + d)) | (1u << (a + 2 * d))));
        }
    }
}

static int audit_hyper9(const Hyper9 *h) {
    const int n = h->order;
    const uint32_t dim = 1u << n;
    int max_card = 0;
    int *viol = (int *)calloc(dim, sizeof(int));
    uint8_t *is_ind = (uint8_t *)calloc(dim, sizeof(uint8_t));
    if (!viol || !is_ind) return 1;

    for (uint32_t mask = 0; mask < dim; ++mask) {
        int v = 0;
        for (int e = 0; e < h->n_edges; ++e) {
            if ((mask & h->edges[e]) == h->edges[e]) ++v;
        }
        viol[mask] = v;
        if (v == 0) {
            is_ind[mask] = 1;
            int pc = __builtin_popcount(mask);
            if (pc > max_card) max_card = pc;
        }
    }

    int deg = 0;
    for (uint32_t mask = 0; mask < dim; ++mask) {
        if (is_ind[mask] && __builtin_popcount(mask) == max_card) ++deg;
    }

    // Load exact uniform extremal-cap superposition into Moonlab 9-qubit quantum_state_t
    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) return 2;
    double amp = 1.0 / sqrt((double)deg);
    for (uint32_t mask = 0; mask < dim; ++mask) {
        if (is_ind[mask] && __builtin_popcount(mask) == max_card) {
            amps[mask] = amp + 0.0 * I;
        }
    }
    quantum_state_t qs = {0};
    if (quantum_state_from_amplitudes(&qs, amps, dim) != QS_SUCCESS) {
        free(amps);
        return 2;
    }

    // Partial trace tracing OUT qubits {4, 5, 6, 7, 8} -> keeping 4 qubits {0, 1, 2, 3} (16x16 reduced density matrix)
    const int removed[5] = {4, 5, 6, 7, 8};
    const size_t rdim = 16;
    complex_t *rho = (complex_t *)calloc(rdim * rdim, sizeof(complex_t));
    if (!rho || quantum_state_partial_trace(&qs, removed, 5, rho) != QS_SUCCESS) {
        free(rho); free(amps); quantum_state_free(&qs);
        return 3;
    }

    double trace = 0.0, purity = 0.0;
    for (size_t i = 0; i < rdim; ++i) {
        trace += creal(rho[i * rdim + i]);
        for (size_t j = 0; j < rdim; ++j) {
            double re = creal(rho[i * rdim + j]);
            double im = cimag(rho[i * rdim + j]);
            purity += re * re + im * im;
        }
    }
    double s2 = -log2(purity);

    // Exact combinatorial marginal check on kept 4 bits
    int exact_cnt[16];
    memset(exact_cnt, 0, sizeof(exact_cnt));
    for (uint32_t mask = 0; mask < dim; ++mask) {
        if (is_ind[mask] && __builtin_popcount(mask) == max_card) {
            exact_cnt[mask & 15u]++;
        }
    }
    double max_diag_err = 0.0;
    for (size_t i = 0; i < rdim; ++i) {
        double want = (double)exact_cnt[i] / (double)deg;
        double err = fabs(creal(rho[i * rdim + i]) - want);
        if (err > max_diag_err) max_diag_err = err;
    }

    // Exact QGTL Fubini-Study susceptibility g_{beta,beta} of thermal cap-set state
    // |psi(beta)> propto sum_{mask} exp(-0.5 * beta * viol[mask] + 0.5 * 0.25 * popcount(mask)) |mask>
    double peak_gbb = -1.0, peak_beta = 0.0;
    for (int bi = 1; bi <= 200; ++bi) {
        double beta = 0.05 * bi;
        double Z = 0.0, E1 = 0.0, E2 = 0.0;
        for (uint32_t mask = 0; mask < dim; ++mask) {
            double w = exp(-beta * (double)viol[mask] + 0.25 * (double)__builtin_popcount(mask));
            Z += w;
            E1 += w * (double)viol[mask];
            E2 += w * (double)viol[mask] * (double)viol[mask];
        }
        double mean = E1 / Z;
        double var = E2 / Z - mean * mean;
        double gbb = 0.25 * var;
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    printf("%-10s,%2d,%3d,%2d,%3d,%.12f,%.12f,%.8f,%.3e,%.6f,%.2f\n",
           h->name, n, h->n_edges, max_card, deg, trace, purity, s2, max_diag_err, peak_gbb, peak_beta);

    quantum_state_free(&qs);
    free(rho);
    free(amps);
    free(viol);
    free(is_ind);
    if (fabs(trace - 1.0) > 1e-12 || max_diag_err > 1e-12) return 4;
    return 0;
}

static uint64_t splitmix64_next(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// Greedy randomized cap-set builder in F_3^4 (81 points, optimum = 20)
static int greedy_cap_f3_4(int use_qrng, qrng_ctx *qrng, uint64_t *prng_state, uint8_t out_set[81]) {
    int perm[81];
    for (int i = 0; i < 81; ++i) perm[i] = i;
    for (int i = 80; i > 0; --i) {
        uint64_t r = use_qrng ? qrng_uint64(qrng) : splitmix64_next(prng_state);
        int j = (int)(r % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    uint8_t chosen[81];
    uint8_t forbidden[81];
    memset(chosen, 0, sizeof(chosen));
    memset(forbidden, 0, sizeof(forbidden));
    int chosen_list[81];
    int sz = 0;
    for (int idx = 0; idx < 81; ++idx) {
        int x = perm[idx];
        if (forbidden[x]) continue;
        for (int k = 0; k < sz; ++k) {
            int c = f3_third(chosen_list[k], x, 4);
            forbidden[c] = 1;
        }
        chosen[x] = 1;
        chosen_list[sz++] = x;
    }
    memcpy(out_set, chosen, 81);
    return sz;
}

static int verify_cap_f3_4(const uint8_t s[81]) {
    for (int a = 0; a < 81; ++a) {
        if (!s[a]) continue;
        for (int b = a + 1; b < 81; ++b) {
            if (!s[b]) continue;
            int c = f3_third(a, b, 4);
            if (s[c]) return 0;
        }
    }
    return 1;
}

int main(void) {
    printf("=== PART 1: 9-QUBIT MOONLAB (libquantumsim.dll) + QGTL ON F_3^2 CAP-SET HYPERGRAPH ===\n");
    printf("system    ,N ,edg,al,deg,moonlab_trace,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");
    Hyper9 h1, h2, h3;
    init_f3_sq(&h1);
    init_z9(&h2);
    init_int9(&h3);
    if (audit_hyper9(&h1) != 0) return 10;
    if (audit_hyper9(&h2) != 0) return 11;
    if (audit_hyper9(&h3) != 0) return 12;

    printf("\n=== PART 2: PRE-REGISTERED TSOTCHKE QUANTUM_RNG vs SPLITMIX64 RCT ON F_3^4 (ORDER 81, OPT=20) ===\n");
    qrng_ctx *qrng = NULL;
    if (qrng_init(&qrng, NULL, 0) != QRNG_SUCCESS) {
        fprintf(stderr, "FATAL: qrng_init failed!\n");
        return 20;
    }
    uint64_t prng_state = 0x2026120700000023ULL;
    const int TRIALS = 100;
    double q_sum = 0.0, q_sq = 0.0, p_sum = 0.0, p_sq = 0.0;
    int q_best = 0, p_best = 0;
    uint8_t best_cap[81];
    memset(best_cap, 0, sizeof(best_cap));
    int best_overall = 0;

    for (int t = 0; t < TRIALS; ++t) {
        uint8_t cur[81];
        int cq = greedy_cap_f3_4(1, qrng, &prng_state, cur);
        if (!verify_cap_f3_4(cur)) return 21;
        q_sum += cq; q_sq += (double)cq * cq;
        if (cq > q_best) q_best = cq;
        if (cq > best_overall) { best_overall = cq; memcpy(best_cap, cur, 81); }

        int cp = greedy_cap_f3_4(0, qrng, &prng_state, cur);
        if (!verify_cap_f3_4(cur)) return 22;
        p_sum += cp; p_sq += (double)cp * cp;
        if (cp > p_best) p_best = cp;
        if (cp > best_overall) { best_overall = cp; memcpy(best_cap, cur, 81); }
    }
    qrng_free(qrng);

    double q_mean = q_sum / TRIALS, q_sd = sqrt(fmax(0.0, q_sq / TRIALS - q_mean * q_mean));
    double p_mean = p_sum / TRIALS, p_sd = sqrt(fmax(0.0, p_sq / TRIALS - p_mean * p_mean));
    int ok_best = verify_cap_f3_4(best_cap);
    printf("QRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", TRIALS, q_mean, q_sd, q_best);
    printf("PRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", TRIALS, p_mean, p_sd, p_best);
    printf("BEST_F3POW4_CAP_CARD=%d EXHAUSTIVE_CAP_SET=%s (honest null RCT: zero quantum-advantage claim)\n",
           best_overall, ok_best ? "TRUE" : "FALSE");
    if (!ok_best) return 23;
    printf("MOONLAB_CAPSET_F3_QGTL_QRNG_V023_ALL_PASS\n");
    return 0;
}
