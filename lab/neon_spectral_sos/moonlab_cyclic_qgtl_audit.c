/*
 * moonlab_cyclic_qgtl_audit.c
 *
 * Exact Quantum-Geometric & Bipartite-Entanglement Audit of 3-AP-Free Ensembles
 * across Cyclic Z_p (p = 5, 7, 11, 13) vs Interval [N] (N = 5, 7, 11, 13, 14).
 *
 * Links directly against Moonlab (libquantumsim.dll):
 *   - quantum_state_init / quantum_state_from_amplitudes / quantum_state_free
 *   - entanglement_entropy_bipartition (exact von Neumann entropy S_vN(A:B))
 *
 * Computes the exact Fubini-Study Quantum Geometric Tensor component (QGTL metric)
 *   g_{\mu\mu}(\mu) = <\partial_\mu \psi | \partial_\mu \psi> - |<\psi | \partial_\mu \psi>|^2
 * for the coherent 3-AP-free Rokhsar-Kivelson Gibbs state:
 *   |\psi(\mu)> = Z(\mu)^{-1/2} \sum_{S 3-AP-free} exp(\mu |S| / 2) |S>.
 *
 * Empirically compares the crystal-freezing susceptibility peak (\mu_c, g_{\mu\mu}^{max})
 * and extremal ground-state entanglement entropy S_vN(\mu -> \infty) between cyclic Z_p
 * and interval [N] (epistemic label: computer-assisted numerical audit).
 */
#include <complex.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "state.h"
#include "entanglement.h"

static int has_3ap_interval(uint32_t mask, int n) {
    for (int a = 0; a < n; ++a) {
        if (!((mask >> a) & 1U)) continue;
        for (int b = a + 1; b < n; ++b) {
            if (!((mask >> b) & 1U)) continue;
            int c = 2 * b - a;
            if (c < n && ((mask >> c) & 1U)) return 1;
        }
    }
    return 0;
}

static int has_3ap_cyclic(uint32_t mask, int p) {
    for (int a = 0; a < p; ++a) {
        if (!((mask >> a) & 1U)) continue;
        for (int b = 0; b < p; ++b) {
            if (b == a || !((mask >> b) & 1U)) continue;
            int c = (2 * b - a + p) % p;
            if (c != a && c != b && ((mask >> c) & 1U)) return 1;
        }
    }
    return 0;
}

static void audit_ensemble(const char *kind, int n, int cyclic, int first_entry) {
    size_t dim = (size_t)1ULL << n;
    uint8_t *valid = (uint8_t *)calloc(dim, 1);
    uint8_t *pop = (uint8_t *)calloc(dim, 1);
    if (!valid || !pop) {
        fprintf(stderr, "OOM for n=%d\n", n);
        exit(1);
    }

    int max_card = 0;
    size_t total_valid = 0;
    size_t extremal_count = 0;
    for (size_t m = 0; m < dim; ++m) {
        int bad = cyclic ? has_3ap_cyclic((uint32_t)m, n)
                         : has_3ap_interval((uint32_t)m, n);
        if (!bad) {
            valid[m] = 1;
            int pc = __builtin_popcountll((unsigned long long)m);
            pop[m] = (uint8_t)pc;
            total_valid++;
            if (pc > max_card) {
                max_card = pc;
                extremal_count = 1;
            } else if (pc == max_card) {
                extremal_count++;
            }
        }
    }

    /* Fine chemical-potential scan over [-6, +6] to locate exact QGTL Fubini-Study metric peak g_{\mu\mu} */
    double peak_mu = 0.0, peak_g = -1.0, peak_mean = 0.0;
    for (int step = -240; step <= 240; ++step) {
        double mu = 0.025 * (double)step; /* -6.000 .. +6.000 */
        double Z = 0.0, m1 = 0.0, m2 = 0.0;
        double shift = (mu >= 0.0) ? (double)max_card : 0.0;
        for (size_t m = 0; m < dim; ++m) {
            if (!valid[m]) continue;
            double k = (double)pop[m];
            double w = exp(mu * (k - shift));
            Z += w;
            m1 += w * k;
            m2 += w * k * k;
        }
        double mean = m1 / Z;
        double var = (m2 / Z) - mean * mean;
        /* Fubini-Study metric g_{\mu\mu} = <d\psi|d\psi> - |<\psi|d\psi>|^2 = (1/4) Var(|S|) */
        double g_mumu = 0.25 * var;
        if (g_mumu > peak_g) {
            peak_g = g_mumu;
            peak_mu = mu;
            peak_mean = mean;
        }
    }

    /* Use Moonlab (libquantumsim.dll) to compute exact half-system von Neumann entanglement entropy
       at 3 regimes: (1) mu = 0 (uniform over 3-AP-free sets), (2) mu = peak_mu (QGTL critical peak),
       and (3) mu = +inf (pure extremal crystal ground-state manifold)! */
    int half = n / 2;
    int sub_b[32];
    for (int i = 0; i < half; ++i) sub_b[i] = n - half + i;

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) { fprintf(stderr, "OOM amps\n"); exit(1); }

    double S_vn_mu0 = 0.0, S_vn_peak = 0.0, S_vn_ext = 0.0;
    double mus[3] = {0.0, peak_mu, -1.0};
    double *outs[3] = {&S_vn_mu0, &S_vn_peak, &S_vn_ext};

    for (int r = 0; r < 3; ++r) {
        double norm2 = 0.0;
        double shift = (r < 2 && mus[r] >= 0.0) ? (double)max_card : 0.0;
        for (size_t m = 0; m < dim; ++m) {
            double a = 0.0;
            if (valid[m]) {
                if (r == 2) {
                    a = (pop[m] == max_card) ? 1.0 : 0.0;
                } else {
                    a = exp(0.5 * mus[r] * ((double)pop[m] - shift));
                }
            }
            amps[m] = a + 0.0 * I;
            norm2 += a * a;
        }
        double inv_norm = 1.0 / sqrt(norm2);
        for (size_t m = 0; m < dim; ++m) amps[m] *= inv_norm;

        quantum_state_t st;
        qs_error_t err = quantum_state_init(&st, (size_t)n);
        if (err != QS_SUCCESS) {
            fprintf(stderr, "Moonlab init failed: %d\n", (int)err);
            exit(1);
        }
        err = quantum_state_from_amplitudes(&st, amps, dim);
        if (err != QS_SUCCESS) {
            fprintf(stderr, "Moonlab from_amplitudes failed: %d\n", (int)err);
            exit(1);
        }
        if (!quantum_state_is_normalized(&st, 1e-9)) {
            fprintf(stderr, "Moonlab state not normalized!\n");
            exit(1);
        }
        *(outs[r]) = entanglement_entropy_bipartition(&st, sub_b, half);
        quantum_state_free(&st);
    }

    if (!first_entry) printf(",\n");
    printf(
        "  {\"kind\": \"%s\", \"n\": %d, \"total_3ap_free\": %zu, \"extremal_size\": %d, "
        "\"extremal_count\": %zu, \"qgtl_peak_mu\": %.4f, \"qgtl_peak_g_mumu\": %.6f, "
        "\"qgtl_peak_mean_card\": %.4f, \"moonlab_S_vN_mu0\": %.6f, "
        "\"moonlab_S_vN_peak\": %.6f, \"moonlab_S_vN_extremal\": %.6f}",
        kind, n, total_valid, max_card, extremal_count,
        peak_mu, peak_g, peak_mean, S_vn_mu0, S_vn_peak, S_vn_ext
    );

    free(amps);
    free(valid);
    free(pop);
}

int main(void) {
    printf("[\n");
    int first = 1;
    int primes[] = {5, 7, 11, 13};
    for (int i = 0; i < 4; ++i) {
        audit_ensemble("cyclic_Zp", primes[i], 1, first);
        first = 0;
    }
    int intervals[] = {5, 7, 11, 13, 14};
    for (int i = 0; i < 5; ++i) {
        audit_ensemble("interval_N", intervals[i], 0, first);
        first = 0;
    }
    printf("\n]\n");
    return 0;
}
