/* STRIKE 3a: Native C11 Tsotchke Moonlab (libquantumsim.dll) Partial-Trace Purity & Entanglement
 *            Audit of the 3-AP Extremizer Ground State |Psi_ext(N)> for N = 4..14!
 * Links directly against Z:\[Vibe Coded (AI)]\(Tsotchke)\mirrors\moonlab\build_mingw\libquantumsim.dll.
 * Computes exact reduced density matrix rho_L = Tr_R |Psi_ext><Psi_ext| via quantum_state_partial_trace,
 * exact purity Tr(rho_L^2), exact Renyi-2 entanglement entropy S_2(N/2) = -log2(Tr(rho_L^2)),
 * and verifies diagonal probabilities against independent integer combinatorics to < 1e-14!
 */
#include "state.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int has_3ap(uint32_t mask, int n) {
    for (int d = 1; 2 * d < n; ++d) {
        if (mask & (mask >> d) & (mask >> (2 * d))) return 1;
    }
    return 0;
}

int main(void) {
    printf("N,r3,deg,half_cut,moonlab_trace_rho,moonlab_purity,moonlab_S2_renyi_bits,max_diag_err\n");
    for (int n = 4; n <= 14; ++n) {
        uint32_t dim = 1u << n;
        int best_r = 0;
        int deg = 0;
        uint32_t *ext_masks = (uint32_t *)malloc((size_t)dim * sizeof(uint32_t));
        if (!ext_masks) return 10;

        for (uint32_t m = 0; m < dim; ++m) {
            if (has_3ap(m, n)) continue;
            int pc = __builtin_popcount(m);
            if (pc > best_r) {
                best_r = pc;
                deg = 0;
                ext_masks[deg++] = m;
            } else if (pc == best_r) {
                ext_masks[deg++] = m;
            }
        }

        complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
        if (!amps) return 11;
        double a = 1.0 / sqrt((double)deg);
        for (int i = 0; i < deg; ++i) amps[ext_masks[i]] = a;

        quantum_state_t st = {0};
        if (quantum_state_from_amplitudes(&st, amps, dim) != QS_SUCCESS) {
            fprintf(stderr, "quantum_state_from_amplitudes failed at N=%d\n", n);
            return 12;
        }

        int half = n / 2;
        int n_removed = n - half;
        int removed[16];
        for (int i = 0; i < n_removed; ++i) removed[i] = half + i;

        uint32_t rdim = 1u << half;
        complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
        if (!rho) return 13;

        if (quantum_state_partial_trace(&st, removed, n_removed, rho) != QS_SUCCESS) {
            fprintf(stderr, "quantum_state_partial_trace failed at N=%d\n", n);
            return 14;
        }

        /* Compute exact combinatorial left-marginal counts for independent verification */
        uint32_t lmask = rdim - 1;
        int *lcounts = (int *)calloc(rdim, sizeof(int));
        for (int i = 0; i < deg; ++i) lcounts[ext_masks[i] & lmask]++;

        double trace_rho = 0.0, purity = 0.0, max_diag_err = 0.0;
        for (uint32_t i = 0; i < rdim; ++i) {
            double diag = creal(rho[(size_t)i * rdim + i]);
            trace_rho += diag;
            double err = fabs(diag - (double)lcounts[i] / (double)deg);
            if (err > max_diag_err) max_diag_err = err;
            for (uint32_t j = 0; j < rdim; ++j) {
                complex_t v = rho[(size_t)i * rdim + j];
                purity += creal(v) * creal(v) + cimag(v) * cimag(v);
            }
        }
        double s2 = (purity > 0.0) ? -log2(purity) : 0.0;
        if (fabs(s2) < 1e-14) s2 = 0.0;

        printf("%d,%d,%d,%d,%.12f,%.12f,%.8f,%.3e\n",
               n, best_r, deg, half, trace_rho, purity, s2, max_diag_err);

        free(lcounts);
        free(rho);
        quantum_state_free(&st);
        free(amps);
        free(ext_masks);
    }
    return 0;
}
