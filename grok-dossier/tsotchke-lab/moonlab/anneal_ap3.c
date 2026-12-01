/* Closed-system transverse-field annealing on a maximum 3-AP-free subset
 * of [0,N). Each progression (a,b,c) gets one Rosenberg ancilla w = x_a x_b.
 * Using the full-matrix QUBO convention and penalties L = 2, M = 3 gives
 * ground energy -r_3(N), with one ground state per extremal subset.
 */
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#include "algorithms/quantum_annealing.h"

/* Limits in Moonlab 1.2.1, quantum_annealing.c. */
enum { AP3_MAX_STEPS = 10000000 };

static int parse_count(const char *text, unsigned long limit, unsigned long *out)
{
    if (*text < '0' || *text > '9') return 0;
    char *end;
    errno = 0;
    unsigned long value = strtoul(text, &end, 10);
    if (errno || *end || value == 0 || value > limit) return 0;
    *out = value;
    return 1;
}

int main(int argc, char **argv)
{
    unsigned long N_input, steps;
    if (argc != 4 || !parse_count(argv[1], MOONLAB_MAX_QUBITS, &N_input) ||
        !parse_count(argv[3], AP3_MAX_STEPS, &steps)) {
        fprintf(stderr, "usage: anneal_ap3 N T steps (positive integer N, 1 to %d steps)\n",
                AP3_MAX_STEPS);
        return 2;
    }
    char *end;
    errno = 0;
    double T = strtod(argv[2], &end);
    if (errno || *end || !isfinite(T) || T <= 0.0) {
        fprintf(stderr, "T must be a finite positive number\n");
        return 2;
    }

    int N = (int)N_input;
    int aps = 0;
    for (int d = 1; 2 * d < N; ++d) aps += N - 2 * d;
    int n = N + aps;
    if (n > MOONLAB_MAX_QUBITS) {
        fprintf(stderr, "N=%d needs %d qubits; Moonlab supports at most %d\n",
                N, n, MOONLAB_MAX_QUBITS);
        return 2;
    }

    double *Q = calloc((size_t)n * n, sizeof(*Q));
    if (!Q) {
        fprintf(stderr, "unable to allocate the QUBO matrix\n");
        return 1;
    }
    for (int i = 0; i < N; ++i) Q[i*n + i] = -1.0;
    const double L = 2.0, M = 3.0;
    int w = N;
    for (int d = 1; 2 * d < N; ++d) {
        for (int a = 0; a + 2*d < N; ++a, ++w) {
            int b = a + d, c = a + 2*d;
            Q[w*n + c] += L;
            Q[a*n + b] += M;
            Q[a*n + w] -= 2*M;
            Q[b*n + w] -= 2*M;
            Q[w*n + w] += 3*M;
        }
    }

    moonlab_anneal_config_t cfg = moonlab_anneal_config_default();
    cfg.total_time = T;
    cfg.num_steps = (size_t)steps;
    cfg.num_samples = 4096;
    cfg.seed = 142;
    moonlab_anneal_result_t *r = NULL;
    int st = moonlab_quantum_anneal_qubo((size_t)n, Q, 0.0, &cfg, &r);
    free(Q);
    if (st != MOONLAB_ANNEAL_OK || !r) {
        if (r) moonlab_anneal_result_free(r);
        if (st == MOONLAB_ANNEAL_OK) {
            fprintf(stderr, "Moonlab returned no annealing result\n");
        } else {
            printf("{\"N\":%d,\"status\":\"%s\"}\n", N, moonlab_anneal_status_string(st));
        }
        return 1;
    }

    size_t degeneracy = moonlab_anneal_result_ground_degeneracy(r);
    uint64_t best = moonlab_anneal_result_best_bitstring(r);
    printf("{\"N\":%d,\"aps\":%d,\"qubits\":%d,\"T\":%g,\"steps\":%lu,\"ground_energy\":%g,\"ground_degeneracy\":%zu,"
           "\"best_sample_energy\":%g,\"expected_energy\":%.6f,\"success_probability\":%.6f,\"uniform_baseline\":%.3g,\"best_bits_low\":%" PRIu64 "}\n",
           N, aps, n, T, steps, moonlab_anneal_result_ground_energy(r), degeneracy,
           moonlab_anneal_result_best_energy(r), moonlab_anneal_result_expected_energy(r),
           moonlab_anneal_result_success_probability(r),
           (double)degeneracy / (double)(UINT64_C(1) << n), best & ((UINT64_C(1) << N) - 1));
    moonlab_anneal_result_free(r);
    return 0;
}
