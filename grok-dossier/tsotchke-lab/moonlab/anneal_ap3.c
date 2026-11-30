/* Grok seat: Moonlab's native closed-system transverse-field quantum annealer
   (moonlab_quantum_anneal_qubo, libquantumsim 1.2.1) on the maximum 3-AP-free subset of [0,N).
   Cubic penalty reduced to a QUBO with one Rosenberg ancilla w_ab = x_a x_b per 3-AP (a,b,c):
   E = -sum x_i + LAMBDA * sum w_ab x_c + M * sum (x_a x_b - 2 x_a w - 2 x_b w + 3 w), LAMBDA=2, M=3.
   Ground energy must be -r3(N) and ground degeneracy must equal OEIS A262347(N).
   usage: anneal_ap3 N T steps */
#include <stdio.h>
#include <stdlib.h>
#include "algorithms/quantum_annealing.h"
int main(int argc, char **argv) {
  int N = atoi(argv[1]); double T = atof(argv[2]); size_t steps = (size_t)atol(argv[3]);
  int ap[256][3], na = 0;
  for (int d = 1; 2*d < N; d++) for (int a = 0; a + 2*d < N; a++) { ap[na][0] = a; ap[na][1] = a + d; ap[na][2] = a + 2*d; na++; }
  int n = N + na; double *Q = calloc((size_t)n * n, sizeof(double));
  const double L = 2.0, M = 3.0;
  for (int i = 0; i < N; i++) Q[i*n + i] += -1.0;
  for (int t = 0; t < na; t++) {
    int a = ap[t][0], b = ap[t][1], c = ap[t][2], w = N + t;
    Q[w*n + c] += L;              /* L * w x_c */
    Q[a*n + b] += M;              /* M x_a x_b */
    Q[a*n + w] += -2*M; Q[b*n + w] += -2*M;
    Q[w*n + w] += 3*M;
  }
  moonlab_anneal_config_t cfg = moonlab_anneal_config_default();
  cfg.total_time = T; cfg.num_steps = steps; cfg.num_samples = 4096; cfg.seed = 142;
  moonlab_anneal_result_t *r = NULL;
  int st = moonlab_quantum_anneal_qubo((size_t)n, Q, 0.0, &cfg, &r);
  if (st) { printf("{\"N\":%d,\"status\":\"%s\"}\n", N, moonlab_anneal_status_string(st)); return 1; }
  unsigned long long best = moonlab_anneal_result_best_bitstring(r);
  printf("{\"N\":%d,\"aps\":%d,\"qubits\":%d,\"T\":%g,\"steps\":%zu,\"ground_energy\":%g,\"ground_degeneracy\":%zu,"
         "\"best_sample_energy\":%g,\"expected_energy\":%.6f,\"success_probability\":%.6f,\"uniform_baseline\":%.3g,\"best_bits_low\":%llu}\n",
         N, na, n, T, steps, moonlab_anneal_result_ground_energy(r), moonlab_anneal_result_ground_degeneracy(r),
         moonlab_anneal_result_best_energy(r), moonlab_anneal_result_expected_energy(r),
         moonlab_anneal_result_success_probability(r),
         (double)moonlab_anneal_result_ground_degeneracy(r) / (double)(1ull << n), best & ((1ull << N) - 1));
  moonlab_anneal_result_free(r); free(Q); return 0;
}
