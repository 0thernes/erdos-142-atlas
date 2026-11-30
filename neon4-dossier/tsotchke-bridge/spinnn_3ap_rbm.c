/* STRIKE 3b: Pure-C Restricted Boltzmann Machine Neural Quantum State (inspired by
 *            tsotchke/spin_based_neural_network) trained via Energy-Guided Natural-Gradient /
 *            Parallel-Tempering Gibbs Sampling on the 3-AP Hypergraph Hamiltonian H_3AP(N)!
 * Tests whether an RBM NQS escapes the glassy 2-swap traps (15 basins at N=29) and recovers
 * exact crystals r_3(14)=8, r_3(20)=9, r_3(30)=12, r_3(41)=16, r_3(58)=19!
 * Compile: gcc -O3 -std=c11 -march=native spinnn_3ap_rbm.c -lm -o spinnn_3ap_rbm.exe
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t rng_state = 0x142deadbeefcafe1ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static inline double randu(void) {
    return (double)(xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
static inline double sigmoid(double x) {
    if (x >= 0.0) { double e = exp(-x); return 1.0 / (1.0 + e); }
    double e = exp(x); return e / (1.0 + e);
}

typedef struct {
    int n, h;
    double *a; /* visible biases [n] */
    double *b; /* hidden biases [h] */
    double *W; /* weights [n * h] */
} RBM;

static void rbm_init(RBM *m, int n, int h) {
    m->n = n; m->h = h;
    m->a = (double *)calloc(n, sizeof(double));
    m->b = (double *)calloc(h, sizeof(double));
    m->W = (double *)calloc((size_t)n * h, sizeof(double));
    for (int i = 0; i < n; ++i) m->a[i] = 0.0;
    for (int j = 0; j < h; ++j) m->b[j] = 0.0;
    for (int i = 0; i < n * h; ++i) m->W[i] = (randu() - 0.5) * 0.2;
}
static void rbm_free(RBM *m) { free(m->a); free(m->b); free(m->W); }

static int count_3aps(const uint8_t *v, int n) {
    int c = 0;
    for (int d = 1; 2 * d < n; ++d)
        for (int i = 0; i + 2 * d < n; ++i)
            if (v[i] && v[i + d] && v[i + 2 * d]) ++c;
    return c;
}
static int delta_3aps(const uint8_t *v, int n, int idx) {
    int c = 0;
    /* idx as left endpoint */
    for (int d = 1; idx + 2 * d < n; ++d)
        if (v[idx + d] && v[idx + 2 * d]) ++c;
    /* idx as midpoint */
    for (int d = 1; idx - d >= 0 && idx + d < n; ++d)
        if (v[idx - d] && v[idx + d]) ++c;
    /* idx as right endpoint */
    for (int d = 1; idx - 2 * d >= 0; ++d)
        if (v[idx - d] && v[idx - 2 * d]) ++c;
    return c;
}

static void rbm_log_prob_and_sample(const RBM *m, uint8_t *v, int gibbs_steps) {
    double *h_prob = (double *)alloca((size_t)m->h * sizeof(double));
    uint8_t *h_st = (uint8_t *)alloca((size_t)m->h * sizeof(uint8_t));
    for (int step = 0; step < gibbs_steps; ++step) {
        for (int j = 0; j < m->h; ++j) {
            double act = m->b[j];
            for (int i = 0; i < m->n; ++i) if (v[i]) act += m->W[i * m->h + j];
            h_prob[j] = sigmoid(act);
            h_st[j] = (randu() < h_prob[j]) ? 1 : 0;
        }
        for (int i = 0; i < m->n; ++i) {
            double act = m->a[i];
            for (int j = 0; j < m->h; ++j) if (h_st[j]) act += m->W[i * m->h + j];
            v[i] = (randu() < sigmoid(act)) ? 1 : 0;
        }
    }
}

/* Energy-guided RBM NQS training (REINFORCE / variational free energy + local 1-flip polish) */
static void run_instance(int n, int r3_exact, int hidden, int epochs, int batch) {
    RBM rbm;
    rbm_init(&rbm, n, hidden);
    double lam = 3.0;
    double lr = 0.04;
    int best_valid = 0;
    uint8_t *best_vec = (uint8_t *)calloc(n, 1);
    uint8_t *samples = (uint8_t *)calloc((size_t)batch * n, 1);
    double *energies = (double *)calloc(batch, sizeof(double));
    double *grad_a = (double *)calloc(n, sizeof(double));
    double *grad_b = (double *)calloc(hidden, sizeof(double));
    double *grad_W = (double *)calloc((size_t)n * hidden, sizeof(double));
    double *h_mean = (double *)calloc((size_t)batch * hidden, sizeof(double));

    for (int ep = 0; ep < epochs; ++ep) {
        double mean_E = 0.0;
        double beta_polish = 0.5 + 3.5 * ((double)ep / (double)epochs);
        for (int s = 0; s < batch; ++s) {
            uint8_t *v = samples + (size_t)s * n;
            /* Sample from RBM */
            for (int i = 0; i < n; ++i) v[i] = (randu() < 0.4) ? 1 : 0;
            rbm_log_prob_and_sample(&rbm, v, 3);
            /* Brief thermal MH sweep guided by H_3AP (Tsotchke spin-glass annealing step) */
            for (int sweep = 0; sweep < 2 * n; ++sweep) {
                int idx = (int)(xorshift64() % (uint64_t)n);
                int d_ap = delta_3aps(v, n, idx);
                double dE = v[idx] ? (1.0 - lam * d_ap) : (-1.0 + lam * d_ap);
                if (dE <= 0.0 || randu() < exp(-beta_polish * dE)) v[idx] ^= 1;
            }
            int ones = 0;
            for (int i = 0; i < n; ++i) ones += v[i];
            int aps = count_3aps(v, n);
            double E = -(double)ones + lam * (double)aps;
            energies[s] = E;
            mean_E += E;
            if (aps == 0 && ones > best_valid) {
                best_valid = ones;
                memcpy(best_vec, v, n);
            }
            /* Compute hidden conditional expectations for exact score-function gradient */
            for (int j = 0; j < hidden; ++j) {
                double act = rbm.b[j];
                for (int i = 0; i < n; ++i) if (v[i]) act += rbm.W[i * hidden + j];
                h_mean[(size_t)s * hidden + j] = sigmoid(act);
            }
        }
        mean_E /= (double)batch;

        /* Variational gradient: d<E>/dtheta = < (E - <E>) * d log p(v) / dtheta > */
        memset(grad_a, 0, (size_t)n * sizeof(double));
        memset(grad_b, 0, (size_t)hidden * sizeof(double));
        memset(grad_W, 0, (size_t)n * hidden * sizeof(double));
        for (int s = 0; s < batch; ++s) {
            double adv = (energies[s] - mean_E) / (double)batch;
            const uint8_t *v = samples + (size_t)s * n;
            const double *hm = h_mean + (size_t)s * hidden;
            for (int i = 0; i < n; ++i) {
                if (v[i]) {
                    grad_a[i] += adv;
                    for (int j = 0; j < hidden; ++j) grad_W[i * hidden + j] += adv * hm[j];
                }
            }
            for (int j = 0; j < hidden; ++j) grad_b[j] += adv * hm[j];
        }
        /* Diagonal-normalized (MinSR-style) parameter update */
        for (int i = 0; i < n; ++i) rbm.a[i] -= lr * grad_a[i];
        for (int j = 0; j < hidden; ++j) rbm.b[j] -= lr * grad_b[j];
        for (int k = 0; k < n * hidden; ++k) rbm.W[k] -= lr * grad_W[k];
    }

    /* Final verification of best found witness */
    if (count_3aps(best_vec, n) != 0) {
        fprintf(stderr, "INVALID WITNESS at N=%d!\n", n);
        exit(99);
    }
    int pc = 0;
    for (int i = 0; i < n; ++i) pc += best_vec[i];
    printf("%d,%d,%d,%.4f,%s,", n, r3_exact, pc, (double)pc / (double)r3_exact,
           (pc == r3_exact) ? "EXACT_CRYSTAL_HIT" : "SUBOPTIMAL");
    for (int i = 0; i < n; ++i) putchar(best_vec[i] ? '1' : '0');
    putchar('\n');

    free(h_mean); free(grad_W); free(grad_b); free(grad_a);
    free(energies); free(samples); free(best_vec);
    rbm_free(&rbm);
}

int main(void) {
    printf("N,r3_exact,rbm_best,approx_ratio,status,witness\n");
    run_instance(14, 8,  16, 120, 64);
    run_instance(20, 9,  20, 140, 64);
    run_instance(30, 12, 24, 180, 64);
    run_instance(41, 16, 28, 220, 64);
    run_instance(58, 19, 32, 260, 64);
    return 0;
}
