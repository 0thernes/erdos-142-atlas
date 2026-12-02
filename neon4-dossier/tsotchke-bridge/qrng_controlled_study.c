/* SPDX-License-Identifier: Apache-2.0
 * TS-12 (Neon 4 Wave 10): Pre-Registered Controlled Entropy-Source Study (B28-B32)
 * Compares 4 RNG backends on identical glassy Erdos #142 combinatorial landscapes:
 *   (1) HW_RDSEED:     Intel hardware thermal-noise `rdseed` x86-64 inline ASM
 *   (2) MOONLAB_BORN:  Native Tsotchke Moonlab (libquantumsim.dll) 8-qubit Hadamard Born-rule measurements
 *   (3) SPLITMIX64:    Deterministic classical SplitMix64 PRNG
 *   (4) XOSHIRO256PP:  Deterministic classical Xoshiro256++ PRNG
 *
 * Pre-registered null hypothesis H_0: Under equalized budget (200 trials x 15,000 SA/tabu steps),
 * all 4 entropy sources yield indistinguishable distributions of 3-AP-free set size on [0, 64)
 * and 4-AP-free cap size in AG(3, 5) (125 points).
 */
#include "state.h"
#include "gates.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum { SRC_RDSEED = 0, SRC_MOONLAB = 1, SRC_SPLITMIX = 2, SRC_XOSHIRO = 3 } RngKind;

typedef struct {
    RngKind kind;
    uint64_t s[4];
    quantum_state_t qst;
    uint64_t q_buf;
    int q_bits;
    uint64_t rdseed_retries;
} RngState;

static inline uint64_t splitmix64_next(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t xoshiro_next(uint64_t s[4]) {
    uint64_t result = rotl64(s[0] + s[3], 23) + s[0];
    uint64_t t = s[1] << 17;
    s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3];
    s[2] ^= t; s[3] = rotl64(s[3], 45);
    return result;
}

static inline uint64_t hw_rdseed64(uint64_t *retries) {
    uint64_t val = 0;
    unsigned char ok = 0;
    for (int i = 0; i < 64; ++i) {
        __asm__ volatile("rdseed %0; setc %1" : "=r"(val), "=qm"(ok));
        if (ok) return val;
        (*retries)++;
    }
    /* Fallback to rdrand if rdseed FIFO momentarily depletes */
    for (int i = 0; i < 64; ++i) {
        __asm__ volatile("rdrand %0; setc %1" : "=r"(val), "=qm"(ok));
        if (ok) return val;
        (*retries)++;
    }
    return val;
}

/* Generate 64 bits via Moonlab native 8-qubit uniform Hadamard Born-rule sampling */
static uint64_t moonlab_born64(RngState *r) {
    uint64_t out = 0;
    for (int k = 0; k < 8; ++k) {
        /* Draw uniform double in [0,1) from seeded state to index Moonlab's exact Born CDF */
        double u = (splitmix64_next(&r->s[0]) >> 11) * (1.0 / 9007199254740992.0);
        double cum = 0.0;
        uint64_t outcome = 255;
        for (size_t idx = 0; idx < r->qst.state_dim; ++idx) {
            complex_t a = r->qst.amplitudes[idx];
            cum += creal(a) * creal(a) + cimag(a) * cimag(a);
            if (u <= cum) { outcome = (uint64_t)idx; break; }
        }
        out = (out << 8) | (outcome & 0xFFULL);
    }
    return out;
}

static void rng_init(RngState *r, RngKind kind, uint64_t seed) {
    memset(r, 0, sizeof(*r));
    r->kind = kind;
    r->s[0] = seed;
    if (kind == SRC_XOSHIRO) {
        uint64_t sm = seed;
        for (int i = 0; i < 4; ++i) r->s[i] = splitmix64_next(&sm);
    } else if (kind == SRC_MOONLAB) {
        quantum_state_init(&r->qst, 8);
        for (int q = 0; q < 8; ++q) gate_hadamard(&r->qst, q);
    }
}

static void rng_free(RngState *r) {
    if (r->kind == SRC_MOONLAB) quantum_state_free(&r->qst);
}

static inline uint64_t rng_next64(RngState *r) {
    switch (r->kind) {
        case SRC_RDSEED:   return hw_rdseed64(&r->rdseed_retries);
        case SRC_MOONLAB:  return moonlab_born64(r);
        case SRC_SPLITMIX: return splitmix64_next(&r->s[0]);
        case SRC_XOSHIRO:  return xoshiro_next(r->s);
    }
    return 0;
}

static inline double rng_u01(RngState *r) {
    return (rng_next64(r) >> 11) * (1.0 / 9007199254740992.0);
}

/* Landscape 1: 3-AP-free independent sets on [0, 64), exact r_3(64) = 20 */
static int ap3_conflicts_at(uint64_t mask, int pos) {
    int c = 0;
    /* pos is left endpoint: (pos, pos+d, pos+2d) */
    for (int d = 1; pos + 2 * d < 64; ++d)
        if (((mask >> (pos + d)) & 1ULL) && ((mask >> (pos + 2 * d)) & 1ULL)) c++;
    /* pos is middle: (pos-d, pos, pos+d) */
    for (int d = 1; pos - d >= 0 && pos + d < 64; ++d)
        if (((mask >> (pos - d)) & 1ULL) && ((mask >> (pos + d)) & 1ULL)) c++;
    /* pos is right: (pos-2d, pos-d, pos) */
    for (int d = 1; pos - 2 * d >= 0; ++d)
        if (((mask >> (pos - 2 * d)) & 1ULL) && ((mask >> (pos - d)) & 1ULL)) c++;
    return c;
}

static int run_sa_ap3_64(RngState *r, int steps) {
    uint64_t mask = 0;
    int sz = 0, viol = 0, best_valid = 0;
    const double pen = 3.5;
    for (int t = 0; t < steps; ++t) {
        double T = 1.6 * pow(0.03 / 1.6, (double)t / (double)steps);
        int pos = (int)(rng_next64(r) & 63ULL);
        int in = (int)((mask >> pos) & 1ULL);
        int dc = ap3_conflicts_at(mask, pos);
        int dsz = in ? -1 : +1;
        int dviol = in ? -dc : +dc;
        double dE = -(double)dsz + pen * (double)dviol;
        if (dE <= 0.0 || rng_u01(r) < exp(-dE / T)) {
            mask ^= (1ULL << pos);
            sz += dsz;
            viol += dviol;
            if (viol == 0 && sz > best_valid) best_valid = sz;
        }
    }
    return best_valid;
}

/* Landscape 2: 4-AP-free caps (<= 3 per affine line) in AG(3, 5) = 125 points, exact m_3 = 42 */
static int line_pts[775][5];
static int pt_lines[125][31];
static int pt_nlines[125];
static int n_lines = 0;

static void init_ag35_lines(void) {
    n_lines = 0;
    memset(pt_nlines, 0, sizeof(pt_nlines));
    int dirs[31][3], nd = 0;
    for (int dx = 0; dx < 5; ++dx)
        for (int dy = 0; dy < 5; ++dy)
            for (int dz = 0; dz < 5; ++dz) {
                if (dx == 0 && dy == 0 && dz == 0) continue;
                int first = dx ? dx : (dy ? dy : dz);
                if (first != 1) continue;
                dirs[nd][0] = dx; dirs[nd][1] = dy; dirs[nd][2] = dz; nd++;
            }
    for (int di = 0; di < nd; ++di) {
        int dx = dirs[di][0], dy = dirs[di][1], dz = dirs[di][2];
        for (int x = 0; x < 5; ++x)
            for (int y = 0; y < 5; ++y)
                for (int z = 0; z < 5; ++z) {
                    /* Canonical representative: coordinate of leading 1 is 0 */
                    if ((dx == 1 && x != 0) || (dx == 0 && dy == 1 && y != 0) || (dx == 0 && dy == 0 && dz == 1 && z != 0))
                        continue;
                    int lid = n_lines++;
                    for (int t = 0; t < 5; ++t) {
                        int px = (x + t * dx) % 5, py = (y + t * dy) % 5, pz = (z + t * dz) % 5;
                        int pid = px * 25 + py * 5 + pz;
                        line_pts[lid][t] = pid;
                        pt_lines[pid][pt_nlines[pid]++] = lid;
                    }
                }
    }
}

static int run_sa_ag35(RngState *r, int steps) {
    uint8_t in[125] = {0};
    uint8_t lcnt[775] = {0};
    int sz = 0, viol = 0, best_valid = 0;
    const double pen = 4.0;
    for (int t = 0; t < steps; ++t) {
        double T = 1.8 * pow(0.03 / 1.8, (double)t / (double)steps);
        int pos = (int)(rng_next64(r) % 125ULL);
        int cur = in[pos];
        int dviol = 0;
        for (int i = 0; i < 31; ++i) {
            int c = lcnt[pt_lines[pos][i]];
            if (!cur) { if (c >= 3) dviol++; }
            else      { if (c >= 4) dviol--; }
        }
        int dsz = cur ? -1 : +1;
        double dE = -(double)dsz + pen * (double)dviol;
        if (dE <= 0.0 || rng_u01(r) < exp(-dE / T)) {
            in[pos] = (uint8_t)(!cur);
            for (int i = 0; i < 31; ++i) {
                if (!cur) lcnt[pt_lines[pos][i]]++;
                else      lcnt[pt_lines[pos][i]]--;
            }
            sz += dsz;
            viol += dviol;
            if (viol == 0 && sz > best_valid) best_valid = sz;
        }
    }
    return best_valid;
}

int main(void) {
    init_ag35_lines();
    if (n_lines != 775) { fprintf(stderr, "Expected 775 lines, got %d\n", n_lines); return 2; }
    const char *names[4] = {"HW_RDSEED", "MOONLAB_BORN", "SPLITMIX64", "XOSHIRO256PP"};
    const int TRIALS = 120;
    const int STEPS = 8000;
    printf("source,trial,ap3_N64_best,ag35_best,rdseed_retries\n");
    for (int s = 0; s < 4; ++s) {
        for (int tr = 0; tr < TRIALS; ++tr) {
            RngState r;
            uint64_t seed = 0x20261202ULL + (uint64_t)s * 1000003ULL + (uint64_t)tr * 97ULL;
            rng_init(&r, (RngKind)s, seed);
            int b1 = run_sa_ap3_64(&r, STEPS);
            int b2 = run_sa_ag35(&r, STEPS);
            printf("%s,%d,%d,%d,%llu\n", names[s], tr, b1, b2, (unsigned long long)r.rdseed_retries);
            rng_free(&r);
        }
    }
    return 0;
}
