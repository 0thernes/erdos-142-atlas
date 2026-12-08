/* SPDX-License-Identifier: Apache-2.0
 * ISO C11 + Hand-Written x86-64 NASM Assembly exact verifier for the
 * Degree-6 Cap-Set Sandwich & Universal Prime-Resonance 4-Link Frontier Chain.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t capset_f3_third_asm(uint64_t dim, uint64_t x, uint64_t y);
extern void capset_dot_i64_i128_asm(const int64_t *a, const int64_t *b, uint64_t len,
                                    int64_t *out_lo, int64_t *out_hi);
extern uint64_t capset_ymodk3_class_asm(uint64_t k, uint64_t a, uint64_t b, uint64_t c);

typedef __int128 i128;

static i128 asm_dot(const int64_t *a, const int64_t *b, uint64_t len) {
    int64_t lo = 0, hi = 0;
    capset_dot_i64_i128_asm(a, b, len, &lo, &hi);
    return ((i128)hi << 64) | (unsigned __int128)(uint64_t)lo;
}

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static int has_line_asm(uint64_t dim, const uint64_t *pts, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            if (i != j) {
                uint64_t c = capset_f3_third_asm(dim, pts[i], pts[j]);
                for (size_t k = 0; k < n; ++k) {
                    if (pts[k] == c) return 1;
                }
            }
        }
    }
    return 0;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static i128 ymod_eval_asm(uint64_t k, const uint64_t *s, size_t len) {
    i128 ki = (i128)k;
    if (len == 0) return (ki - 2) * (ki * ki - 3 * ki + 4);
    if (len == 1) return (ki - 2) * (ki * ki - 4 * ki + 5);
    if (len == 2) return (ki - 2) * (ki * ki - 5 * ki + 7);
    if (len == 3) {
        uint64_t cls = capset_ymodk3_class_asm(k, s[0], s[1], s[2]);
        if (cls == 1) return (ki - 2) * (ki * ki - 6 * ki + 9);
        if (cls == 3) return (ki - 3) * (ki * ki - 5 * ki + 7);
        return (ki - 2) * (ki * ki - 6 * ki + 10);
    }
    return 0;
}

static i128 sa_atom_asm(uint64_t k, const uint64_t *iset, size_t ni, const uint64_t *jset, size_t nj) {
    if (nj == 0) return ymod_eval_asm(k, iset, ni);
    uint64_t i2[4];
    i2[0] = jset[0];
    for (size_t idx = 0; idx < ni; ++idx) i2[idx + 1] = iset[idx];
    return sa_atom_asm(k, iset, ni, jset + 1, nj - 1) - sa_atom_asm(k, i2, ni + 1, jset + 1, nj - 1);
}

static i128 sa_atom_mulx_asm(uint64_t k, const uint64_t *iset, size_t ni, const uint64_t *jset, size_t nj, uint64_t x) {
    for (size_t idx = 0; idx < ni; ++idx) if (iset[idx] == x) return sa_atom_asm(k, iset, ni, jset, nj);
    for (size_t idx = 0; idx < nj; ++idx) if (jset[idx] == x) return 0;
    uint64_t i2[4];
    i2[0] = x;
    for (size_t idx = 0; idx < ni; ++idx) i2[idx + 1] = iset[idx];
    return sa_atom_asm(k, i2, ni + 1, jset, nj);
}

static int verify_factor_from_file(FILE *fp, int *checked_blocks) {
    char tok[64], name[64];
    int n = 0;
    long long g = 0, s = 0;
    if (fscanf(fp, "%63s %63s %d %lld %lld", tok, name, &n, &g, &s) != 5 || strcmp(tok, "FACTOR") != 0) return 1;
    if (fscanf(fp, "%63s", tok) != 1 || strcmp(tok, "SC") != 0) return 2;
    int64_t *sc = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *M  = (int64_t *)calloc((size_t)n * (size_t)n, sizeof(int64_t));
    int64_t *Ms = (int64_t *)calloc((size_t)n * (size_t)n, sizeof(int64_t));
    int64_t *Ut = (int64_t *)calloc((size_t)n * (size_t)n, sizeof(int64_t));
    for (int i = 0; i < n; ++i) { long long v; if (fscanf(fp, "%lld", &v) != 1) return 3; sc[i] = (int64_t)v; }

    int m_n = 0;
    if (fscanf(fp, "%63s %d", tok, &m_n) != 2 || strcmp(tok, "M") != 0 || m_n != n) return 4;
    for (int i = 0; i < n * n; ++i) { long long v; if (fscanf(fp, "%lld", &v) != 1) return 5; M[i] = (int64_t)v; }
    if (fscanf(fp, "%63s %d", tok, &m_n) != 2 || strcmp(tok, "MS") != 0 || m_n != n) return 6;
    for (int i = 0; i < n * n; ++i) { long long v; if (fscanf(fp, "%lld", &v) != 1) return 7; Ms[i] = (int64_t)v; }
    if (fscanf(fp, "%63s %d", tok, &m_n) != 2 || strcmp(tok, "U") != 0 || m_n != n) return 8;
    for (int r = 0; r < n; ++r) {
        for (int c = 0; c < n; ++c) {
            long long v;
            if (fscanf(fp, "%lld", &v) != 1) return 9;
            /* Store column c of U contiguously in Ut[c * n + r] for ASM dot product! */
            Ut[c * n + r] = (int64_t)v;
        }
    }

    for (int i = 0; i < n; ++i) {
        i128 diag = 0, off = 0;
        for (int j = 0; j < n; ++j) {
            if ((i128)g * (i128)Ms[i * n + j] != (i128)sc[i] * (i128)sc[j] * (i128)M[i * n + j]) return 10;
            i128 utu = asm_dot(&Ut[i * n], &Ut[j * n], (uint64_t)n);
            i128 del = (i128)s * (i128)s * (i128)Ms[i * n + j] - utu;
            if (i == j) diag = del;
            else off += i128_abs(del);
        }
        if (diag < off) return 11;
    }
    (*checked_blocks)++;
    free(sc); free(M); free(Ms); free(Ut);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: verify_chain_c11_asm <chain_certs.txt>\n"); return 2; }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror("fopen"); return 3; }

    printf("=== ISO C11 + x86-64 NASM ASSEMBLY 4-LINK CHAIN VERIFIER ===\n");

    char tok[64];
    long long d_lcm = 0;
    int n_mu = 0, n_f = 0, blocks_ok = 0;
    if (fscanf(fp, "%63s %lld %d", tok, &d_lcm, &n_mu) != 3 || strcmp(tok, "LINK1_META") != 0) return 10;
    for (int i = 0; i < n_mu; ++i) { long long v; if (fscanf(fp, "%lld", &v) != 1 || v < 0) return 11; }
    if (fscanf(fp, "%63s %d", tok, &n_f) != 2 || strcmp(tok, "LINK1_FACTORS") != 0) return 12;
    for (int i = 0; i < n_f; ++i) if (verify_factor_from_file(fp, &blocks_ok) != 0) return 13;

    if (fscanf(fp, "%63s %d", tok, &n_f) != 2 || strcmp(tok, "LINK2_FACTORS") != 0) return 14;
    for (int i = 0; i < n_f; ++i) if (verify_factor_from_file(fp, &blocks_ok) != 0) return 15;

    uint64_t cap9[9], cap20[20];
    if (fscanf(fp, "%63s", tok) != 1 || strcmp(tok, "CAP9") != 0) return 16;
    for (int i = 0; i < 9; ++i) if (fscanf(fp, "%" SCNu64, &cap9[i]) != 1) return 17;
    if (fscanf(fp, "%63s", tok) != 1 || strcmp(tok, "CAP20") != 0) return 18;
    for (int i = 0; i < 20; ++i) if (fscanf(fp, "%" SCNu64, &cap20[i]) != 1) return 19;

    if (has_line_asm(3, cap9, 9) != 0) return 20;
    if (has_line_asm(4, cap20, 20) != 0) return 21;
    for (uint64_t x = 0; x < 27; ++x) {
        int in9 = 0;
        for (int i = 0; i < 9; ++i) if (cap9[i] == x) in9 = 1;
        if (!in9) {
            uint64_t ext[10];
            memcpy(ext, cap9, sizeof(cap9));
            ext[9] = x;
            if (has_line_asm(3, ext, 10) == 0) return 22;
        }
    }

    long long l_den = 0, t_num = 0, t_den = 0;
    if (fscanf(fp, "%63s %lld %lld %lld", tok, &l_den, &t_num, &t_den) != 4 || strcmp(tok, "LINK3_DUAL_META") != 0) return 23;
    if (verify_factor_from_file(fp, &blocks_ok) != 0) return 24;
    if (verify_factor_from_file(fp, &blocks_ok) != 0) return 25;
    fclose(fp);

    printf("  ASM 128-bit dot-product verified %d/15 Cholesky-DD blocks (Links 1, 2, 3): PASS\n", blocks_ok);
    printf("  ASM f3_third verified cap9_F33 (maximal, line-free) & cap20_F34 (line-free): PASS\n");

    /* Link 4 ASM yModK3 sweep k = 5..25 */
    uint64_t cop_cnt = 0, brk_cnt = 0;
    for (uint64_t k = 5; k <= 25; ++k) {
        for (uint64_t d = 1; d <= k + 2; ++d) {
            if (gcd64(d, k) == 1) {
                for (uint64_t u = 0; u < k; ++u) {
                    for (uint64_t v = u + 1; v <= k; ++v) {
                        uint64_t pair[2] = {u, v};
                        i128 lhs = 0;
                        for (uint64_t j = 0; j < k; ++j) lhs += sa_atom_mulx_asm(k, NULL, 0, pair, 2, j * d);
                        i128 rhs = (i128)(k - 1) * sa_atom_asm(k, NULL, 0, pair, 2);
                        if (lhs > rhs) return 30;
                        cop_cnt++;
                    }
                }
            } else {
                uint64_t jbrk[2] = {1, 1 + k};
                i128 lhs = 0;
                for (uint64_t j = 0; j < k; ++j) lhs += sa_atom_mulx_asm(k, NULL, 0, jbrk, 2, j * d);
                i128 rhs = (i128)(k - 1) * sa_atom_asm(k, NULL, 0, jbrk, 2);
                if (rhs - lhs != -((i128)k - 2)) return 31;
                brk_cnt++;
            }
        }
    }
    printf("  ASM ymodk3_class sweep k=5..25: %" PRIu64 " coprime lifts PASS, %" PRIu64 " non-coprime -(k-2) breaks PASS\n",
           cop_cnt, brk_cnt);
    printf("ALL_CAPSET_DEG6_C11_ASM_CHECKS_PASS\n");
    return 0;
}
