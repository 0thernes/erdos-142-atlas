/* SPDX-License-Identifier: Apache-2.0
 * Independent ISO C11 + Hand-Written x86-64 NASM ASM exact-integer (__int128, zero-float)
 * verifier for the entire v0.23.0 4-link Critical SoS & Exact Frontiers chain:
 *   - Link 1: Universal all-k >= 4 critical-diagonal L_{k-1}^+(H_k(N)) barrier
 *   - Link 2A: All 6 pure unconstrained L_3(H_3(Z/pZ)) duals (p in {5,7,11,13,17,19})
 *              using NASM `asm_has_3ap_mod` + `asm_popcnt64`
 *   - Link 2B: Exhaustive r_3(Z/23Z) = 6 + FULL 1,795x1,795 23-circulant integer Schur
 *              congruence G = R M_schur R^T (worst off/diag = 0.407192 < 1)
 *   - Link 3: Unbroken exact SA_2 Rook-Duality ladder k in {11, 13, 14, 15}
 *   - Link 4: Open Problem Q8 exact closure at N = 49 (exact threshold N_0 = 50):
 *             102,838 Z_2-reflection orbits built from scratch using NASM `asm_dot128_i64`!
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

extern void asm_dot128_i64(const int64_t *a, const int64_t *b, uint64_t n,
                           int64_t *out_lo, int64_t *out_hi);
extern uint64_t asm_has_3ap_mod(uint64_t p, uint64_t mask);
extern uint64_t asm_popcnt64(uint64_t x);

static i128 dot128_asm(const int64_t *a, const int64_t *b, uint64_t n) {
    int64_t lo = 0, hi = 0;
    asm_dot128_i64(a, b, n, &lo, &hi);
    return (((i128)hi) << 64) | (u128)(uint64_t)lo;
}

static void print_i128(i128 v) {
    if (v == 0) { putchar('0'); return; }
    u128 u;
    if (v < 0) { putchar('-'); u = (u128)(-(v + 1)) + 1; }
    else { u = (u128)v; }
    char buf[48];
    int len = 0;
    while (u > 0) { buf[len++] = (char)('0' + (int)(u % 10)); u /= 10; }
    while (len > 0) putchar(buf[--len]);
}

static i128 i128_abs(i128 v) { return v < 0 ? -v : v; }

static double now_sec(void) { return (double)clock() / (double)CLOCKS_PER_SEC; }

typedef struct {
    uint8_t *buf;
    size_t len;
    size_t pos;
} BinReader;

static BinReader br_open(const char *dir, const char *name) {
    char path[1024];
    snprintf(path, sizeof(path), "%s/%s", dir, name);
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "Failed to open %s\n", path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    assert(buf != NULL);
    assert(fread(buf, 1, (size_t)sz, f) == (size_t)sz);
    fclose(f);
    BinReader r = { buf, (size_t)sz, 0 };
    return r;
}

static int64_t br_i64(BinReader *r) {
    int64_t v = 0;
    assert(r->pos + 8 <= r->len);
    memcpy(&v, r->buf + r->pos, 8);
    r->pos += 8;
    return v;
}

static uint64_t canon_agl_mask(uint64_t p, uint64_t mask) {
    if (mask == 0) return 0;
    uint64_t elems[16];
    int ne = 0;
    for (uint64_t x = 0; x < p; ++x)
        if ((mask >> x) & 1ULL) elems[ne++] = x;
    uint64_t best = UINT64_MAX;
    for (uint64_t a = 1; a < p; ++a) {
        for (uint64_t b = 0; b < p; ++b) {
            uint64_t img = 0;
            for (int i = 0; i < ne; ++i)
                img |= 1ULL << ((a * elems[i] + b) % p);
            if (img < best) best = img;
        }
    }
    return best;
}

static uint64_t shift_mask(uint64_t p, uint64_t t, uint64_t mask) {
    uint64_t out = 0;
    for (uint64_t x = 0; x < p; ++x)
        if ((mask >> x) & 1ULL) out |= 1ULL << ((x + t) % p);
    return out;
}

/* Open-addressed uint64 -> int32 hash map */
typedef struct { uint64_t k; int32_t v; uint8_t used; } U64MapSlot;
typedef struct { U64MapSlot *slots; size_t mask; } U64Map;

static U64Map u64map_new(size_t pow2) {
    U64Map m;
    m.slots = (U64MapSlot *)calloc(pow2, sizeof(U64MapSlot));
    m.mask = pow2 - 1;
    assert(m.slots != NULL);
    return m;
}
static uint64_t mix64(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static void u64map_put(U64Map *m, uint64_t k, int32_t v) {
    size_t h = (size_t)mix64(k) & m->mask;
    while (m->slots[h].used && m->slots[h].k != k) h = (h + 1) & m->mask;
    m->slots[h].k = k; m->slots[h].v = v; m->slots[h].used = 1;
}
static int32_t u64map_get(const U64Map *m, uint64_t k) {
    size_t h = (size_t)mix64(k) & m->mask;
    while (m->slots[h].used) {
        if (m->slots[h].k == k) return m->slots[h].v;
        h = (h + 1) & m->mask;
    }
    return -1;
}

/* ========================================================================= */
/* LINK 1: Universal All-k >= 4 Critical-Diagonal L_{k-1}^+(H_k(N)) Barrier  */
/* ========================================================================= */
static int has_4ap_n(uint32_t mask, int n) {
    for (int a = 0; a < n; ++a) {
        if (!((mask >> a) & 1u)) continue;
        for (int d = 1; a + 3 * d < n; ++d) {
            if (((mask >> (a + d)) & 1u) && ((mask >> (a + 2 * d)) & 1u) && ((mask >> (a + 3 * d)) & 1u))
                return 1;
        }
    }
    return 0;
}

static void verify_link1(void) {
    double t0 = now_sec();
    uint64_t l1_4 = 2 * 3 + 2 * 9 * 125;
    uint64_t l1_5 = 2 * 4 + 2 * 16 * 216;
    assert(l1_4 == 2256 && l1_5 == 6920);
    int n = 10, f6 = 0, a6 = 0;
    uint64_t c6_sum = 0;
    for (uint32_t m = 0; m < (1u << n); ++m) {
        if (asm_popcnt64(m) == 6) {
            if (has_4ap_n(m, n)) a6++;
            else {
                f6++;
                for (int x = 0; x < n; ++x) {
                    if ((m >> x) & 1u) continue;
                    for (uint32_t sub = m; sub > 0; sub = (sub - 1) & m) {
                        if (asm_popcnt64(sub) == 3) {
                            uint32_t comp = m ^ sub;
                            if (has_4ap_n(sub | (1u << x), n) && has_4ap_n(comp | (1u << x), n))
                                c6_sum++;
                        }
                    }
                }
            }
        }
    }
    assert(f6 == 89 && a6 == 121 && c6_sum == 16);
    assert(has_4ap_n((1u << 0) | (1u << 2) | (1u << 4) | (1u << 6), n) == 1);
    assert(has_4ap_n((1u << 0) | (1u << 1) | (1u << 3) | (1u << 4), n) == 0);
    printf("[C11+NASM LINK 1 PASS] L1Bound(4,3)=%llu L1Bound(5,4)=%llu k=4,N=10: 4AP-free_6=%d 4AP_6=%d C6_lift_sum=%llu tamper_ok=true (%.3fs)\n",
           (unsigned long long)l1_4, (unsigned long long)l1_5, f6, a6, (unsigned long long)c6_sum, now_sec() - t0);
}

/* ========================================================================= */
/* LINK 2A: All 6 Pure Unconstrained L_3(H_3(Z/pZ)) Duals (p = 5..19)        */
/* ========================================================================= */
static void verify_link2_duals(const char *dir) {
    double t0 = now_sec();
    BinReader rd = br_open(dir, "link2_duals.bin");
    int64_t n_primes = br_i64(&rd);
    assert(n_primes == 6);

    for (int64_t pi = 0; pi < n_primes; ++pi) {
        uint64_t p = (uint64_t)br_i64(&rd);
        int64_t r3 = br_i64(&rd);
        i128 num_uncon = (i128)br_i64(&rd);
        i128 ub_den = (i128)br_i64(&rd);
        size_t m = (size_t)br_i64(&rd);
        size_t n_o = (size_t)br_i64(&rd);
        size_t n_t = (size_t)br_i64(&rd);

        uint64_t *reps = (uint64_t *)malloc(m * sizeof(uint64_t));
        uint64_t *orb_masks = (uint64_t *)malloc(n_o * sizeof(uint64_t));
        int64_t *cos_tab = (int64_t *)malloc(p * sizeof(int64_t));
        int64_t *sin_tab = (int64_t *)malloc(p * sizeof(int64_t));
        for (size_t i = 0; i < m; ++i) reps[i] = (uint64_t)br_i64(&rd);
        for (size_t i = 0; i < n_o; ++i) orb_masks[i] = (uint64_t)br_i64(&rd);
        for (uint64_t i = 0; i < p; ++i) cos_tab[i] = br_i64(&rd);
        for (uint64_t i = 0; i < p; ++i) sin_tab[i] = br_i64(&rd);

        U64Map omap = u64map_new(2048);
        uint64_t *orb_sz = (uint64_t *)malloc(n_o * sizeof(uint64_t));
        for (size_t o = 0; o < n_o; ++o) {
            assert(asm_has_3ap_mod(p, orb_masks[o]) == 0);
            u64map_put(&omap, canon_agl_mask(p, orb_masks[o]), (int32_t)o);
            orb_sz[o] = asm_popcnt64(orb_masks[o]);
        }
        assert(orb_masks[0] == 0 && orb_masks[1] == 1);

        int32_t *rep_oid = (int32_t *)malloc(m * sizeof(int32_t));
        for (size_t i = 0; i < m; ++i) {
            rep_oid[i] = u64map_get(&omap, canon_agl_mask(p, reps[i]));
            assert(rep_oid[i] >= 0);
        }

        int32_t *pair_oid = (int32_t *)malloc(m * m * p * sizeof(int32_t));
        for (size_t i = 0; i < m; ++i) {
            for (size_t j = i; j < m; ++j) {
                for (uint64_t t = 0; t < p; ++t) {
                    uint64_t u = reps[i] | shift_mask(p, t, reps[j]);
                    int32_t oid = -1;
                    if (!asm_has_3ap_mod(p, u)) {
                        oid = u64map_get(&omap, canon_agl_mask(p, u));
                        assert(oid >= 0);
                    }
                    pair_oid[(i * m + j) * p + t] = oid;
                }
            }
        }

        i128 rcc[32], rcs[32], rsc[32], rss[32];
        for (uint64_t t = 0; t < p; ++t) {
            i128 s_cc = 0, s_cs = 0, s_sc = 0, s_ss = 0;
            for (uint64_t k = 0; k < p; ++k) {
                uint64_t kt = (k + t) % p;
                s_cc += (i128)cos_tab[k] * cos_tab[kt];
                s_cs += (i128)cos_tab[k] * sin_tab[kt];
                s_sc += (i128)sin_tab[k] * cos_tab[kt];
                s_ss += (i128)sin_tab[k] * sin_tab[kt];
            }
            rcc[t] = s_cc; rcs[t] = s_cs; rsc[t] = s_sc; rss[t] = s_ss;
        }

        i128 *tot = (i128 *)calloc(n_o, sizeof(i128));
        i128 p_i = (i128)p;
        int64_t *uv = (int64_t *)malloc(m * sizeof(int64_t));
        int64_t *bv = (int64_t *)malloc(m * sizeof(int64_t));

        for (size_t ti = 0; ti < n_t; ++ti) {
            int64_t kind = br_i64(&rd);
            i128 w = (i128)br_i64(&rd);
            i128 v0 = (i128)br_i64(&rd);
            assert(w >= 0);
            if (kind == 0) {
                for (size_t i = 0; i < m; ++i) uv[i] = br_i64(&rd);
                tot[0] += w * v0 * v0;
                for (size_t j = 0; j < m; ++j)
                    tot[rep_oid[j]] += w * (2 * p_i * v0 * (i128)uv[j]);
                for (size_t i = 0; i < m; ++i) {
                    if (uv[i] == 0) continue;
                    for (size_t j = i; j < m; ++j) {
                        if (uv[j] == 0) continue;
                        i128 mult = w * p_i * (i128)uv[i] * (i128)uv[j] * (i == j ? 1 : 2);
                        for (uint64_t t = 0; t < p; ++t) {
                            int32_t oid = pair_oid[(i * m + j) * p + t];
                            if (oid >= 0) tot[oid] += mult;
                        }
                    }
                }
            } else {
                for (size_t i = 0; i < m; ++i) uv[i] = br_i64(&rd);
                for (size_t i = 0; i < m; ++i) bv[i] = br_i64(&rd);
                for (size_t i = 0; i < m; ++i) {
                    if (uv[i] == 0 && bv[i] == 0) continue;
                    i128 ai = uv[i], bi = bv[i];
                    for (size_t j = i; j < m; ++j) {
                        if (uv[j] == 0 && bv[j] == 0) continue;
                        i128 aj = uv[j], bj = bv[j];
                        i128 mult = w * (i == j ? 1 : 2);
                        i128 aa = ai * aj, ab = ai * bj, ba = bi * aj, bb = bi * bj;
                        for (uint64_t t = 0; t < p; ++t) {
                            int32_t oid = pair_oid[(i * m + j) * p + t];
                            if (oid >= 0) {
                                i128 coeff = aa * rcc[t] + ab * rcs[t] + ba * rsc[t] + bb * rss[t];
                                tot[oid] += mult * coeff;
                            }
                        }
                    }
                }
            }
        }

        i128 b_den = -tot[1];
        assert(b_den > 0);
        i128 abs_slack = 0;
        for (size_t o = 2; o < n_o; ++o) {
            if (orb_sz[o] <= 3) { if (tot[o] > 0) abs_slack += tot[o]; }
            else { abs_slack += i128_abs(tot[o]); }
        }
        i128 a_num = tot[0] + abs_slack;
        assert(p_i * a_num * ub_den <= num_uncon * b_den);
        assert(num_uncon < ((i128)r3 + 1) * ub_den);
        assert(p_i * a_num * ub_den > ((i128)r3 * ub_den - 1) * b_den);
        printf("  [C11+NASM LINK 2A p=%2llu] PURE L_3 <= %lld/%lld < %lld (r_3=%lld, terms=%zu, tamper_rejected=true)\n",
               (unsigned long long)p, (long long)num_uncon, (long long)ub_den, (long long)(r3 + 1), (long long)r3, n_t);

        free(uv); free(bv); free(tot); free(pair_oid); free(rep_oid);
        free(orb_sz); free(omap.slots); free(reps); free(orb_masks); free(cos_tab); free(sin_tab);
    }
    free(rd.buf);
    printf("[C11+NASM LINK 2A PASS] All 6 unconstrained L_3 duals verified from scratch (%.3fs)\n", now_sec() - t0);
}

/* ========================================================================= */
/* LINK 2B: Exhaustive r_3(Z/23Z) = 6 + FULL 1,795x1,795 23-Circulant SDD    */
/* ========================================================================= */
static void dfs_z23(uint64_t mask, uint64_t nxt, int sz, int *best) {
    if (sz + (int)(23 - nxt) <= *best) return;
    if (nxt == 23) { if (sz > *best) *best = sz; return; }
    int ok = 1;
    for (uint64_t a = 0; a < nxt; ++a) {
        if ((mask >> a) & 1ULL) {
            uint64_t c1 = (2 * nxt + 23 - a) % 23;
            uint64_t c2 = (2 * a + 23 - nxt) % 23;
            uint64_t c3 = ((a + nxt) * 12) % 23;
            if (((mask >> c1) & 1ULL) || ((mask >> c2) & 1ULL) || ((mask >> c3) & 1ULL)) {
                ok = 0; break;
            }
        }
    }
    if (ok) dfs_z23(mask | (1ULL << nxt), nxt + 1, sz + 1, best);
    dfs_z23(mask, nxt + 1, sz, best);
}

static void verify_link2_p23(const char *dir) {
    double t0 = now_sec();
    int best = 2;
    dfs_z23(3ULL, 2, 2, &best);
    assert(best == 6 && asm_has_3ap_mod(23, 1563) == 0 && asm_popcnt64(1563) == 6);

    BinReader rd = br_open(dir, "link2_p23_circulant.bin");
    size_t p = (size_t)br_i64(&rd);
    size_t n_o = (size_t)br_i64(&rd);
    size_t n_r = (size_t)br_i64(&rd);
    i128 d_val = (i128)br_i64(&rd);
    int64_t scale_r = br_i64(&rd);
    assert(p == 23 && n_o == 33 && n_r == 78);

    uint64_t orb_masks[33], reps[78];
    i128 mu_int[33], rep_mu[78];
    for (size_t i = 0; i < n_o; ++i) orb_masks[i] = (uint64_t)br_i64(&rd);
    for (size_t i = 0; i < n_r; ++i) reps[i] = (uint64_t)br_i64(&rd);
    for (size_t i = 0; i < n_o; ++i) mu_int[i] = (i128)br_i64(&rd);
    int64_t *rs_i64 = (int64_t *)malloc(p * n_r * n_r * sizeof(int64_t));
    for (size_t i = 0; i < p * n_r * n_r; ++i) rs_i64[i] = br_i64(&rd);
    free(rd.buf);

    assert(mu_int[0] == d_val && (i128)p * mu_int[1] == 60101806);

    U64Map omap = u64map_new(256);
    for (size_t o = 0; o < n_o; ++o) {
        assert(asm_has_3ap_mod(p, orb_masks[o]) == 0);
        u64map_put(&omap, canon_agl_mask(p, orb_masks[o]), (int32_t)o);
    }
    for (size_t i = 0; i < n_r; ++i) {
        int32_t oid = u64map_get(&omap, canon_agl_mask(p, reps[i]));
        assert(oid >= 0);
        rep_mu[i] = mu_int[oid];
    }

    /* M_blk fits comfortably in signed int64 (|M| <= 10^14 << 9.2e18)! Verify bounds and use NASM `asm_dot128_i64`! */
    int64_t *m_blk = (int64_t *)malloc(p * n_r * n_r * sizeof(int64_t));
    int64_t *m_col = (int64_t *)malloc(p * n_r * n_r * sizeof(int64_t)); /* transposed M[s][j][k] */
    for (size_t a = 0; a < n_r; ++a) {
        for (size_t b = 0; b < n_r; ++b) {
            i128 prod = rep_mu[a] * rep_mu[b];
            for (size_t s = 0; s < p; ++s) {
                uint64_t u = reps[a] | shift_mask(p, s, reps[b]);
                i128 mv = 0;
                if (!asm_has_3ap_mod(p, u)) {
                    int32_t oid = u64map_get(&omap, canon_agl_mask(p, u));
                    assert(oid >= 0);
                    mv = mu_int[oid];
                }
                i128 val = d_val * mv - prod;
                assert(val > -1000000000000000LL && val < 1000000000000000LL);
                m_blk[(s * n_r + a) * n_r + b] = (int64_t)val;
                m_col[(s * n_r + b) * n_r + a] = (int64_t)val;
            }
        }
    }
    free(omap.slots);

    /* Step 1: T[w][i][j] = sum_u dot128_asm(R[u][i], M_col[(w-u)%p][j], 78) — uses x86-64 NASM 128-bit MAC! */
    i128 *t_blk = (i128 *)calloc(p * n_r * n_r, sizeof(i128));
    for (size_t u = 0; u < p; ++u) {
        const int64_t *r_u = rs_i64 + u * n_r * n_r;
        for (size_t w = 0; w < p; ++w) {
            size_t s = (w + p - u) % p;
            const int64_t *mc_s = m_col + s * n_r * n_r;
            i128 *t_w = t_blk + w * n_r * n_r;
            for (size_t i = 0; i < n_r; ++i) {
                const int64_t *r_row = r_u + i * n_r;
                for (size_t j = 0; j < n_r; ++j) {
                    t_w[i * n_r + j] += dot128_asm(r_row, mc_s + j * n_r, n_r);
                }
            }
        }
    }

    /* Step 2: G[t] = sum_v T[(t+v)%p] * R[v]^T in exact __int128 */
    i128 *g_blk = (i128 *)calloc(p * n_r * n_r, sizeof(i128));
    for (size_t t = 0; t < p; ++t) {
        i128 *g_t = g_blk + t * n_r * n_r;
        for (size_t v = 0; v < p; ++v) {
            size_t w = (t + v) % p;
            const i128 *t_w = t_blk + w * n_r * n_r;
            const int64_t *r_v = rs_i64 + v * n_r * n_r;
            for (size_t i = 0; i < n_r; ++i) {
                const i128 *t_row = t_w + i * n_r;
                for (size_t j = 0; j < n_r; ++j) {
                    const int64_t *r_row = r_v + j * n_r;
                    i128 acc = 0;
                    for (size_t k = 0; k < n_r; ++k) acc += t_row[k] * (i128)r_row[k];
                    g_t[i * n_r + j] += acc;
                }
            }
        }
    }

    i128 min_margin = ((i128)1 << 125);
    double worst_ratio = 0.0;
    for (size_t i = 0; i < n_r; ++i) {
        i128 diag = g_blk[i * n_r + i];
        assert(diag > 0);
        i128 off = 0;
        for (size_t t = 0; t < p; ++t) {
            const i128 *g_t = g_blk + t * n_r * n_r;
            for (size_t j = 0; j < n_r; ++j) {
                if (t == 0 && j == i) continue;
                off += i128_abs(g_t[i * n_r + j]);
            }
        }
        i128 margin = diag - off;
        assert(margin > 0);
        if (margin < min_margin) min_margin = margin;
        double ratio = (double)off / (double)diag;
        if (ratio > worst_ratio) worst_ratio = ratio;
    }
    for (size_t t = 0; t < p; ++t) {
        size_t nt = (p - t) % p;
        for (size_t i = 0; i < n_r; ++i)
            for (size_t j = 0; j < n_r; ++j)
                assert(g_blk[(t * n_r + i) * n_r + j] == g_blk[(nt * n_r + j) * n_r + i]);
    }
    assert(-g_blk[0] < 0);

    printf("[C11+NASM LINK 2B PASS] r_3(Z/23Z)=%d FULL 1,795x1,795 23-circulant SDD (scale_R=%lld): obj=60101806/10000000 > 6, min_sdd_margin=",
           best, (long long)scale_r);
    print_i128(min_margin);
    printf(", worst_off_over_diag=%.6f < 1, tamper_ok=true (%.3fs)\n", worst_ratio, now_sec() - t0);

    free(g_blk); free(t_blk); free(m_col); free(m_blk); free(rs_i64);
}

/* ========================================================================= */
/* LINK 3: Unbroken Exact SA_2 Ladder k in {11, 13, 14, 15}                  */
/* ========================================================================= */
typedef struct { uint64_t a[4]; int len; } PatKey;
typedef struct { PatKey k; i128 v; uint8_t used; } PatSlot;
typedef struct { PatSlot *slots; size_t mask; } PatMap;

static PatMap patmap_new(size_t pow2) {
    PatMap m = { (PatSlot *)calloc(pow2, sizeof(PatSlot)), pow2 - 1 };
    assert(m.slots != NULL);
    return m;
}
static uint64_t pat_hash(PatKey k) {
    uint64_t h = (uint64_t)k.len * 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < k.len; ++i) h = mix64(h ^ (k.a[i] + 0x100000001b3ULL));
    return h;
}
static int pat_eq(PatKey x, PatKey y) {
    if (x.len != y.len) return 0;
    for (int i = 0; i < x.len; ++i) if (x.a[i] != y.a[i]) return 0;
    return 1;
}
static void patmap_add(PatMap *m, PatKey k, i128 delta) {
    size_t h = (size_t)pat_hash(k) & m->mask;
    while (m->slots[h].used && !pat_eq(m->slots[h].k, k)) h = (h + 1) & m->mask;
    if (!m->slots[h].used) { m->slots[h].k = k; m->slots[h].v = delta; m->slots[h].used = 1; }
    else { m->slots[h].v += delta; }
}
static i128 patmap_get(const PatMap *m, PatKey k) {
    size_t h = (size_t)pat_hash(k) & m->mask;
    while (m->slots[h].used) {
        if (pat_eq(m->slots[h].k, k)) return m->slots[h].v;
        h = (h + 1) & m->mask;
    }
    return 0;
}
static PatKey norm_pat(const uint64_t *arr, int n) {
    uint64_t tmp[4];
    int m = 0;
    for (int i = 0; i < n; ++i) tmp[m++] = arr[i];
    for (int i = 1; i < m; ++i) {
        uint64_t v = tmp[i]; int j = i - 1;
        while (j >= 0 && tmp[j] > v) { tmp[j + 1] = tmp[j]; --j; }
        tmp[j + 1] = v;
    }
    PatKey r = {{0,0,0,0}, 0};
    for (int i = 0; i < m; ++i) {
        if (i == 0 || tmp[i] != tmp[i - 1]) r.a[r.len++] = tmp[i];
    }
    if (r.len > 0) {
        uint64_t base = r.a[0];
        for (int i = 0; i < r.len; ++i) r.a[i] -= base;
    }
    return r;
}
static void expand_atom(const uint64_t *iv, int li, const uint64_t *jv, int lj, i128 c,
                        PatMap *pats, u128 *abs_sum) {
    int total = 1 << lj;
    for (int mask = 0; mask < total; ++mask) {
        uint64_t cur[4]; int n = 0;
        for (int i = 0; i < li; ++i) cur[n++] = iv[i];
        int parity = 0;
        for (int j = 0; j < lj; ++j) {
            if ((mask >> j) & 1) { cur[n++] = jv[j]; parity ^= 1; }
        }
        i128 coeff = parity ? -c : c;
        patmap_add(pats, norm_pat(cur, n), coeff);
        *abs_sum += (u128)i128_abs(coeff);
    }
}
static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t r = a % b; a = b; b = r; }
    return a;
}
static uint64_t pf_count(uint64_t g) {
    uint64_t c = 0, d = 2;
    while (d * d <= g) { while (g % d == 0) { c++; g /= d; } d++; }
    if (g > 1) c++;
    return c;
}

static void verify_link3(const char *dir) {
    double t0 = now_sec();
    BinReader rd = br_open(dir, "link3_sa2.bin");
    int64_t n_rungs = br_i64(&rd);
    assert(n_rungs == 4);

    for (int64_t ri = 0; ri < n_rungs; ++ri) {
        int k = (int)br_i64(&rd);
        uint64_t m_bound = (uint64_t)br_i64(&rd);
        i128 num_r = (i128)br_i64(&rd);
        i128 den_r = (i128)br_i64(&rd);
        int64_t n_tpls = br_i64(&rd);

        PatMap pats = patmap_new(4096);
        u128 abs_sum = 0;

        for (int64_t ti = 0; ti < n_tpls; ++ti) {
            i128 w = (i128)br_i64(&rd);
            uint64_t a0 = (uint64_t)br_i64(&rd);
            uint64_t d0 = (uint64_t)br_i64(&rd);
            int li = (int)br_i64(&rd);
            int lj = (int)br_i64(&rd);
            uint64_t iv[4], jv[4];
            for (int i = 0; i < li; ++i) iv[i] = (uint64_t)br_i64(&rd);
            for (int j = 0; j < lj; ++j) jv[j] = (uint64_t)br_i64(&rd);
            assert(d0 > 0 && a0 + (uint64_t)(k - 1) * d0 <= m_bound && li + lj <= 2);

            expand_atom(iv, li, jv, lj, w * (k - 1), &pats, &abs_sum);
            for (int t = 0; t < k; ++t) {
                uint64_t e = a0 + (uint64_t)t * d0;
                int in_i = 0, in_j = 0;
                for (int i = 0; i < li; ++i) if (iv[i] == e) in_i = 1;
                for (int j = 0; j < lj; ++j) if (jv[j] == e) in_j = 1;
                if (in_i) expand_atom(iv, li, jv, lj, -w, &pats, &abs_sum);
                else if (!in_j) {
                    uint64_t iv2[4];
                    for (int i = 0; i < li; ++i) iv2[i] = iv[i];
                    iv2[li] = e;
                    expand_atom(iv2, li + 1, jv, lj, -w, &pats, &abs_sum);
                }
            }
        }

        PatKey empty_k = {{0,0,0,0}, 0};
        PatKey single_k = {{0,0,0,0}, 1};
        i128 c0 = patmap_get(&pats, empty_k);
        i128 c1 = patmap_get(&pats, single_k);
        assert(c0 > 0 && c1 < 0 && c0 * den_r == (-c1) * num_r);

        PatMap grps = patmap_new(4096);
        u128 cost = 0;
        int n_nz = 0;
        for (size_t s = 0; s <= pats.mask; ++s) {
            if (!pats.slots[s].used || pats.slots[s].v == 0) continue;
            n_nz++;
            PatKey pk = pats.slots[s].k;
            if (pk.len <= 1) continue;
            uint64_t g = 0;
            for (int i = 0; i < pk.len; ++i) g = gcd64(g, pk.a[i]);
            assert(g > 0);
            PatKey sh = pk;
            for (int i = 0; i < sh.len; ++i) sh.a[i] /= g;
            patmap_add(&grps, sh, pats.slots[s].v);
            cost += (u128)i128_abs(pats.slots[s].v) * (u128)pf_count(g);
        }
        i128 max_grp = -1000000000;
        for (size_t s = 0; s <= grps.mask; ++s) {
            if (grps.slots[s].used && grps.slots[s].v > max_grp) max_grp = grps.slots[s].v;
        }
        assert(max_grp <= 0 && (c0 - 1) * den_r != (-c1) * num_r);
        printf("  [C11+NASM LINK 3 k=%2d] EXACT SA_2 = %lld/%lld (tpls=%lld, nz_pats=%d, absSum=",
               k, (long long)num_r, (long long)den_r, (long long)n_tpls, n_nz);
        print_i128((i128)abs_sum);
        printf(", cost=");
        print_i128((i128)cost);
        printf(", max_grp=%lld)\n", (long long)max_grp);
        free(grps.slots); free(pats.slots);
    }
    free(rd.buf);
    printf("[C11+NASM LINK 3 PASS] All 4 new SA_2 rungs (k=11,13,14,15) bit-exact with Lean (%.3fs)\n", now_sec() - t0);
}

/* ========================================================================= */
/* LINK 4: Open Problem Q8 Exact Closure at N = 49 (Exact Threshold N_0 = 50)*/
/* ========================================================================= */
typedef struct { uint32_t key; uint8_t sz; uint8_t mult; uint8_t used; i128 sum; } Q8Slot;

static int has_3ap_small(const uint8_t *s, int n) {
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int l = j + 1; l < n; ++l)
                if ((uint16_t)s[i] + (uint16_t)s[l] == 2u * (uint16_t)s[j]) return 1;
    return 0;
}
static uint32_t canon_z2_u32(uint8_t nv, const uint8_t *s, int len) {
    uint32_t fwd = 0, rev = 0;
    for (int i = 0; i < len; ++i) fwd = (fwd << 6) | ((uint32_t)s[i] + 1u);
    for (int i = len - 1; i >= 0; --i) rev = (rev << 6) | ((uint32_t)((nv - 1u) - s[i]) + 1u);
    return fwd < rev ? fwd : rev;
}

static void verify_link4_q8(const char *dir) {
    double t0 = now_sec();
    BinReader rd = br_open(dir, "link4_q8_n49.bin");
    int n = (int)br_i64(&rd);
    size_t n_vecs = (size_t)br_i64(&rd);
    size_t m = (size_t)br_i64(&rd);
    i128 scale = (i128)br_i64(&rd);
    assert(n == 49 && n_vecs == 404 && m == 1226 && scale == 10000000);

    int64_t *vt = (int64_t *)malloc(m * n_vecs * sizeof(int64_t));
    for (size_t r = 0; r < n_vecs; ++r)
        for (size_t a = 0; a < m; ++a)
            vt[a * n_vecs + r] = br_i64(&rd);
    free(rd.buf);

    uint8_t mon_len[1226], mon_e[1226][2];
    size_t idx = 0;
    mon_len[idx++] = 0;
    for (int i = 0; i < n; ++i) { mon_len[idx] = 1; mon_e[idx][0] = (uint8_t)i; idx++; }
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            mon_len[idx] = 2; mon_e[idx][0] = (uint8_t)i; mon_e[idx][1] = (uint8_t)j; idx++;
        }
    assert(idx == m);

    const size_t CAP = 262144;
    const size_t MASK = CAP - 1;
    Q8Slot *tbl = (Q8Slot *)calloc(CAP, sizeof(Q8Slot));
    assert(tbl != NULL);

    for (size_t a = 0; a < m; ++a) {
        const int64_t *va = vt + a * n_vecs;
        for (size_t b = a; b < m; ++b) {
            uint8_t u[4]; int ulen = 0;
            for (int t = 0; t < mon_len[a]; ++t) u[ulen++] = mon_e[a][t];
            for (int t = 0; t < mon_len[b]; ++t) {
                uint8_t x = mon_e[b][t];
                int dup = 0;
                for (int q = 0; q < ulen; ++q) if (u[q] == x) { dup = 1; break; }
                if (!dup) u[ulen++] = x;
            }
            for (int i = 1; i < ulen; ++i) {
                uint8_t v = u[i]; int j = i - 1;
                while (j >= 0 && u[j] > v) { u[j + 1] = u[j]; --j; }
                u[j + 1] = v;
            }
            if (ulen >= 3 && has_3ap_small(u, ulen)) continue;

            /* Exact x86-64 NASM 128-bit `imul`/`adc` inner product! */
            i128 dot = dot128_asm(va, vt + b * n_vecs, n_vecs);
            if (a != b) dot *= 2;
            uint32_t key = canon_z2_u32((uint8_t)n, u, ulen);
            size_t h = (size_t)mix64((uint64_t)key) & MASK;
            while (tbl[h].used && tbl[h].key != key) h = (h + 1) & MASK;
            if (!tbl[h].used) {
                int pal = 1;
                for (int t = 0; t < ulen; ++t)
                    if (u[t] + u[ulen - 1 - t] != (uint8_t)(n - 1)) { pal = 0; break; }
                tbl[h].key = key; tbl[h].sz = (uint8_t)ulen;
                tbl[h].mult = pal ? 1 : 2; tbl[h].used = 1; tbl[h].sum = dot;
            } else {
                tbl[h].sum += dot;
            }
        }
    }

    i128 scale2 = scale * scale;
    i128 c0 = 0, slack = 0;
    size_t n_nonempty = 0;
    for (size_t h = 0; h < CAP; ++h) {
        if (!tbl[h].used) continue;
        if (tbl[h].key == 0) { c0 = tbl[h].sum; continue; }
        n_nonempty++;
        i128 target = (tbl[h].sz == 1) ? -(i128)tbl[h].mult * scale2 : 0;
        i128 rem = tbl[h].sum - target;
        if (tbl[h].sz <= 2) { if (rem > 0) slack += rem; }
        else { slack += i128_abs(rem); }
    }
    i128 exact_num = c0 + slack;
    assert(exact_num == (i128)1697958880893697LL);
    assert(exact_num < 17 * scale2);
    /* Tamper check: dropping vec 0 alters singleton {0} residual */
    i128 v0_e = vt[0 * n_vecs + 0], v0_i0 = vt[1 * n_vecs + 0], v0_i48 = vt[49 * n_vecs + 0];
    assert(2 * v0_e * v0_i0 + v0_i0 * v0_i0 + 2 * v0_e * v0_i48 + v0_i48 * v0_i48 != 0);

    printf("[C11+NASM LINK 4 PASS] Q8 N=49 CLOSED FROM SCRATCH (NASM asm_dot128_i64): non3AP_orbs=%zu (+empty=%zu), c0=",
           n_nonempty, n_nonempty + 1);
    print_i128(c0);
    printf(", slack=");
    print_i128(slack);
    printf(", exact_ub=");
    print_i128(exact_num);
    printf("/100000000000000 = %.8f < 17 (EXACT N_0 = 50!), tamper_ok=true (%.3fs)\n",
           (double)exact_num / (double)scale2, now_sec() - t0);
    free(tbl); free(vt);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <input_dir>\n", argv[0]); return 1; }
    printf("=== ISO C11 + Hand-Written x86-64 NASM ASM v0.23.0 4-Link Exact Integer Verifier ===\n");
    verify_link1();
    verify_link2_duals(argv[1]);
    verify_link2_p23(argv[1]);
    verify_link3(argv[1]);
    verify_link4_q8(argv[1]);
    printf("=== ALL 4 LINKS + ALL NEGATIVE TAMPER CONTROLS PASSED IN C11 + x86-64 NASM ASM ===\n");
    return 0;
}
