/*
 * AI-assisted working document, not peer-reviewed.
 * Prepared for the user by claude-opus-5-5 (workflow 2, PL plateau certifier), 2026-11-30 PT.
 *
 * plateau_gen.c -- generator for the bounded-difference upper-bound certificate (k = 3).
 *
 * Objects.  Fix a cutoff D (1 <= D <= 31) and a candidate density p/q.  A window is the
 * last W = 2D bits of a binary word, stored in a uint64 with bit 0 = newest bit and
 * bit W-1 = oldest bit.  Appending a bit b to window s gives ((s << 1) | b) & MASK.
 * Appending b = 0 is always allowed.  Appending b = 1 is allowed iff no step d in 1..D
 * has both earlier positions at distance d and 2d occupied, i.e. bits d-1 and 2d-1 of s.
 * The edge weight is q*b - p.
 *
 * Steps.
 *   1. Breadth-first search from the all-zero window over allowed transitions, with an
 *      open-addressing hash set.  Counts vertices V and edges E.
 *   2. Sort the reachable windows ascending; precompute, for each window v, the indices
 *      of its (at most two) predecessors u with ((u << 1) | (v & 1)) & MASK == v and an
 *      allowed transition.  Recount the edges from the predecessor lists.
 *   3. Synchronous (Jacobi) longest-path relaxation from h = 0:
 *        h_{t+1}[v] = max(h_t[v], max_{u -> v} h_t[u] + q*b - p).
 *      A round with no change is a fixpoint, i.e. h[v] >= h[u] + q*b - p on every edge.
 *      If no fixpoint appears within V + 1 rounds a positive cycle exists (the claim
 *      p/q >= max cycle mean is false).  A smaller --max-rounds cap may be given for
 *      negative tests; then a cycle in the last-improvement pointer graph is extracted,
 *      and its weight is computed explicitly (a positive weight refutes p/q).
 *   4. Write the sorted windows (uint64 little-endian), h (smallest unsigned type that
 *      fits, little-endian) and a deterministic JSON summary.  Timings go to stderr only.
 *
 * Usage: plateau_gen D p q out_prefix [max_rounds]
 *   max_rounds defaults to V + 1.
 * Exit status: 0 converged, 3 not converged (positive cycle found or cap reached),
 *              1/2 errors.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int D, W;
static uint64_t MASK;
static uint64_t FORB[64]; /* FORB[d] = bit (d-1) | bit (2d-1) */

static void die(const char *msg) {
    fprintf(stderr, "error: %s\n", msg);
    exit(2);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die("out of memory");
    return p;
}

static int allow_one(uint64_t s) {
    for (int d = 1; d <= D; d++)
        if ((s & FORB[d]) == FORB[d]) return 0;
    return 1;
}

/* ---------------- hash set of windows (key = window, EMPTY marks a free slot) ------- */
#define EMPTY UINT64_MAX
static uint64_t *tab;
static size_t tab_cap, tab_cnt;

static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static void tab_alloc(size_t cap) {
    tab = (uint64_t *)xmalloc(cap * sizeof(uint64_t));
    for (size_t i = 0; i < cap; i++) tab[i] = EMPTY;
    tab_cap = cap;
}

static int tab_put_raw(uint64_t key) {
    size_t i = (size_t)(mix64(key) & (tab_cap - 1));
    while (tab[i] != EMPTY) {
        if (tab[i] == key) return 0;
        i = (i + 1) & (tab_cap - 1);
    }
    tab[i] = key;
    tab_cnt++;
    return 1;
}

static void tab_grow(void) {
    uint64_t *old = tab;
    size_t old_cap = tab_cap;
    tab_alloc(old_cap * 2);
    tab_cnt = 0;
    for (size_t i = 0; i < old_cap; i++)
        if (old[i] != EMPTY) tab_put_raw(old[i]);
    free(old);
}

static int tab_put(uint64_t key) {
    if ((tab_cnt + 1) * 2 > tab_cap) tab_grow();
    return tab_put_raw(key);
}

/* ---------------- dynamic array of windows ------------------------------------------ */
static uint64_t *st;
static size_t st_n, st_cap;

static void st_push(uint64_t x) {
    if (st_n == st_cap) {
        size_t nc = st_cap ? st_cap * 2 : (size_t)1 << 16;
        uint64_t *ns = (uint64_t *)realloc(st, nc * sizeof(uint64_t));
        if (!ns) die("out of memory (states)");
        st = ns;
        st_cap = nc;
    }
    st[st_n++] = x;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static int64_t find_idx(const uint64_t *a, size_t n, uint64_t key) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (a[mid] < key) lo = mid + 1;
        else hi = mid;
    }
    return (lo < n && a[lo] == key) ? (int64_t)lo : -1;
}

static double secs(clock_t a, clock_t b) { return (double)(b - a) / CLOCKS_PER_SEC; }

static void write_file(const char *path, const void *buf, size_t bytes) {
    FILE *f = fopen(path, "wb");
    if (!f) die("cannot open output file");
    if (bytes && fwrite(buf, 1, bytes, f) != bytes) die("short write");
    if (fclose(f) != 0) die("close failed");
}

int main(int argc, char **argv) {
    if (argc < 5 || argc > 6) {
        fprintf(stderr, "usage: %s D p q out_prefix [max_rounds]\n", argv[0]);
        return 1;
    }
    D = atoi(argv[1]);
    long long p = atoll(argv[2]), q = atoll(argv[3]);
    const char *prefix = argv[4];
    if (D < 1 || D > 31) die("D must be in 1..31");
    if (p < 0 || q < 1 || p > q) die("need 0 <= p <= q, q >= 1");
    W = 2 * D;
    MASK = (W == 64) ? UINT64_MAX : (((uint64_t)1 << W) - 1);
    for (int d = 1; d <= D; d++) FORB[d] = ((uint64_t)1 << (d - 1)) | ((uint64_t)1 << (2 * d - 1));

    clock_t t0 = clock();

    /* 1. BFS from the zero window. */
    tab_alloc((size_t)1 << 16);
    tab_cnt = 0;
    tab_put(0);
    st_push(0);
    uint64_t edges_bfs = 0;
    for (size_t head = 0; head < st_n; head++) {
        uint64_t s = st[head];
        uint64_t t0w = (s << 1) & MASK;
        edges_bfs++;
        if (tab_put(t0w)) st_push(t0w);
        if (allow_one(s)) {
            uint64_t t1w = t0w | 1;
            edges_bfs++;
            if (tab_put(t1w)) st_push(t1w);
        }
    }
    free(tab);
    tab = NULL;
    size_t n = st_n;
    if (n >= (size_t)INT32_MAX) die("too many vertices for int32 indices");
    clock_t t1 = clock();
    fprintf(stderr, "[gen] BFS: V=%zu E=%" PRIu64 " (%.2fs)\n", n, edges_bfs, secs(t0, t1));

    /* 2. Sort, check uniqueness, build predecessor lists. */
    qsort(st, n, sizeof(uint64_t), cmp_u64);
    for (size_t i = 1; i < n; i++)
        if (st[i] <= st[i - 1]) die("duplicate or unsorted window");
    if (st[0] != 0) die("zero window missing");
    int32_t *p0 = (int32_t *)xmalloc(n * sizeof(int32_t));
    int32_t *p1 = (int32_t *)xmalloc(n * sizeof(int32_t));
    uint64_t edges_pred = 0;
    const uint64_t top = (uint64_t)1 << (W - 1);
    for (size_t j = 0; j < n; j++) {
        uint64_t v = st[j], b = v & 1, base = v >> 1;
        uint64_t cand[2] = {base, base | top};
        int32_t res[2] = {-1, -1};
        for (int c = 0; c < 2; c++) {
            int64_t ui = find_idx(st, n, cand[c]);
            if (ui < 0) continue;
            uint64_t u = st[ui];
            if ((((u << 1) | b) & MASK) != v) die("predecessor arithmetic");
            if (b == 1 && !allow_one(u)) continue;
            res[c] = (int32_t)ui;
            edges_pred++;
        }
        p0[j] = res[0];
        p1[j] = res[1];
    }
    if (edges_pred != edges_bfs) die("edge counts differ between BFS and predecessor lists");
    clock_t t2 = clock();
    fprintf(stderr, "[gen] sort+preds: E(preds)=%" PRIu64 " (%.2fs)\n", edges_pred, secs(t1, t2));

    /* 3. Synchronous relaxation. */
    uint64_t max_rounds = (uint64_t)n + 1;
    if (argc == 6) {
        long long mr = atoll(argv[5]);
        if (mr < 1) die("max_rounds must be >= 1");
        if ((uint64_t)mr < max_rounds) max_rounds = (uint64_t)mr;
    }
    int64_t *h = (int64_t *)calloc(n, sizeof(int64_t));
    int64_t *hn = (int64_t *)xmalloc(n * sizeof(int64_t));
    int32_t *ptr = (int32_t *)xmalloc(n * sizeof(int32_t));
    if (!h) die("out of memory (h)");
    for (size_t j = 0; j < n; j++) ptr[j] = -1;
    const int64_t w0 = -(int64_t)p, w1 = (int64_t)q - (int64_t)p;
    uint64_t rounds = 0;
    int converged = 0;
    while (rounds < max_rounds) {
        rounds++;
        size_t changed = 0;
        for (size_t j = 0; j < n; j++) {
            int64_t wt = (st[j] & 1) ? w1 : w0;
            int64_t best = h[j];
            int32_t arg = -1;
            if (p0[j] >= 0) {
                int64_t c = h[p0[j]] + wt;
                if (c > best) { best = c; arg = p0[j]; }
            }
            if (p1[j] >= 0) {
                int64_t c = h[p1[j]] + wt;
                if (c > best) { best = c; arg = p1[j]; }
            }
            hn[j] = best;
            if (arg >= 0) { ptr[j] = arg; changed++; }
        }
        int64_t *tmp = h; h = hn; hn = tmp;
        if (changed == 0) { converged = 1; break; }
    }
    clock_t t3 = clock();
    int64_t hmin = h[0], hmax = h[0];
    for (size_t j = 0; j < n; j++) {
        if (h[j] < hmin) hmin = h[j];
        if (h[j] > hmax) hmax = h[j];
    }
    fprintf(stderr, "[gen] relaxation: rounds=%" PRIu64 " converged=%d hmin=%" PRId64 " hmax=%" PRId64 " (%.2fs)\n",
            rounds, converged, hmin, hmax, secs(t2, t3));

    /* Independent re-check of every edge in the generator itself (forward form). */
    uint64_t viol = 0;
    if (converged) {
        for (size_t j = 0; j < n; j++) {
            int64_t wt = (st[j] & 1) ? w1 : w0;
            if (p0[j] >= 0 && h[j] < h[p0[j]] + wt) viol++;
            if (p1[j] >= 0 && h[j] < h[p1[j]] + wt) viol++;
        }
        if (viol) die("fixpoint violates an edge inequality");
    }

    /* Pointer-graph cycle (only when not converged). */
    char cycle_json[4096];
    strcpy(cycle_json, "null");
    char cycle_path[1024];
    snprintf(cycle_path, sizeof cycle_path, "%s.cycle.txt", prefix);
    if (!converged) {
        uint32_t *mark = (uint32_t *)calloc(n, sizeof(uint32_t));
        if (!mark) die("out of memory (mark)");
        uint32_t stamp = 0;
        int64_t hit = -1;
        for (size_t s0 = 0; s0 < n && hit < 0; s0++) {
            if (mark[s0] || ptr[s0] < 0) continue;
            stamp++;
            int64_t x = (int64_t)s0;
            while (x >= 0 && mark[x] == 0) { mark[x] = stamp; x = ptr[x]; }
            if (x >= 0 && mark[x] == stamp) hit = x;
        }
        if (hit >= 0) {
            /* Collect c_0 = hit, c_{i+1} = ptr[c_i]; edge c_{i+1} -> c_i. */
            size_t k = 0, kc = 1024;
            int32_t *cyc = (int32_t *)xmalloc(kc * sizeof(int32_t));
            int64_t x = hit;
            do {
                if (k == kc) {
                    kc *= 2;
                    int32_t *nc = (int32_t *)realloc(cyc, kc * sizeof(int32_t));
                    if (!nc) die("out of memory (cycle)");
                    cyc = nc;
                }
                cyc[k++] = (int32_t)x;
                x = ptr[x];
            } while (x != hit);
            /* Forward walk c_{k-1} -> ... -> c_0 -> c_{k-1}; appended bit = low bit of target. */
            char *word = (char *)xmalloc(k + 1);
            uint64_t ones = 0;
            for (size_t i = 0; i < k; i++) {
                size_t tgt = (i + 1 < k) ? (k - 2 - i) : (k - 1);
                size_t src = (i + 1 < k) ? (k - 1 - i) : 0;
                uint64_t u = st[cyc[src]], v = st[cyc[tgt]];
                uint64_t b = v & 1;
                if ((((u << 1) | b) & MASK) != v) die("cycle edge arithmetic");
                if (b && !allow_one(u)) die("cycle edge not allowed");
                word[i] = (char)('0' + (int)b);
                ones += b;
            }
            word[k] = 0;
            long long weight = (long long)q * (long long)ones - (long long)p * (long long)k;
            write_file(cycle_path, word, k);
            /* Only the file suffix goes into the summary, so the summary holds no local path. */
            snprintf(cycle_json, sizeof cycle_json,
                     "{\"length\":%zu,\"ones\":%" PRIu64 ",\"weight\":%lld,\"word_file_suffix\":\".cycle.txt\","
                     "\"word\":\"%s\"}",
                     k, ones, weight, (k <= 1024) ? word : "(see word file)");
            fprintf(stderr, "[gen] pointer cycle: length=%zu ones=%" PRIu64 " weight=%lld\n", k, ones, weight);
            free(word);
            free(cyc);
        } else {
            strcpy(cycle_json, "\"none found\"");
        }
        free(mark);
    }

    /* 4. Outputs. */
    char path[1024];
    snprintf(path, sizeof path, "%s.states.u64le", prefix);
    write_file(path, st, n * sizeof(uint64_t)); /* x86-64: native order is little-endian */
    const char *dtype;
    if (hmin >= 0 && hmax <= 255) {
        unsigned char *o = (unsigned char *)xmalloc(n);
        for (size_t j = 0; j < n; j++) o[j] = (unsigned char)h[j];
        snprintf(path, sizeof path, "%s.h.u8", prefix);
        write_file(path, o, n);
        free(o);
        dtype = "u8";
    } else if (hmin >= 0 && hmax <= 65535) {
        uint16_t *o = (uint16_t *)xmalloc(n * sizeof(uint16_t));
        for (size_t j = 0; j < n; j++) o[j] = (uint16_t)h[j];
        snprintf(path, sizeof path, "%s.h.u16le", prefix);
        write_file(path, o, n * sizeof(uint16_t));
        free(o);
        dtype = "u16le";
    } else {
        snprintf(path, sizeof path, "%s.h.i64le", prefix);
        write_file(path, h, n * sizeof(int64_t));
        dtype = "i64le";
    }
    snprintf(path, sizeof path, "%s.summary.json", prefix);
    FILE *f = fopen(path, "wb");
    if (!f) die("cannot write summary");
    fprintf(f,
            "{\"tool\":\"plateau_gen.c\",\"k\":3,\"D\":%d,\"W\":%d,\"p\":%lld,\"q\":%lld,"
            "\"vertices\":%zu,\"edges\":%" PRIu64 ",\"edges_via_predecessors\":%" PRIu64 ","
            "\"max_rounds\":%" PRIu64 ",\"rounds\":%" PRIu64 ",\"converged\":%s,"
            "\"h_zero_window\":%" PRId64 ",\"h_min\":%" PRId64 ",\"h_max\":%" PRId64 ","
            "\"h_dtype\":\"%s\",\"edge_violations_recheck\":%" PRIu64 ",\"positive_cycle\":%s}\n",
            D, W, p, q, n, edges_bfs, edges_pred, max_rounds, rounds, converged ? "true" : "false",
            h[0], hmin, hmax, dtype, viol, cycle_json);
    if (fclose(f) != 0) die("close failed");
    clock_t t4 = clock();
    fprintf(stderr, "[gen] total %.2fs\n", secs(t0, t4));
    free(p0); free(p1); free(h); free(hn); free(ptr); free(st);
    return converged ? 0 : 3;
}
