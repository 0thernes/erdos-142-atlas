/*
 * rk_exact.c -- exact values of r_k(N) (largest k-AP-free subset of {1..N})
 * by bitset branch-and-bound.  Part of the Erdos #142 computational dossier.
 *
 * Build (WinLibs mingw64 gcc 16.1):
 *   gcc -O3 -march=native -fopenmp -Wa,-muse-unaligned-vector-move -o rk_exact.exe rk_exact.c
 *   (the -Wa flag avoids a MinGW AVX stack-alignment segfault at -O3 -march=native)
 *
 * Modes
 *   rk_exact dec   k nmax per_n_limit_s total_limit_s [threads]
 *       Decide r_k(n) for n = 1..nmax incrementally.  Uses ONLY values it has
 *       itself computed (never OEIS) as bounds.  Prints one CSV row per n:
 *       k,n,r,status,nodes,seconds,witness
 *       status: BASE (n<k), PRE (subadditivity shortcut proves r(n)=r(n-1)),
 *               SAT (a witness of size r(n-1)+1 was found and re-verified),
 *               UNSAT (exhaustive search: no set of size r(n-1)+1 exists),
 *               TIMEOUT (search aborted -- value unknown; run stops).
 *   rk_exact count k nmax per_n_limit_s total_limit_s [threads [nstart]]
 *       First decides r_k(n) as above, then for every n<=nmax enumerates ALL
 *       k-AP-free subsets of [1..n] of size r_k(n) (no endpoint forcing, no
 *       symmetry breaking) and classifies them into reflection orbits x->n+1-x.
 *       Prints: COUNT,k,n,r,nsets,norbits,nselfsym,status,nodes,seconds,reps
 *
 * Search (decision for n, T = r(n-1)+1).  A set of size T in [1..n] must
 * contain 1 and n (else it lies in an interval of length n-1).  Positions are
 * 0..n-1; 0 and n-1 are forced.  Elements are added in increasing order.
 *   * forb  = positions that would complete a k-AP whose other k-1 terms are
 *             already selected (k=3: reflections 2y-s, via a reversed bitset).
 *   * bound 1: after choosing y with c+1 elements in [0,y], the interval
 *             (y,n-1] (length n-1-y) holds at most r(n-1-y)            [ymax]
 *   * bound 2 (free scan): for every free position z>y, the count in (y,n-1]
 *             is <= #free(y,z) + r(n-z);  also <= #free + [forced n-1].
 *   * symmetry: reflection maps solutions to solutions, so one may require
 *             |A cap L| >= |A cap R| with L = {v : 2v < n-1}.
 *   * PRE: if r(a)+r(n-a) < T for some a, then r(n) = r(n-1) (subadditivity).
 * Every SAT witness is re-checked by an independent O(T^2 k) routine.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

#define MAXN 256
#define W 4
typedef struct { uint64_t w[W]; } bs;

static bs PRE_MASK[MAXN + 1];      /* PRE_MASK[i] = bits 0..i-1 */

static inline bs bz(void) { bs r; memset(&r, 0, sizeof r); return r; }
static inline int bget(const bs *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline void bset(bs *a, int i) { a->w[i >> 6] |= 1ULL << (i & 63); }
static inline bs bor(bs a, bs b) { for (int i = 0; i < W; i++) a.w[i] |= b.w[i]; return a; }
static inline bs bandnot(bs a, bs b) { for (int i = 0; i < W; i++) a.w[i] &= ~b.w[i]; return a; }
static inline bs bmask(int lo, int hi) { /* inclusive; empty if hi<lo */
    if (hi < lo) return bz();
    bs r = PRE_MASK[hi + 1];
    return bandnot(r, PRE_MASK[lo]);
}
static inline bs bshl(bs a, int s) {
    bs r = bz();
    if (s >= 256) return r;
    int q = s >> 6, b = s & 63;
    if (b == 0) { for (int i = W - 1; i >= q; i--) r.w[i] = a.w[i - q]; }
    else {
        for (int i = W - 1; i > q; i--) r.w[i] = (a.w[i - q] << b) | (a.w[i - q - 1] >> (64 - b));
        r.w[q] = a.w[0] << b;
    }
    return r;
}
static inline bs bshr(bs a, int s) {
    bs r = bz();
    if (s >= 256) return r;
    int q = s >> 6, b = s & 63;
    if (b == 0) { for (int i = 0; i + q < W; i++) r.w[i] = a.w[i + q]; }
    else {
        for (int i = 0; i + q + 1 < W; i++) r.w[i] = (a.w[i + q] >> b) | (a.w[i + q + 1] << (64 - b));
        r.w[W - 1 - q] = a.w[W - 1] >> b;
    }
    return r;
}
static inline int bpop(bs a) { int p = 0; for (int i = 0; i < W; i++) p += __builtin_popcountll(a.w[i]); return p; }

typedef struct {
    int k, n, T, forced, symm, hl, needL, gen_depth;
    int rr[MAXN + 2];    /* rr[len] = r_k(len), len = 0..n-1 (and n in count mode) */
    int lmin[MAXN + 2];  /* lmin[j] = min len with rr[len] >= j  (INF = 10000) */
} Params;

typedef struct { bs forb, sel, rev; int x, c, depth; } Node;

typedef struct {
    const Params *P;
    uint64_t nodes;
    int gen_mode;
    Node *tasks; size_t ntasks, cap;
    bs *sols; size_t nsols, scap;
    double t0, tlimit;
} Ctx;

static volatile int g_stop = 0, g_timeout = 0, g_found = 0;
static bs g_witness;

static void push_task(Ctx *cx, Node nd) {
    if (cx->ntasks == cx->cap) {
        cx->cap = cx->cap ? cx->cap * 2 : 1024;
        cx->tasks = (Node *)realloc(cx->tasks, cx->cap * sizeof(Node));
        if (!cx->tasks) { fprintf(stderr, "oom\n"); exit(1); }
    }
    cx->tasks[cx->ntasks++] = nd;
}
static void push_sol(Ctx *cx, bs s) {
    if (cx->nsols == cx->scap) {
        cx->scap = cx->scap ? cx->scap * 2 : 256;
        cx->sols = (bs *)realloc(cx->sols, cx->scap * sizeof(bs));
        if (!cx->sols) { fprintf(stderr, "oom\n"); exit(1); }
    }
    cx->sols[cx->nsols++] = s;
}

/* independent checker: is the set (bitset over 0..n-1) k-AP-free? */
static int is_kfree(bs s, int n, int k) {
    int el[MAXN], m = 0;
    for (int i = 0; i < n; i++) if (bget(&s, i)) el[m++] = i;
    for (int a = 0; a < m; a++)
        for (int b = a + 1; b < m; b++) {
            int d = el[b] - el[a], ok = 1;
            for (int j = 2; j < k; j++) {
                int p = el[a] + j * d;
                if (p >= n || !bget(&s, p)) { ok = 0; break; }
            }
            if (ok) return 0;
        }
    return 1;
}

static void dfs(Ctx *cx, int x, int c, bs forb, bs sel, bs rev, int depth) {
    const Params *P = cx->P;
    if (g_stop) return;
    cx->nodes++;
    if ((cx->nodes & 0x3FFFF) == 0) {
        if (omp_get_wtime() - cx->t0 > cx->tlimit) { g_timeout = 1; g_stop = 1; return; }
    }
    if (cx->gen_mode && depth == P->gen_depth) {
        Node nd; nd.forb = forb; nd.sel = sel; nd.rev = rev; nd.x = x; nd.c = c; nd.depth = depth;
        push_task(cx, nd);
        return;
    }
    const int n = P->n, T = P->T, k = P->k, forced = P->forced;
    const int E = T - c - 1;                 /* needed in (y, n-1] after choosing y */
    const int doneE = forced ? 1 : 0;
    if (E < doneE) return;
    const int top = forced ? n - 2 : n - 1;  /* last freely selectable position */
    int ymax = n - 1 - P->lmin[E];
    if (ymax > top) ymax = top;
    if (P->symm && c < P->needL) {
        int lim = P->hl - 1 - P->lmin[P->needL - c - 1];
        if (lim < ymax) ymax = lim;
    }
    if (ymax <= x) return;
    bs cand = bandnot(bandnot(bmask(x + 1, ymax), forb), sel);
    for (int wi = 0; wi < W; wi++) {
        uint64_t v = cand.w[wi];
        while (v) {
            int y = wi * 64 + __builtin_ctzll(v);
            v &= v - 1;
            if (g_stop) return;
            if (forced && k > 3) {           /* would y complete a k-AP ending at the forced n-1? */
                int d = n - 1 - y, bad = 1;
                for (int j = 1; j <= k - 2; j++) {
                    int p = y - j * d;
                    if (p < 0 || !bget(&sel, p)) { bad = 0; break; }
                }
                if (bad) continue;
            }
            bs sel2 = sel; bset(&sel2, y);
            if (E == doneE) {                /* complete solution */
                bs sol = sel2;
                if (forced) bset(&sol, n - 1);
                if (forced) {
                    #pragma omp critical(found)
                    { if (!g_found) { g_found = 1; g_witness = sol; } }
                    g_stop = 1;
                    return;
                } else {
                    push_sol(cx, sol);
                    continue;
                }
            }
            bs rev2 = rev; bset(&rev2, 255 - y);
            bs forb2 = forb;
            if (k == 3) {
                int sh = 2 * y - 255;
                bs refl = sh >= 0 ? bshl(rev, sh) : bshr(rev, -sh);
                forb2 = bor(forb2, refl);
                if (forced && ((y + n - 1) & 1) == 0) bset(&forb2, (y + n - 1) >> 1);
            } else {
                for (int wj = 0; wj < W; wj++) {
                    uint64_t u = sel.w[wj];
                    while (u) {
                        int s = wj * 64 + __builtin_ctzll(u);
                        u &= u - 1;
                        int d = y - s, t = y + d;
                        if (t > top) continue;
                        int ok = 1;
                        for (int j = 2; j <= k - 2; j++) {
                            int p = y - j * d;
                            if (p < 0 || !bget(&sel, p)) { ok = 0; break; }
                        }
                        if (ok) bset(&forb2, t);
                    }
                }
            }
            /* bound 2: free scan */
            {
                const int need = E;
                int pr = 0;
                if (y >= top) {
                    if ((forced ? 1 : 0) < need) pr = 1;
                } else {
                    bs Fr = bandnot(bmask(y + 1, top), forb2);
                    int i = 0, stopped = 0;
                    for (int wz = 0; wz < W && !pr && !stopped; wz++) {
                        uint64_t f = Fr.w[wz];
                        while (f) {
                            int z = wz * 64 + __builtin_ctzll(f);
                            f &= f - 1;
                            if (i >= need) { stopped = 1; break; }
                            if (i + P->rr[n - z] < need) { pr = 1; break; }
                            i++;
                        }
                    }
                    if (!pr && !stopped && i + (forced ? 1 : 0) < need) pr = 1;
                }
                if (pr) continue;
            }
            dfs(cx, y, c + 1, forb2, sel2, rev2, depth + 1);
        }
    }
}

static void set_params(Params *P, int k, int n, int T, int forced, const int *r) {
    memset(P, 0, sizeof *P);
    P->k = k; P->n = n; P->T = T; P->forced = forced;
    int known = forced ? n - 1 : n;  /* lengths with known r */
    for (int l = 0; l <= known; l++) P->rr[l] = r[l];
    for (int j = 0; j <= MAXN + 1; j++) {
        P->lmin[j] = 10000;
        for (int l = 0; l <= known; l++) if (P->rr[l] >= j) { P->lmin[j] = l; break; }
    }
    P->hl = n / 2;                      /* number of v with 2v < n-1, i.e. v <= (n-2)/2 */
    /* positions v with 2v < n-1:  v < (n-1)/2  -> count = ceil((n-1)/2) = n/2 (integer div) */
    if (forced) {
        P->symm = 1;
        if (n % 2 == 1) P->needL = (T - 1 + 1) / 2;   /* ceil((T-1)/2) */
        else            P->needL = (T + 1) / 2;       /* ceil(T/2) */
    }
}

static int nthreads_g = 24;

/* returns 1 = SAT, 0 = UNSAT, -1 = timeout; nodes out */
static int run_search(Params *P, double tlimit, uint64_t *nodes_out, size_t *nsols_out, bs **sols_out) {
    g_stop = 0; g_timeout = 0; g_found = 0;
    double t0 = omp_get_wtime();
    Ctx gen; memset(&gen, 0, sizeof gen);
    gen.P = P; gen.gen_mode = 1; gen.t0 = t0; gen.tlimit = tlimit;
    bs sel = bz(), rev = bz(), forb = bz();
    int x, c;
    if (P->forced) {
        bset(&sel, 0); bset(&rev, 255);
        if (P->k == 3 && ((P->n - 1) % 2 == 0)) bset(&forb, (P->n - 1) / 2);
        x = 0; c = 1;
    } else { x = -1; c = 0; }
    /* adaptive task generation */
    int D = 1;
    uint64_t gen_nodes = 0;
    for (;;) {
        P->gen_depth = D;
        gen.ntasks = 0; gen.nodes = 0;
        gen.nsols = 0;
        dfs(&gen, x, c, forb, sel, rev, 0);
        gen_nodes += gen.nodes;
        if (g_stop) break;
        if (gen.ntasks >= (size_t)(200 * nthreads_g) || D >= 14 || gen.ntasks == 0) break;
        D++;
    }
    uint64_t total_nodes = gen_nodes;
    size_t tot_sols = gen.nsols;
    bs *allsols = NULL; size_t cap_all = 0;
    if (gen.nsols) { cap_all = gen.nsols; allsols = (bs *)malloc(cap_all * sizeof(bs)); memcpy(allsols, gen.sols, gen.nsols * sizeof(bs)); }
    if (!g_stop && gen.ntasks > 0) {
        int nt = nthreads_g;
        Ctx *cxs = (Ctx *)calloc(nt, sizeof(Ctx));
        for (int i = 0; i < nt; i++) { cxs[i].P = P; cxs[i].gen_mode = 0; cxs[i].t0 = t0; cxs[i].tlimit = tlimit; }
        long long ntask = (long long)gen.ntasks;
        #pragma omp parallel for schedule(dynamic, 1) num_threads(nt)
        for (long long i = 0; i < ntask; i++) {
            Ctx *cx = &cxs[omp_get_thread_num()];
            if (g_stop) continue;
            Node *t = &gen.tasks[i];
            dfs(cx, t->x, t->c, t->forb, t->sel, t->rev, t->depth);
        }
        for (int i = 0; i < nt; i++) {
            total_nodes += cxs[i].nodes;
            if (cxs[i].nsols) {
                allsols = (bs *)realloc(allsols, (tot_sols + cxs[i].nsols) * sizeof(bs));
                memcpy(allsols + tot_sols, cxs[i].sols, cxs[i].nsols * sizeof(bs));
                tot_sols += cxs[i].nsols;
            }
            free(cxs[i].sols); free(cxs[i].tasks);
        }
        free(cxs);
    }
    free(gen.tasks); free(gen.sols);
    *nodes_out = total_nodes;
    if (nsols_out) *nsols_out = tot_sols;
    if (sols_out) *sols_out = allsols; else free(allsols);
    if (g_found) return 1;
    if (g_timeout) return -1;
    return 0;
}

static void print_set(FILE *f, bs s, int n) {
    int first = 1;
    for (int i = 0; i < n; i++) if (bget(&s, i)) { fprintf(f, first ? "%d" : " %d", i + 1); first = 0; }
}

static bs reflect_set(bs s, int n) {
    bs r = bz();
    for (int i = 0; i < n; i++) if (bget(&s, i)) bset(&r, n - 1 - i);
    return r;
}
static int bcmp_(bs a, bs b) {
    for (int i = W - 1; i >= 0; i--) { if (a.w[i] < b.w[i]) return -1; if (a.w[i] > b.w[i]) return 1; }
    return 0;
}
static int cmp_bs(const void *a, const void *b) { return bcmp_(*(const bs *)a, *(const bs *)b); }

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: %s dec|count k nmax per_n_limit total_limit [threads]\n", argv[0]);
        return 1;
    }
    for (int i = 0; i <= MAXN; i++) {
        bs m = bz();
        for (int j = 0; j < i; j++) bset(&m, j);
        PRE_MASK[i] = m;
    }
    const char *mode = argv[1];
    int k = atoi(argv[2]), nmax = atoi(argv[3]);
    double per_n = atof(argv[4]), total = atof(argv[5]);
    if (argc > 6) nthreads_g = atoi(argv[6]);
    if (nmax > MAXN - 2) nmax = MAXN - 2;
    int count_mode = strcmp(mode, "count") == 0;
    static int r[MAXN + 2];
    r[0] = 0;
    double T0 = omp_get_wtime();
    int ndone = 0;
    if (!count_mode) printf("k,n,r,status,nodes,seconds,witness\n");
    for (int n = 1; n <= nmax; n++) {
        double t1 = omp_get_wtime();
        if (n < k) {
            r[n] = n;
            if (!count_mode) printf("%d,%d,%d,BASE,0,0.000,\n", k, n, r[n]);
            ndone = n; continue;
        }
        int T = r[n - 1] + 1;
        /* subadditivity shortcut */
        int pre = 0;
        for (int a = 1; a < n; a++) if (r[a] + r[n - a] < T) { pre = 1; break; }
        if (pre) {
            r[n] = r[n - 1];
            if (!count_mode) printf("%d,%d,%d,PRE,0,0.000,\n", k, n, r[n]);
            fflush(stdout); ndone = n; continue;
        }
        double remaining = total - (omp_get_wtime() - T0);
        double lim = per_n < remaining ? per_n : remaining;
        if (lim <= 0) break;
        Params P; set_params(&P, k, n, T, 1, r);
        uint64_t nodes = 0;
        int res = run_search(&P, lim, &nodes, NULL, NULL);
        double dt = omp_get_wtime() - t1;
        if (res == 1) {
            bs w = g_witness;
            if (bpop(w) != T || !is_kfree(w, n, k)) {
                printf("%d,%d,-1,WITNESS_CHECK_FAILED,%llu,%.3f,\n", k, n, (unsigned long long)nodes, dt);
                fflush(stdout); return 2;
            }
            r[n] = T;
            if (!count_mode) { printf("%d,%d,%d,SAT,%llu,%.3f,", k, n, r[n], (unsigned long long)nodes, dt); print_set(stdout, w, n); printf("\n"); }
        } else if (res == 0) {
            r[n] = T - 1;
            if (!count_mode) printf("%d,%d,%d,UNSAT,%llu,%.3f,\n", k, n, r[n], (unsigned long long)nodes, dt);
        } else {
            if (!count_mode) printf("%d,%d,-1,TIMEOUT,%llu,%.3f,\n", k, n, (unsigned long long)nodes, dt);
            fflush(stdout);
            break;
        }
        fflush(stdout);
        ndone = n;
    }
    if (count_mode) {
        int nstart = argc > 7 ? atoi(argv[7]) : 1;   /* optional: first n to count */
        if (nstart < 1) nstart = 1;
        printf("COUNT,k,n,r,nsets,norbits,nselfsym,status,nodes,seconds,orbit_representatives\n");
        for (int n = nstart; n <= ndone; n++) {
            double t1 = omp_get_wtime();
            double remaining = total - (omp_get_wtime() - T0);
            double lim = per_n < remaining ? per_n : remaining;
            if (lim <= 0) break;
            Params P; set_params(&P, k, n, r[n], 0, r);
            uint64_t nodes = 0; size_t ns = 0; bs *sols = NULL;
            int res = run_search(&P, lim, &nodes, &ns, &sols);
            double dt = omp_get_wtime() - t1;
            if (res == -1) { printf("COUNT,%d,%d,%d,-1,-1,-1,TIMEOUT,%llu,%.3f,\n", k, n, r[n], (unsigned long long)nodes, dt); free(sols); break; }
            /* verify each solution, canonicalize */
            int bad = 0;
            bs *canon = (bs *)malloc((ns ? ns : 1) * sizeof(bs));
            size_t nself = 0;
            for (size_t i = 0; i < ns; i++) {
                if (bpop(sols[i]) != r[n] || !is_kfree(sols[i], n, k)) bad = 1;
                bs rf = reflect_set(sols[i], n);
                int cmpv = bcmp_(sols[i], rf);
                if (cmpv == 0) nself++;
                canon[i] = cmpv <= 0 ? sols[i] : rf;
            }
            /* duplicates check on raw solutions */
            qsort(sols, ns, sizeof(bs), cmp_bs);
            for (size_t i = 1; i < ns; i++) if (bcmp_(sols[i], sols[i - 1]) == 0) bad = 2;
            qsort(canon, ns, sizeof(bs), cmp_bs);
            size_t norb = 0;
            for (size_t i = 0; i < ns; i++) if (i == 0 || bcmp_(canon[i], canon[i - 1]) != 0) canon[norb++] = canon[i];
            printf("COUNT,%d,%d,%d,%zu,%zu,%zu,%s,%llu,%.3f,", k, n, r[n], ns, norb, nself,
                   bad ? (bad == 2 ? "DUPLICATE" : "CHECK_FAILED") : "OK", (unsigned long long)nodes, dt);
            size_t show = norb < 8 ? norb : 8;
            for (size_t i = 0; i < show; i++) { if (i) printf(" | "); print_set(stdout, canon[i], n); }
            if (norb > show) printf(" | ...");
            printf("\n");
            fflush(stdout);
            free(canon); free(sols);
        }
    }
    fprintf(stderr, "total seconds %.3f\n", omp_get_wtime() - T0);
    return 0;
}
