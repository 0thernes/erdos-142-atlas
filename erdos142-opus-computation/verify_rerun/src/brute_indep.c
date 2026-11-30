/* brute_indep.c -- independent (verifier-written) brute force for r_k(N) and for the
 * number of maximum k-AP-free subsets of [1..N] and of self-symmetric ones.
 * Deliberately simple and unrelated to rk_exact.c: plain arrays, elements added in
 * increasing order, a new element x is rejected iff it is the LAST term of a k-AP
 * whose other terms are already chosen; the only pruning is
 *     count + r(len of remaining interval) >= target,
 * using values r computed earlier by this same program.
 * Usage: brute_indep k nmax_dec nmax_count
 * Output CSV: k,n,r,nsets,nselfsym,norbits  (nsets=-1 if n > nmax_count)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int K, N, target, r[300];
static unsigned char in_set[300];
static int elems[300], cnt;
static long long nsets, nself;
static int found, count_mode;

static int completes_ap(int x) {
    /* x would be the last term: AP x-(K-1)d, ..., x-d, x with all earlier terms in set */
    for (int i = cnt - 1; i >= 0; i--) {
        int d = x - elems[i];
        if (x - (K - 1) * d < 1) break;    /* d only grows as i decreases */
        int ok = 1;
        for (int j = 2; j <= K - 1; j++) if (!in_set[x - j * d]) { ok = 0; break; }
        if (ok) return 1;
    }
    return 0;
}

static void dfs(int pos) {           /* decide positions pos..N */
    if (found && !count_mode) return;
    if (cnt == target) {
        if (count_mode) {
            nsets++;
            int sym = 1;
            for (int i = 0; i < cnt; i++) if (!in_set[N + 1 - elems[i]]) { sym = 0; break; }
            nself += sym;
        } else found = 1;
        return;
    }
    if (pos > N) return;
    if (cnt + r[N - pos + 1] < target) return;
    /* include pos */
    if (!completes_ap(pos)) {
        in_set[pos] = 1; elems[cnt++] = pos;
        dfs(pos + 1);
        cnt--; in_set[pos] = 0;
    }
    /* exclude pos */
    if (cnt + r[N - pos] >= target) dfs(pos + 1);
}

int main(int argc, char **argv) {
    K = atoi(argv[1]);
    int nmax = atoi(argv[2]);
    int nmaxc = atoi(argv[3]);
    r[0] = 0;
    printf("k,n,r,nsets,nselfsym,norbits\n");
    for (N = 1; N <= nmax; N++) {
        memset(in_set, 0, sizeof in_set); cnt = 0;
        r[N] = r[N - 1] + 1;           /* provisional upper bound for the interval bound */
        target = r[N - 1] + 1; found = 0; count_mode = 0;
        dfs(1);
        r[N] = found ? target : target - 1;
        long long ns = -1, nss = -1;
        if (N <= nmaxc) {
            memset(in_set, 0, sizeof in_set); cnt = 0;
            target = r[N]; count_mode = 1; nsets = 0; nself = 0;
            dfs(1);
            ns = nsets; nss = nself;
        }
        printf("%d,%d,%d,%lld,%lld,%lld\n", K, N, r[N], ns, nss, ns >= 0 ? (ns + nss) / 2 : -1);
        fflush(stdout);
    }
    return 0;
}
