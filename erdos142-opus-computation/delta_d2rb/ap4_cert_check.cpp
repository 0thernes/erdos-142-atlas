// AI-assisted working code, not peer-reviewed.
// Written for the user by claude-fable-5-2 (delta update, reader "registers-bounds-atlas"), 2026-12-01 PT.
// Own implementation.  No code of any other team is compiled or run.  The certificate FILE of the
// other team is read as data; its layout was taken from that team's README and reader source.
//
// Purpose: an independently written checker for "AP4BLOCK" upper certificates of four-term
// bounded-difference densities.  Fix a cutoff D and a slope p/q.  A binary word is LEGAL if it has
// no four ones at x, x+e, x+2e, x+3e with 1 <= e <= D.  The surplus of a word is
//     B(w) = q*(ones) - p*(length).
// Claim certified by a file with cap H:   B(w) <= H for every legal word w, i.e.
//     q * f_{4,D}(n) <= p*n + H   for every n.
//
// Why a finite file suffices (elementary, checked here by hand, not taken on trust):
//  (1) Cut any legal word after the LAST position where the prefix surplus is minimal (the empty
//      prefix counts).  The remaining suffix is legal, every non-empty prefix of it has surplus
//      > 0, and its surplus is >= B(w).  Trailing zeros only lower the surplus.  So it is enough
//      to bound "positive words ending in a one".
//  (2) After a one with surplus s > 0 the next one can come after a gap g (g-1 zeros) only if
//      p*(g-1) < s; the new surplus is s + q - p*g.  A larger s allows every gap a smaller s
//      allows and gives a larger successor, so a walk started from an UPPER bound of s covers the
//      true walk.
//  (3) State after a one at position n:  occ = the last 2D sites (bit a = site n-a), and
//      forb = the set of t in 1..D such that n+t would complete a four-term progression whose
//      three earlier terms are all <= n.  When a one is appended at n+g, a triple ending at it
//      with step e has its other terms at n-(e-g) and n-(2e-g); these ages are <= 2D-1, so the
//      new state is a function of (occ, forb, g).  Positions more than D ahead are never
//      forbidden by terms <= n.
//  (4) The file lists states (occ, forb) with labels.  Check: (a) from the single-one word, every
//      positive legal continuation by `initial` further ones stays <= H and ends in a listed
//      state whose label is >= its surplus; (b) from every listed state, started at its label,
//      every positive legal continuation by `stride` further ones stays <= H and ends in a listed
//      state whose label is >= the surplus reached.  By induction on the number of ones, every
//      positive legal word ending in a one has surplus <= H.
//
// Modes:
//   ap4_cert_check selftest            compare the (occ, forb) machine with brute force, D = 1..5
//   ap4_cert_check verify FILE         check an uncompressed AP4BLOCK file
// Output: one JSON object on stdout.  Exit code 0 only if the check passed.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

typedef uint64_t u64;
typedef uint32_t u32;

static int D;                 // cutoff
static u32 P, Q;              // slope P/Q
static u32 CAP;               // claimed bound on the surplus
static u64 OCCMASK;           // low 2D bits
static u32 FORBMASK;          // low D bits

struct Row { u64 occ; u32 forb; u32 label; };
static std::vector<Row> rows;

static unsigned long long visits = 0, leaves = 0;
static u32 max_seen = 0;
static bool failed = false;
static std::string fail_reason;

// forb bits created by appending a one at gap g to a state with last-2D-sites mask `occ`
// (ages measured from the previous one).  For e in g..D the new one closes the triple
// (n-(2e-g), n-(e-g), n+g), which forbids n+g+e, i.e. bit e-1 of the new mask.
static inline u32 new_triples(u64 occ, int g) {
    u32 out = 0;
    if (g > D) return 0;
    u64 cand = occ & ((((u64)1) << (D - g + 1)) - 1);   // ages a = e-g in 0..D-g
    while (cand) {
        int a = __builtin_ctzll(cand);
        cand &= cand - 1;
        int far = 2 * a + g;                              // age 2e-g
        if ((occ >> far) & 1) out |= ((u32)1) << (a + g - 1);
    }
    return out;
}

static inline bool lookup_ok(u64 occ, u32 forb, u32 value) {
    size_t lo = 0, hi = rows.size();
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        const Row& r = rows[mid];
        if (r.occ < occ || (r.occ == occ && r.forb < forb)) lo = mid + 1; else hi = mid;
    }
    if (lo == rows.size()) return false;
    const Row& r = rows[lo];
    return r.occ == occ && r.forb == forb && r.label >= value;
}

static void walk(u64 occ, u32 forb, u32 value, int remaining) {
    if (failed) return;
    ++visits;
    if (value > CAP) { failed = true; fail_reason = "surplus above the claimed cap"; return; }
    if (value > max_seen) max_seen = value;
    if (remaining == 0) {
        ++leaves;
        if (!lookup_ok(occ, forb, value)) { failed = true; fail_reason = "leaf state missing or under-labelled"; }
        return;
    }
    for (int g = 1; (u64)P * (u64)(g - 1) < (u64)value; ++g) {
        if (g <= D && ((forb >> (g - 1)) & 1)) continue;          // would complete a progression
        u32 nf = (g < D ? (forb >> g) : 0) | new_triples(occ, g);
        u64 no = (g >= 2 * D) ? (u64)1 : (((occ << g) | 1) & OCCMASK);
        walk(no, nf & FORBMASK, value + Q - P * (u32)g, remaining - 1);
        if (failed) return;
    }
}

// ---------------------------------------------------------------------------------------------
// self-test: the (occ, forb) machine against brute force on all words of length <= L
// ---------------------------------------------------------------------------------------------
static bool brute_legal(const std::vector<int>& w, int d) {
    int n = (int)w.size();
    for (int x = 0; x < n; ++x) if (w[x])
        for (int e = 1; e <= d && x + 3 * e < n; ++e)
            if (w[x + e] && w[x + 2 * e] && w[x + 3 * e]) return false;
    return true;
}

static unsigned long long machine_count;
static bool machine_bad;
static void machine_rec(std::vector<int>& w, u64 occ, u32 forb, int L) {
    // w ends in a one; count it, then extend by every gap that the machine allows
    ++machine_count;
    if (!brute_legal(w, D)) machine_bad = true;
    for (int g = 1; (int)w.size() + g <= L; ++g) {
        if (g <= D && ((forb >> (g - 1)) & 1)) continue;
        u32 nf = (g < D ? (forb >> g) : 0) | new_triples(occ, g);
        u64 no = (g >= 2 * D) ? (u64)1 : (((occ << g) | 1) & OCCMASK);
        for (int i = 1; i < g; ++i) w.push_back(0);
        w.push_back(1);
        machine_rec(w, no, nf & FORBMASK, L);
        for (int i = 0; i < g; ++i) w.pop_back();
    }
}

static int selftest() {
    bool all_ok = true;
    printf("{\"mode\": \"selftest\", \"cases\": [");
    bool first = true;
    for (int d = 1; d <= 5; ++d) {
        D = d; OCCMASK = (((u64)1) << (2 * D)) - 1; FORBMASK = (((u32)1) << D) - 1;
        int L = 22;
        // brute force: legal words of length <= L that start and end with a one
        unsigned long long brute = 0;
        for (int n = 1; n <= L; ++n) {
            if (n == 1) { ++brute; continue; }
            for (unsigned long long m = 0; m < (1ULL << (n - 2)); ++m) {
                std::vector<int> w(n, 0);
                w[0] = 1; w[n - 1] = 1;
                for (int i = 0; i < n - 2; ++i) w[i + 1] = (int)((m >> i) & 1);
                if (brute_legal(w, D)) ++brute;
            }
        }
        machine_count = 0; machine_bad = false;
        std::vector<int> w; w.push_back(1);
        machine_rec(w, 1, 0, L);
        bool ok = (!machine_bad) && machine_count == brute;
        all_ok = all_ok && ok;
        printf("%s{\"D\": %d, \"max_length\": %d, \"brute_force_legal_words\": %llu, \"machine_words\": %llu, \"machine_made_an_illegal_word\": %s, \"ok\": %s}",
               first ? "" : ", ", d, L, brute, machine_count, machine_bad ? "true" : "false", ok ? "true" : "false");
        first = false;
    }
    printf("], \"status\": \"%s\"}\n", all_ok ? "PASS" : "FAIL");
    return all_ok ? 0 : 1;
}

static u64 rd(FILE* f, int bytes, bool& ok) {
    u64 v = 0;
    for (int i = 0; i < bytes; ++i) {
        int c = fgetc(f);
        if (c == EOF) { ok = false; return 0; }
        v |= ((u64)(unsigned char)c) << (8 * i);
    }
    return v;
}

int main(int argc, char** argv) {
    if (argc >= 2 && std::string(argv[1]) == "selftest") return selftest();
    if (argc != 3 || std::string(argv[1]) != "verify") {
        fprintf(stderr, "usage: ap4_cert_check selftest | ap4_cert_check verify FILE\n");
        return 2;
    }
    FILE* f = fopen(argv[2], "rb");
    if (!f) { fprintf(stderr, "cannot open file\n"); return 2; }
    char magic[9]; magic[8] = 0;
    if (fread(magic, 1, 8, f) != 8 || std::string(magic) != "AP4BLOCK") { fprintf(stderr, "bad magic\n"); return 2; }
    bool ok = true;
    u32 d = (u32)rd(f, 4, ok), p = (u32)rd(f, 4, ok), q = (u32)rd(f, 4, ok);
    u32 initial = (u32)rd(f, 4, ok), stride = (u32)rd(f, 4, ok), cap = (u32)rd(f, 4, ok), n = (u32)rd(f, 4, ok);
    if (!ok || d < 1 || d > 26 || p < 1 || p >= q || stride < 1 || initial > 100000 || cap < q - p) {
        fprintf(stderr, "bad header\n"); return 2;
    }
    D = (int)d; P = p; Q = q; CAP = cap;
    OCCMASK = (((u64)1) << (2 * D)) - 1;
    FORBMASK = (((u32)1) << D) - 1;
    rows.resize(n);
    bool rows_ok = true;
    for (u32 i = 0; i < n; ++i) {
        rows[i].occ = rd(f, 8, ok); rows[i].forb = (u32)rd(f, 4, ok); rows[i].label = (u32)rd(f, 4, ok);
        if (!ok) { fprintf(stderr, "truncated rows\n"); return 2; }
        if (!(rows[i].occ & 1) || (rows[i].occ & ~OCCMASK) || (rows[i].forb & ~FORBMASK) || rows[i].label < 1 || rows[i].label > cap)
            rows_ok = false;
    }
    int extra = fgetc(f);
    fclose(f);
    if (extra != EOF) { fprintf(stderr, "trailing bytes\n"); return 2; }
    std::sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) {
        if (a.occ != b.occ) return a.occ < b.occ;
        return a.forb < b.forb;
    });
    bool dup = false;
    u32 max_label = 0;
    for (size_t i = 0; i < rows.size(); ++i) {
        if (i && rows[i].occ == rows[i - 1].occ && rows[i].forb == rows[i - 1].forb) dup = true;
        if (rows[i].label > max_label) max_label = rows[i].label;
    }
    if (!rows_ok) { failed = true; fail_reason = "a row is malformed"; }
    if (dup) { failed = true; fail_reason = "duplicate state"; }

    unsigned long long root_visits = 0, root_leaves = 0;
    if (!failed) {
        walk((u64)1, 0, Q - P, (int)initial);          // (a) the root block
        root_visits = visits; root_leaves = leaves;
    }
    if (!failed) {
        for (size_t i = 0; i < rows.size() && !failed; ++i)
            walk(rows[i].occ, rows[i].forb, rows[i].label, (int)stride);   // (b) every listed state
    }
    bool pass = !failed;
    printf("{\"mode\": \"verify\", \"D\": %d, \"p\": %u, \"q\": %u, \"initial_ones\": %u, \"stride_ones\": %u, \"claimed_cap\": %u, "
           "\"rows\": %u, \"max_label\": %u, \"max_surplus_seen\": %u, \"visits\": %llu, \"leaves\": %llu, "
           "\"root_block_visits\": %llu, \"root_block_leaves\": %llu, \"status\": \"%s\", \"reason\": \"%s\"}\n",
           D, P, Q, initial, stride, cap, n, max_label, max_seen, visits, leaves, root_visits, root_leaves,
           pass ? "UPPER" : "FAIL", fail_reason.c_str());
    return pass ? 0 : 1;
}
