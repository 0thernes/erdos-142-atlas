// AI-assisted working code, not peer-reviewed.
// Written for the user by claude-fable-5-2 (delta update, reader "lab-other"), 2026-12-01 PT.
// Own implementation; no code of any other team is used or run.  The certificate FILE that this
// program reads is another team's data (format "AP4BLOCK", described in their README); it is
// treated as an untrusted claim to be tested.
//
// What is tested.  Fix a cutoff D (1 <= D <= 26) and a slope p/q.  A binary word is LEGAL if it
// has no four ones at positions x, x+e, x+2e, x+3e with 1 <= e <= D.  The score of a word is
//     q*(number of ones) - p*(length).
// A word is POSITIVE if every non-empty prefix has score > 0.  For any legal word, cutting after
// the last minimum of the prefix scores (the empty prefix counts) leaves a legal positive suffix
// (or nothing) with at least the same score.  So if every positive legal word has score <= cap,
// then q*f(n) <= p*n + cap for every n, where f(n) is the largest number of ones in a legal word
// of length n.  A positive word ends its best score at a one, so only words ending in a one matter.
//
// State after a positive legal word that ends in a one (my own formulation):
//   occ  : bit a (0 <= a < 2D) says whether the site at age a is a one (age 0 = the last one);
//   forb : bit t-1 (1 <= t <= D) says that a one at distance t ahead would complete a 4-AP
//          with step <= D together with three ones already present.
// Appending g-1 zeros and a one (gap g >= 1) is allowed in a positive word iff p*(g-1) < score.
// It is legal iff not (g <= D and forb bit g-1).  New prohibitions: for a step e with g <= e <= D,
// the new one closes a triple (ages 0, e, 2e after the append) iff the OLD state has ones at ages
// e-g and 2e-g (both < 2D); that triple forbids distance e ahead of the new one.  Every triple is
// registered at the moment its newest element is appended, so forb is complete, and the legal
// continuations of a word depend only on (occ, forb).
//
// Certificate logic (induction on the number of ones):
//   root   : from the single word "1" (occ=1, forb=0, score=q-p) explore every positive legal
//            continuation with up to `first` further ones; every visited score must be <= cap;
//            every node with exactly `first` further ones must have a row with the same
//            (occ, forb) and label >= its score.
//   blocks : from every row (occ, forb, label), started at score = label, explore up to `stride`
//            further ones in the same way, with the same two requirements.
// A larger score allows every continuation a smaller score allows, so the rows dominate every
// positive legal word at block boundaries, and every positive legal word has score <= cap.
// The program also requires that the score cap is attained somewhere (so the constant is the
// true maximum over positive words reached by the exploration).
//
// File format read here: 8 bytes "AP4BLOCK"; seven little-endian uint32: D, p, q, first, stride,
// cap, rows; then rows * (uint64 occ, uint32 forb, uint32 label).
//
// Usage: ap4block_check <file> [threads]      (check a certificate)
//        ap4block_check --selftest D L        (test the transition rule against a direct search)
// Output: one JSON object on stdout.  Exit code 0 only if the certificate is accepted.

#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

typedef uint64_t U64;
typedef uint32_t U32;

struct Row { U64 occ; U32 forb; U32 label; };

static U32 D, P, Q, FIRST, STRIDE, CAP;
static U64 OCCMASK;
static std::vector<Row> rows;

// open-addressing table over the rows
static std::vector<int32_t> table;
static U64 TMASK;

static inline U64 mix(U64 occ, U32 forb) {
    U64 x = occ * 0x9e3779b97f4a7c15ULL ^ ((U64)forb * 0xc2b2ae3d27d4eb4fULL);
    x ^= x >> 29; x *= 0xbf58476d1ce4e5b9ULL; x ^= x >> 32;
    return x;
}

static inline int32_t find_row(U64 occ, U32 forb) {
    U64 h = mix(occ, forb) & TMASK;
    for (;;) {
        int32_t i = table[h];
        if (i < 0) return -1;
        if (rows[i].occ == occ && rows[i].forb == forb) return i;
        h = (h + 1) & TMASK;
    }
}

struct Counters {
    U64 visits = 0, leaves = 0;
    U32 maxseen = 0;
    bool fail = false;
    char why[160] = {0};
};

// One transition: append g-1 zeros and a one.  Returns false if that completes a 4-AP.
static inline bool step(U64 occ, U32 forb, U32 g, U64& no, U32& nf) {
    if (g <= D && ((forb >> (g - 1)) & 1u)) return false;
    nf = (g < D) ? (forb >> g) : 0u;
    if (g <= D) {
        // steps e = a + g with old age a = e - g in [0, D-g]; second old age 2e - g = 2a + g
        U64 cand = occ & ((1ULL << (D - g + 1)) - 1);
        while (cand) {
            U32 a = (U32)__builtin_ctzll(cand);
            cand &= cand - 1;
            if ((occ >> (2 * a + g)) & 1ULL) nf |= 1u << (a + g - 1);
        }
    }
    no = (g >= 2 * D) ? 1ULL : (((occ << g) | 1ULL) & OCCMASK);
    return true;
}

static void explore(U64 occ, U32 forb, U32 score, U32 remaining, Counters& c) {
    ++c.visits;
    if (score > CAP) {
        if (!c.fail) { c.fail = true; std::snprintf(c.why, sizeof c.why, "score %u exceeds cap %u", score, CAP); }
        return;
    }
    if (score > c.maxseen) c.maxseen = score;
    if (remaining == 0) {
        ++c.leaves;
        int32_t i = find_row(occ, forb);
        if (i < 0 || rows[i].label < score) {
            if (!c.fail) {
                c.fail = true;
                std::snprintf(c.why, sizeof c.why, "leaf occ=%llx forb=%x score=%u has %s",
                              (unsigned long long)occ, forb, score, i < 0 ? "no row" : "a smaller label");
            }
        }
        return;
    }
    // gap g is allowed in a positive word iff P*(g-1) < score
    for (U32 g = 1; (U64)P * (g - 1) < score; ++g) {
        U64 no; U32 nf;
        if (!step(occ, forb, g, no, nf)) continue;              // would complete a 4-AP
        explore(no, nf, score + Q - P * g, remaining - 1, c);
        if (c.fail) return;
    }
}

// Self-test of the transition rule against a direct search: every word of length <= L that
// starts and ends in a one is built gap by gap; legality from (occ, forb) must equal legality
// from the explicit list of positions (direct test of every 4-AP that ends at the new one).
static U64 selftest_nodes = 0, selftest_bad = 0;
static void selftest_rec(std::vector<int>& pos, U64 occ, U32 forb, int L) {
    ++selftest_nodes;
    int last = pos.back();
    for (int g = 1; last + g < L; ++g) {
        int x = last + g;
        bool direct_ok = true;
        for (U32 e = 1; e <= D && direct_ok; ++e) {
            int need[3] = { x - (int)e, x - 2 * (int)e, x - 3 * (int)e };
            if (need[2] < 0) break;
            bool all = true;
            for (int t = 0; t < 3 && all; ++t) {
                bool found = false;
                for (int y : pos) if (y == need[t]) { found = true; break; }
                all = found;
            }
            if (all) direct_ok = false;
        }
        U64 no; U32 nf;
        bool state_ok = step(occ, forb, (U32)g, no, nf);
        if (state_ok != direct_ok) { ++selftest_bad; continue; }
        if (!state_ok) continue;
        pos.push_back(x);
        selftest_rec(pos, no, nf, L);
        pos.pop_back();
    }
}

static U32 rd32(const unsigned char* p) { return (U32)p[0] | ((U32)p[1] << 8) | ((U32)p[2] << 16) | ((U32)p[3] << 24); }
static U64 rd64(const unsigned char* p) { return (U64)rd32(p) | ((U64)rd32(p + 4) << 32); }

int main(int argc, char** argv) {
    if (argc < 2) { std::fprintf(stderr, "usage: ap4block_check file [threads] | --selftest D L\n"); return 2; }
    if (std::strcmp(argv[1], "--selftest") == 0 && argc == 4) {
        D = (U32)std::atoi(argv[2]);
        int L = std::atoi(argv[3]);
        if (D < 1 || D > 26 || L < 1 || L > 60) return 2;
        OCCMASK = (1ULL << (2 * D)) - 1;
        std::vector<int> pos; pos.push_back(0);
        selftest_rec(pos, 1ULL, 0u, L);
        std::printf("{\"selftest\": true, \"D\": %u, \"L\": %d, \"words_checked\": %llu, \"disagreements\": %llu}\n",
                    D, L, (unsigned long long)selftest_nodes, (unsigned long long)selftest_bad);
        return selftest_bad == 0 ? 0 : 1;
    }
    int nthreads = argc > 2 ? std::atoi(argv[2]) : 4;
    if (nthreads < 1) nthreads = 1;
    FILE* f = std::fopen(argv[1], "rb");
    if (!f) { std::fprintf(stderr, "cannot open\n"); return 2; }
    std::vector<unsigned char> buf;
    {
        unsigned char tmp[1 << 16];
        size_t n;
        while ((n = std::fread(tmp, 1, sizeof tmp, f)) > 0) buf.insert(buf.end(), tmp, tmp + n);
        std::fclose(f);
    }
    if (buf.size() < 36 || std::memcmp(buf.data(), "AP4BLOCK", 8) != 0) { std::fprintf(stderr, "bad header\n"); return 2; }
    D = rd32(&buf[8]); P = rd32(&buf[12]); Q = rd32(&buf[16]); FIRST = rd32(&buf[20]);
    STRIDE = rd32(&buf[24]); CAP = rd32(&buf[28]);
    U32 n = rd32(&buf[32]);
    if (D < 1 || D > 26 || P < 1 || P >= Q || STRIDE < 1 || buf.size() != 36 + (size_t)16 * n) {
        std::fprintf(stderr, "bad parameters or length\n"); return 2;
    }
    OCCMASK = (1ULL << (2 * D)) - 1;
    rows.resize(n);
    for (U32 i = 0; i < n; ++i) {
        const unsigned char* p = &buf[36 + (size_t)16 * i];
        rows[i].occ = rd64(p); rows[i].forb = rd32(p + 8); rows[i].label = rd32(p + 12);
        if (!(rows[i].occ & 1ULL) || (rows[i].occ & ~OCCMASK) || rows[i].forb >= (1u << D) ||
            rows[i].label < 1 || rows[i].label > CAP) {
            std::fprintf(stderr, "invalid row %u\n", i); return 2;
        }
    }
    U64 tsize = 1; while (tsize < (U64)n * 3 + 8) tsize <<= 1;
    TMASK = tsize - 1;
    table.assign(tsize, -1);
    for (U32 i = 0; i < n; ++i) {
        U64 h = mix(rows[i].occ, rows[i].forb) & TMASK;
        for (;;) {
            int32_t j = table[h];
            if (j < 0) { table[h] = (int32_t)i; break; }
            if (rows[j].occ == rows[i].occ && rows[j].forb == rows[i].forb) { std::fprintf(stderr, "duplicate row key\n"); return 2; }
            h = (h + 1) & TMASK;
        }
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<Counters> cs(nthreads + 1);
    // root
    explore(1ULL, 0u, Q - P, FIRST, cs[nthreads]);
    std::atomic<U32> next(0);
    std::atomic<bool> stop(false);
    std::vector<std::thread> th;
    for (int t = 0; t < nthreads; ++t) {
        th.emplace_back([&, t]() {
            Counters& c = cs[t];
            for (;;) {
                if (stop.load(std::memory_order_relaxed)) return;
                U32 lo = next.fetch_add(256);
                if (lo >= n) return;
                U32 hi = lo + 256 < n ? lo + 256 : n;
                for (U32 i = lo; i < hi; ++i) {
                    explore(rows[i].occ, rows[i].forb, rows[i].label, STRIDE, c);
                    if (c.fail) { stop.store(true); return; }
                }
            }
        });
    }
    for (auto& x : th) x.join();
    U64 visits = 0, leaves = 0; U32 maxseen = 0; bool fail = false; std::string why;
    for (auto& c : cs) {
        visits += c.visits; leaves += c.leaves; if (c.maxseen > maxseen) maxseen = c.maxseen;
        if (c.fail && !fail) { fail = true; why = c.why; }
    }
    U32 maxlabel = 0;
    for (auto& r : rows) if (r.label > maxlabel) maxlabel = r.label;
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    bool ok = !fail && maxseen == CAP;
    std::printf("{\"status\": \"%s\", \"D\": %u, \"p\": %u, \"q\": %u, \"first\": %u, \"stride\": %u, "
                "\"cap\": %u, \"rows\": %u, \"visits\": %llu, \"leaves\": %llu, \"max_score_seen\": %u, "
                "\"max_row_label\": %u, \"threads\": %d, \"wall_seconds\": %.2f, \"why\": \"%s\"}\n",
                ok ? "ACCEPTED" : "REJECTED", D, P, Q, FIRST, STRIDE, CAP, n,
                (unsigned long long)visits, (unsigned long long)leaves, maxseen, maxlabel, nthreads, secs,
                fail ? why.c_str() : (maxseen == CAP ? "" : "cap not attained"));
    return ok ? 0 : 1;
}
