// AI-assisted working code, not peer-reviewed.
// Written for the user by claude-fable-5-2 (delta update, reader "registers-bounds-atlas"), 2026-11-30 PT.
// Own implementation; no code of any other team is used or run.
//
// Purpose: independent replay of "positive-prefix" upper certificates for bounded-difference
// densities.  Fix k >= 3, a cutoff D >= 1 and a target p/q.  A binary word is LEGAL if it has no
// k ones at positions x, x+d, ..., x+(k-1)d with 1 <= d <= D.  The surplus of a word w is
//     B(w) = q*(number of ones) - p*(length).
// A word is POSITIVE if every non-empty prefix has surplus > 0.
// Fact (elementary): for any legal word w, cut it after the LAST position where the prefix
// surplus attains its minimum (the empty prefix counts, with surplus 0).  The suffix is legal
// and positive (or empty) and its surplus is >= B(w).  So
//     max over legal words of B  =  max over positive legal words of B   (or 0).
// If the tree of positive legal words is finite with maximum surplus H, then
//     q*f(n) <= p*n + H   for every n, hence density <= p/q.
//
// This program enumerates positive legal words level by level (by length).
//  mode "count": states are (last W bits, surplus) with exact multiplicities, W = (k-1)*D.
//                Reports the exact number of positive legal words per length.
//  mode "dom":   states are (last W bits) keeping only the maximum surplus.  Sound because two
//                words of the same length with the same last W bits have the same legal
//                continuations, and the larger surplus keeps every prefix positive whenever the
//                smaller one does.
//  mode "closure": for targets p/q that are ATTAINED the tree of positive words is infinite, so
//                the level modes never end.  Here the state is the zero-padded window only, with
//                the largest surplus seen as its label; labels are relaxed to a fixed point and a
//                final sweep re-checks every transition.  If it stabilises with maximum label H,
//                every positive legal word has surplus <= H (induction on length).
// The proof is complete only with status UPPER (an empty level, or a verified closure).  If a
// budget is hit the status is LIMIT and nothing is proved.
//
// Usage: prefix_check k D p q mode [max_level] [max_states_per_level]
// Output: one JSON object on stdout.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <string>
#include <unordered_map>
#include <vector>

typedef unsigned __int128 u128;

struct H128 {
    size_t operator()(const u128& x) const {
        uint64_t a = (uint64_t)x, b = (uint64_t)(x >> 64);
        a ^= b + 0x9e3779b97f4a7c15ULL + (a << 6) + (a >> 2);
        a ^= a >> 33; a *= 0xff51afd7ed558ccdULL; a ^= a >> 33; a *= 0xc4ceb9fe1a85ec53ULL; a ^= a >> 33;
        return (size_t)a;
    }
};

struct St {
    u128 key;        // bit i = occupancy of the position i+1 places before the next position
    int32_t s;       // surplus
    uint64_t cnt;    // number of words (count mode); 1 in dom mode
};

static int K, D, P, Q, W;
static u128 MASK;

static inline bool can_append_one(u128 key) {
    // new one at position n; forbidden iff for some d all of n-d, n-2d, ..., n-(k-1)d are ones
    for (int d = 1; d <= D; ++d) {
        bool all = true;
        for (int j = 1; j < K; ++j) {
            int bit = j * d - 1;
            if (!((key >> bit) & 1)) { all = false; break; }
        }
        if (all) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 6) { fprintf(stderr, "usage: k D p q mode [max_level] [max_states]\n"); return 2; }
    K = atoi(argv[1]); D = atoi(argv[2]); P = atoi(argv[3]); Q = atoi(argv[4]);
    std::string mode = argv[5];
    long max_level = argc > 6 ? atol(argv[6]) : 100000;
    size_t max_states = argc > 7 ? (size_t)atoll(argv[7]) : (size_t)30000000;
    W = (K - 1) * D;
    if (W > 127 || K < 3 || D < 1 || P <= 0 || Q <= P) { fprintf(stderr, "bad parameters\n"); return 2; }
    MASK = (W == 127) ? (~(u128)0 >> 1) : ((((u128)1) << W) - 1);
    bool dom = (mode == "dom");

    if (mode == "closure") {
        // Label closure on zero-padded windows.  A word shorter than W behaves, for every future
        // legality test, like the same word padded with zeros on the left, so the state does not
        // need the length.  label[w] = largest surplus of a positive legal word ending in window w
        // found so far.  Relax until stable; a final sweep re-verifies every transition.  If a
        // positive-surplus cycle exists the labels grow without bound and the budget stops the run
        // (status LIMIT, nothing proved).
        std::unordered_map<u128, int, H128> label;
        std::deque<u128> queue;
        label.reserve(1 << 16);
        label[(u128)0] = 0;
        queue.push_back((u128)0);
        unsigned long long pops = 0;
        long long hmax = 0;
        bool limit = false;
        long long surplus_cap = (long long)Q * 100000;
        while (!queue.empty()) {
            u128 w = queue.front(); queue.pop_front(); ++pops;
            int s = label[w];
            for (int b = 0; b < 2; ++b) {
                if (b == 1 && !can_append_one(w)) continue;
                int ns = s + (b ? (Q - P) : -P);
                if (ns <= 0) continue;
                u128 nw = ((w << 1) | (u128)b) & MASK;
                auto it = label.find(nw);
                if (it == label.end()) { label.emplace(nw, ns); queue.push_back(nw); }
                else if (it->second < ns) { it->second = ns; queue.push_back(nw); }
                if (ns > hmax) hmax = ns;
            }
            if (label.size() > max_states || hmax > surplus_cap || pops > 400000000ULL) { limit = true; break; }
        }
        unsigned long long edges = 0, violated = 0;
        if (!limit) {
            for (const auto& kv : label) {
                for (int b = 0; b < 2; ++b) {
                    if (b == 1 && !can_append_one(kv.first)) continue;
                    int ns = kv.second + (b ? (Q - P) : -P);
                    if (ns <= 0) continue;
                    u128 nw = ((kv.first << 1) | (u128)b) & MASK;
                    auto it = label.find(nw);
                    ++edges;
                    if (it == label.end() || it->second < ns) ++violated;
                }
            }
        }
        printf("{\"k\": %d, \"D\": %d, \"p\": %d, \"q\": %d, \"mode\": \"closure\", \"status\": \"%s\", ", K, D, P, Q,
               (!limit && violated == 0) ? "UPPER" : "LIMIT");
        printf("\"max_surplus\": %lld, \"histories_incl_initial\": %llu, \"queue_pops\": %llu, \"verified_transitions\": %llu, \"violated_transitions\": %llu, \"level_counts\": []}\n",
               hmax, (unsigned long long)label.size(), pops, edges, violated);
        return 0;
    }

    std::vector<St> cur, nxt;
    cur.push_back(St{(u128)0, 0, 1});   // the empty word (level 0)
    long level = 0;
    long long max_surplus = 0;
    long max_surplus_level = 0;
    unsigned long long total_states = 1;      // includes the empty word
    long double total_words = 1.0L;           // includes the empty word (count mode)
    unsigned long long total_words_u64 = 1;   // exact while it fits
    bool words_overflow = false;
    std::vector<unsigned long long> level_states; level_states.push_back(1);
    std::vector<unsigned long long> level_words; level_words.push_back(1);
    std::string status = "LIMIT";
    size_t peak = 1;

    while (true) {
        nxt.clear();
        for (const St& st : cur) {
            // append zero
            int s0 = st.s - P;
            if (s0 > 0) nxt.push_back(St{(st.key << 1) & MASK, s0, st.cnt});
            // append one
            if (can_append_one(st.key)) {
                int s1 = st.s + (Q - P);
                if (s1 > 0) nxt.push_back(St{((st.key << 1) | 1) & MASK, s1, st.cnt});
            }
        }
        ++level;
        if (nxt.empty()) { status = "UPPER"; level_states.push_back(0); level_words.push_back(0); break; }
        if (dom) {
            std::sort(nxt.begin(), nxt.end(), [](const St& a, const St& b) {
                if (a.key != b.key) return a.key < b.key;
                return a.s > b.s;
            });
            size_t w = 0;
            for (size_t i = 0; i < nxt.size(); ++i) {
                if (w == 0 || nxt[i].key != nxt[w - 1].key) { nxt[w] = nxt[i]; nxt[w].cnt = 1; ++w; }
            }
            nxt.resize(w);
        } else {
            std::sort(nxt.begin(), nxt.end(), [](const St& a, const St& b) {
                if (a.key != b.key) return a.key < b.key;
                return a.s < b.s;
            });
            size_t w = 0;
            for (size_t i = 0; i < nxt.size(); ++i) {
                if (w > 0 && nxt[i].key == nxt[w - 1].key && nxt[i].s == nxt[w - 1].s) {
                    unsigned long long before = nxt[w - 1].cnt;
                    nxt[w - 1].cnt += nxt[i].cnt;
                    if (nxt[w - 1].cnt < before) words_overflow = true;
                } else { nxt[w] = nxt[i]; ++w; }
            }
            nxt.resize(w);
        }
        unsigned long long words_here = 0;
        for (const St& st : nxt) {
            if (st.s > max_surplus) { max_surplus = st.s; max_surplus_level = level; }
            unsigned long long before = words_here;
            words_here += st.cnt;
            if (words_here < before) words_overflow = true;
        }
        level_states.push_back(nxt.size());
        level_words.push_back(words_here);
        total_states += nxt.size();
        {
            unsigned long long before = total_words_u64;
            total_words_u64 += words_here;
            if (total_words_u64 < before) words_overflow = true;
        }
        if (nxt.size() > peak) peak = nxt.size();
        if (nxt.size() > max_states || level >= max_level) { status = "LIMIT"; break; }
        cur.swap(nxt);
    }

    printf("{\"k\": %d, \"D\": %d, \"p\": %d, \"q\": %d, \"mode\": \"%s\", \"status\": \"%s\", ", K, D, P, Q, mode.c_str(), status.c_str());
    printf("\"first_empty_level\": %ld, \"max_surplus\": %lld, \"max_surplus_level\": %ld, ", status == "UPPER" ? level : -1L, max_surplus, max_surplus_level);
    printf("\"total_states_incl_empty\": %llu, \"peak_level_states\": %llu, ", total_states, (unsigned long long)peak);
    if (!dom) printf("\"total_positive_legal_words_incl_empty\": %llu, \"words_overflow\": %s, ", total_words_u64, words_overflow ? "true" : "false");
    printf("\"level_counts\": [");
    const std::vector<unsigned long long>& lc = dom ? level_states : level_words;
    for (size_t i = 0; i < lc.size(); ++i) printf("%s%llu", i ? ", " : "", lc[i]);
    printf("]}\n");
    return 0;
}
