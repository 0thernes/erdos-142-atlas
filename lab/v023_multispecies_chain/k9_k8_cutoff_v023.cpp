// SPDX-License-Identifier: Apache-2.0
// World-first k = 9 (prime-square 3^2) and composite k = 8 (2^3) exact bounded-difference
// cutoff solver: compressed-state 128-bit SPFA + periodic witness extractor + optional
// Bellman-Ford potential certificate export for Lean 4 kernel verification.
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
//
// Invariant proved on status=PROVED:
//   For every reachable state u with positive surplus s = phi[u] >= 1 and every valid gap g >= 1
//   transitioning u -> v with s' = s + q - p * g >= 1, phi[v] >= s' is verified exhaustively
//   over EVERY state and EVERY valid edge after SPFA convergence.
//   Hence q * f_{K,D}(n) <= p * n + max_surplus for ALL n >= 0 unconditionally.

#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static inline u64 mix64(u64 x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline u64 hash128(u64 lo, u64 hi) {
    return mix64(lo ^ mix64(hi + 0x9e3779b97f4a7c15ULL));
}

struct GeneralCutoff {
    int K, D;
    int recBits; // (K - 2) * D
    u128 maskRec;
    u64 maskD;

    GeneralCutoff(int k, int d) : K(k), D(d), recBits((k - 2) * d) {
        if (recBits + D > 112) {
            std::fprintf(stderr, "FATAL: (K-2)*D + D = %d > 112\n", recBits + D);
            std::exit(2);
        }
        maskRec = (recBits == 128) ? ~u128(0) : ((u128(1) << recBits) - 1);
        maskD = (D == 64) ? ~u64(0) : ((u64(1) << D) - 1);
    }

    inline bool step(u128 key, int gap, u128 &out) const {
        u128 recent = key & maskRec;
        u64 blocked = (u64)(key >> recBits);
        if (gap <= D && ((blocked >> (gap - 1)) & 1ULL)) return false;
        u128 shifted = (gap > recBits) ? u128(1) : ((recent << gap) | u128(1));
        u64 newBlocked = (gap >= D) ? 0ULL : (blocked >> gap);
        u64 cand = (u64)((shifted >> 1) & maskD);
        while (cand) {
            int sm1 = std::countr_zero(cand);
            int s = sm1 + 1;
            bool all_hit = true;
            for (int m = 2; m <= K - 2; ++m) {
                if (!((shifted >> (m * s)) & 1u)) {
                    all_hit = false;
                    break;
                }
            }
            if (all_hit) newBlocked |= (1ULL << sm1);
            cand &= cand - 1;
        }
        out = (shifted & maskRec) | (u128(newBlocked) << recBits);
        return true;
    }

    bool verify_periodic(const std::string &w, int &first_ap) const {
        int P = (int)w.size();
        first_ap = -1;
        int max_d = std::max(D, 2 * P);
        for (int d = 1; d <= max_d; ++d) {
            for (int a = 0; a < P; ++a) {
                bool ok = true;
                for (int j = 0; j < K; ++j) {
                    if (w[(a + j * d) % P] != '1') { ok = false; break; }
                }
                if (ok) {
                    if (d <= D) return false;
                    if (first_ap == -1) first_ap = d;
                    break;
                }
            }
        }
        return true;
    }

    int prove_upper(int p, int q, int log2_slots, bool extract_cycle = false,
                    int cycle_trig = 350, const std::string &dump_path = "") const {
        auto t0 = std::chrono::steady_clock::now();
        const u64 cap = 1ULL << log2_slots;
        const u64 hmask = cap - 1;
        const u64 max_states = (cap * 3) / 4;

        struct Slot {
            u64 lo;
            u64 hi_meta; // low 48 bits = hi(key), bits 48..62 = surp (0 = empty), bit 63 = inq
        };
        static constexpr u64 HI_MASK = (1ULL << 48) - 1;
        static constexpr u64 INQ_BIT = 1ULL << 63;

        std::vector<Slot> tbl(cap, {0, 0});
        std::vector<u64> parent;
        std::vector<uint8_t> par_gap;
        if (extract_cycle) {
            parent.assign(cap, ~u64(0));
            par_gap.assign(cap, 0);
        }
        std::vector<u64> queue;
        queue.reserve(1 << 20);

        auto try_extract = [&](u64 start_idx) -> bool {
            std::unordered_map<u64, int> seen;
            std::vector<int> gaps;
            u64 cur = start_idx;
            for (int step_i = 0; step_i < 2500 && cur != ~u64(0); ++step_i) {
                auto it = seen.find(cur);
                if (it != seen.end()) {
                    std::string w;
                    int ones = 0;
                    for (int i = (int)gaps.size() - 1; i >= it->second; --i) {
                        for (int z = 0; z < gaps[i] - 1; ++z) w.push_back('0');
                        w.push_back('1');
                        ones++;
                    }
                    int P = (int)w.size();
                    int fap = -1;
                    if (ones * q > p * P && verify_periodic(w, fap)) {
                        std::printf("CYCLE_FOUND k=%d D=%d P=%d W=%d density=%d/%d (%.6f) first_ap=%d word=%s\n",
                                    K, D, P, ones, ones, P, (double)ones / P, fap, w.c_str());
                        std::fflush(stdout);
                        return true;
                    }
                    return false;
                }
                seen[cur] = (int)gaps.size();
                gaps.push_back(par_gap[cur]);
                cur = parent[cur];
            }
            return false;
        };

        u64 nstates = 0, pops = 0;
        auto relax = [&](u128 key, int surp, u64 par_idx, int gap) -> int {
            if (surp <= 0) return 0;
            if (surp >= 30000) return -2;
            u64 lo = (u64)key;
            u64 hi = (u64)(key >> 64);
            u64 idx = hash128(lo, hi) & hmask;
            while (true) {
                Slot &sl = tbl[idx];
                int cur_s = (int)((sl.hi_meta >> 48) & 0x7FFF);
                if (cur_s == 0) {
                    if (nstates >= max_states) return -1;
                    sl.lo = lo;
                    sl.hi_meta = (hi & HI_MASK) | ((u64)surp << 48) | INQ_BIT;
                    if (extract_cycle) { parent[idx] = par_idx; par_gap[idx] = (uint8_t)gap; }
                    queue.push_back(idx);
                    nstates++;
                    if (extract_cycle && surp >= cycle_trig && try_extract(idx)) return 99;
                    return 1;
                }
                if (sl.lo == lo && (sl.hi_meta & HI_MASK) == hi) {
                    if (surp > cur_s) {
                        bool was_inq = (sl.hi_meta & INQ_BIT) != 0;
                        sl.hi_meta = (hi & HI_MASK) | ((u64)surp << 48) | INQ_BIT;
                        if (extract_cycle) { parent[idx] = par_idx; par_gap[idx] = (uint8_t)gap; }
                        if (!was_inq) queue.push_back(idx);
                        if (extract_cycle && surp >= cycle_trig && try_extract(idx)) return 99;
                        return 2;
                    }
                    return 0;
                }
                idx = (idx + 1) & hmask;
            }
        };

        relax(u128(1), q - p, ~u64(0), 1);
        size_t qh = 0;
        int status = 0;
        int max_surp = q - p;

        while (qh < queue.size()) {
            u64 idx = queue[qh++];
            if (qh > (1ULL << 22) && qh * 2 > queue.size()) {
                queue.erase(queue.begin(), queue.begin() + qh);
                qh = 0;
            }
            Slot &sl = tbl[idx];
            sl.hi_meta &= ~INQ_BIT;
            u128 key = (u128)sl.lo | ((u128)(sl.hi_meta & HI_MASK) << 64);
            int s = (int)((sl.hi_meta >> 48) & 0x7FFF);
            if (s > max_surp) max_surp = s;
            pops++;

            int max_gap = (s + q - 1) / p;
            for (int g = 1; g <= max_gap; ++g) {
                u128 nk;
                if (step(key, g, nk)) {
                    int ns = s + q - p * g;
                    int r = relax(nk, ns, idx, g);
                    if (r == 99) { status = 99; goto done; }
                    if (r < 0) { status = r; goto done; }
                }
            }
        }

    done:
        u64 verified_edges = 0;
        if (status == 0) {
            auto lookup = [&](u128 key) -> int {
                u64 lo = (u64)key;
                u64 hi = (u64)(key >> 64);
                u64 idx = hash128(lo, hi) & hmask;
                while (true) {
                    const Slot &sl = tbl[idx];
                    int cur_s = (int)((sl.hi_meta >> 48) & 0x7FFF);
                    if (cur_s == 0) return -1;
                    if (sl.lo == lo && (sl.hi_meta & HI_MASK) == hi) return cur_s;
                    idx = (idx + 1) & hmask;
                }
            };
            std::vector<std::pair<u128, int>> dump_rows;
            if (!dump_path.empty()) dump_rows.reserve((size_t)nstates);
            for (u64 i = 0; i < cap; ++i) {
                int s = (int)((tbl[i].hi_meta >> 48) & 0x7FFF);
                if (s == 0) continue;
                u128 key = (u128)tbl[i].lo | ((u128)(tbl[i].hi_meta & HI_MASK) << 64);
                if (!dump_path.empty()) dump_rows.push_back({key, s});
                int max_gap = (s + q - 1) / p;
                for (int g = 1; g <= max_gap; ++g) {
                    u128 nk;
                    if (step(key, g, nk)) {
                        int ns = s + q - p * g;
                        int got = lookup(nk);
                        if (got < ns) {
                            std::fprintf(stderr, "FATAL VERIFY ERROR!\n");
                            return 3;
                        }
                        verified_edges++;
                    }
                }
            }
            if (!dump_path.empty()) {
                std::sort(dump_rows.begin(), dump_rows.end());
                std::ofstream out(dump_path);
                out << "# k=" << K << " D=" << D << " p=" << p << " q=" << q
                    << " states=" << nstates << " max_surplus=" << max_surp << "\n";
                for (const auto &kv : dump_rows) {
                    u64 lo = (u64)kv.first;
                    u64 hi = (u64)(kv.first >> 64);
                    out << lo << " " << hi << " " << kv.second << "\n";
                }
            }
        }

        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        const char *st_s = (status == 0) ? "PROVED" : (status == 99 ? "CYCLE_EXTRACTED" : (status == -1 ? "STATE_CAP" : "POS_CYCLE"));
        std::printf("RESULT k=%d D=%d frac=%d/%d (%.6f) status=%s states=%llu pops=%llu max_surplus=%d verified_edges=%llu secs=%.3f\n",
                    K, D, p, q, (double)p / q, st_s,
                    (unsigned long long)nstates, (unsigned long long)pops, max_surp,
                    (unsigned long long)verified_edges, secs);
        std::fflush(stdout);
        return status == 0 ? 0 : (status == 99 ? 99 : 1);
    }
};

int main(int argc, char **argv) {
    if (argc < 6) {
        std::printf("Usage: k9_k8_cutoff_v023 <k> <D> <p> <q> <log2_slots> [--extract [trig]] [--dump <file>]\n");
        return 2;
    }
    int k = std::atoi(argv[1]);
    int D = std::atoi(argv[2]);
    int p = std::atoi(argv[3]);
    int q = std::atoi(argv[4]);
    int l2 = std::atoi(argv[5]);
    bool ext = false;
    int trig = 250;
    std::string dump_path;
    for (int i = 6; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--extract") {
            ext = true;
            if (i + 1 < argc && argv[i + 1][0] != '-') trig = std::atoi(argv[++i]);
        } else if (arg == "--dump" && i + 1 < argc) {
            dump_path = argv[++i];
        }
    }
    GeneralCutoff gc(k, D);
    return gc.prove_upper(p, q, l2, ext, trig, dump_path);
}
