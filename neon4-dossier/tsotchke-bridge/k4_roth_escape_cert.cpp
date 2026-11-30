// Self-contained C++20 exact verifier & Roth-escape certifier for k = 4 bounded-difference density beta_4(D), D = 1..22.
// Independently checks:
//   (1) exact periodic lower witnesses (verifying ZERO cyclic 4-APs of step d = 1..D AND computing exact first_ap_step),
//   (2) exact positive-prefix upper-bound DP certificates (verifying EVERY transition inequality s(next) >= s(state) + q - p*gap),
//   (3) Bellman-Ford positive-cycle extraction whenever an upper bound does not close (uncovering hidden high-period Roth escapes!).
// Compile: g++ -O3 -std=c++20 -march=native k4_roth_escape_cert.cpp -o k4_roth_escape_cert.exe
#include <algorithm>
#include <bit>
#include <cstdint>
#include <deque>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

inline u128 bit128(int i) { return u128{1} << i; }

struct Hash128 {
    std::size_t operator()(u128 w) const noexcept {
        u64 lo = static_cast<u64>(w), hi = static_cast<u64>(w >> 64);
        lo ^= hi * 0x9e3779b97f4a7c15ULL;
        lo ^= lo >> 30;
        lo *= 0xbf58476d1ce4e5b9ULL;
        lo ^= lo >> 27;
        return static_cast<std::size_t>(lo ^ (lo >> 31));
    }
};

inline bool permits_k4(int D, u128 previous, int gap) {
    if (gap > D) return true;
    int max_a = D - gap;
    u64 cand = static_cast<u64>(previous) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        if (((previous >> (2 * a + gap)) & 1) && ((previous >> (3 * a + 2 * gap)) & 1))
            return false;
        cand &= cand - 1;
    }
    return true;
}

struct WitnessCheck {
    bool valid;
    int ones;
    int period;
    int p;
    int q;
    int first_ap_step;
};

WitnessCheck verify_cyclic_word_k4(int D, const std::string& w) {
    const int P = static_cast<int>(w.size());
    int ones = 0;
    for (char c : w) {
        if (c == '1') ++ones;
        else if (c != '0') throw std::runtime_error("invalid char in witness");
    }
    bool valid = true;
    for (int i = 0; i < P && valid; ++i) {
        if (w[i] != '1') continue;
        for (int d = 1; d <= D; ++d) {
            if (w[(i + d) % P] == '1' && w[(i + 2 * d) % P] == '1' && w[(i + 3 * d) % P] == '1') {
                valid = false;
                break;
            }
        }
    }
    int first_ap = P;
    for (int d = 1; d <= P; ++d) {
        bool hit = false;
        for (int i = 0; i < P; ++i) {
            if (w[i] == '1' && w[(i + d) % P] == '1' && w[(i + 2 * d) % P] == '1' && w[(i + 3 * d) % P] == '1') {
                hit = true;
                break;
            }
        }
        if (hit) { first_ap = d; break; }
    }
    int g = std::gcd(ones, P);
    return {valid, ones, P, ones / g, P / g, first_ap};
}

struct Score { int best; bool pending; };
struct UpperResult {
    bool proved;
    std::size_t states;
    u64 visits;
    int max_surplus;
    u64 verified_edges;
};

UpperResult check_upper_k4(int D, int p, int q, std::size_t state_limit = 8000000, u64 visit_limit = 40000000, int surplus_cap = 12000) {
    const u128 hist_mask = (3 * D >= 128) ? ~u128{0} : (bit128(3 * D) - 1);
    std::unordered_map<u128, Score, Hash128> labels;
    labels.reserve(std::min<std::size_t>(state_limit, 1000000));
    std::deque<u128> pending;
    labels.emplace(u128{1}, Score{q - p, true});
    pending.push_back(u128{1});
    int maximum = q - p;
    u64 visits = 0, verified_edges = 0;
    bool limited = false;

    auto extensions = [&](u128 state, int surplus, auto process) {
        int max_gap = 1 + (surplus - 1) / p;
        for (int gap = 1; gap <= max_gap; ++gap) {
            if (!permits_k4(D, state, gap)) continue;
            u128 next = (gap >= 3 * D) ? u128{1} : (((state << gap) | u128{1}) & hist_mask);
            int sc = surplus + q - p * gap;
            process(next, sc);
        }
    };

    while (!pending.empty() && !limited) {
        u128 st = pending.front(); pending.pop_front();
        auto& cur = labels.at(st);
        int surplus = cur.best;
        cur.pending = false;
        ++visits;
        extensions(st, surplus, [&](u128 next, int sc) {
            auto [it, ins] = labels.try_emplace(next, Score{sc, false});
            if (!ins && sc <= it->second.best) return;
            it->second.best = sc;
            if (sc > maximum) maximum = sc;
            if (!it->second.pending) { pending.push_back(next); it->second.pending = true; }
        });
        if (labels.size() >= state_limit || visits >= visit_limit || maximum >= surplus_cap) limited = true;
    }

    if (!limited) {
        if (labels.at(u128{1}).best < q - p) throw std::runtime_error("init fail");
        for (const auto& [st, lbl] : labels) {
            if (lbl.pending) throw std::runtime_error("unfinished");
            extensions(st, lbl.best, [&](u128 next, int sc) {
                auto it = labels.find(next);
                if (it == labels.end() || it->second.best < sc) throw std::runtime_error("potential fail");
                ++verified_edges;
            });
        }
    }
    return {!limited, labels.size(), visits, maximum, verified_edges};
}

struct BFNode {
    int best;
    u128 parent;
    int gap_from_parent;
    int relax_cnt;
    bool pending;
};

std::string find_positive_cycle_k4(int D, int p, int q, std::size_t max_states = 4000000, u64 max_visits = 20000000) {
    const u128 hist_mask = (3 * D >= 128) ? ~u128{0} : (bit128(3 * D) - 1);
    std::unordered_map<u128, BFNode, Hash128> labels;
    labels.reserve(500000);
    std::deque<u128> pending;
    labels.emplace(u128{1}, BFNode{q - p, 0, 0, 0, true});
    pending.push_back(u128{1});
    u64 visits = 0;

    while (!pending.empty() && labels.size() < max_states && visits < max_visits) {
        u128 st = pending.front(); pending.pop_front();
        auto& cur = labels.at(st);
        int s = cur.best;
        cur.pending = false;
        ++visits;

        int mg = 1 + (s - 1) / p;
        for (int g = 1; g <= mg; ++g) {
            if (!permits_k4(D, st, g)) continue;
            u128 nx = (g >= 3 * D) ? u128{1} : (((st << g) | u128{1}) & hist_mask);
            int sc = s + q - p * g;
            auto [it, ins] = labels.try_emplace(nx, BFNode{sc, st, g, 1, false});
            if (!ins) {
                if (sc <= it->second.best) continue;
                it->second.best = sc;
                it->second.parent = st;
                it->second.gap_from_parent = g;
                it->second.relax_cnt++;
            }
            if (it->second.relax_cnt >= 6 && (it->second.relax_cnt % 4 == 0)) {
                std::unordered_map<u128, int, Hash128> seen;
                std::vector<int> gaps;
                u128 w = nx;
                for (int step = 0; step < 600 && w != 0; ++step) {
                    auto f = seen.find(w);
                    if (f != seen.end()) {
                        std::vector<int> cyc_gaps(gaps.begin() + f->second, gaps.end());
                        std::reverse(cyc_gaps.begin(), cyc_gaps.end());
                        std::string word;
                        for (int gp : cyc_gaps) {
                            for (int z = 0; z < gp - 1; ++z) word.push_back('0');
                            word.push_back('1');
                        }
                        auto chk = verify_cyclic_word_k4(D, word);
                        if (chk.valid && chk.ones * q > p * chk.period) return word;
                        break;
                    }
                    seen[w] = static_cast<int>(gaps.size());
                    auto nit = labels.find(w);
                    if (nit == labels.end() || nit->second.parent == 0) break;
                    gaps.push_back(nit->second.gap_from_parent);
                    w = nit->second.parent;
                }
            }
            if (!it->second.pending) {
                pending.push_back(nx);
                it->second.pending = true;
            }
        }
    }
    return "";
}

int main() {
    std::cout << std::fixed << std::setprecision(6);

    // 1) Certify exact closure of the hidden high-period Roth escapes at D=11, 12, 13!
    const std::string w11 = "01100011100101110010010001110110000110110111001001000101"; // 27/56, first_ap = 12
    const std::string w12 = "01011011100011010100010010011101101100001101110001001001110110110000010111000100100101010011100011011100010010011101001110001101110001000001"; // 66/140 = 33/70, first_ap = 14
    const std::string w14 = "10111001110100000"; // 8/17, first_ap = 17
    const std::string w17 = "1110110111000010010000"; // 10/22 = 5/11, first_ap = 22
    const std::string w22 = "111011011100000101010000000"; // 11/27, first_ap = 27

    // Auto-find exact shortest-period witness for D = 1..10 (P <= 15) and certify upper bound!
    std::cout << "=== FULL INDEPENDENT CERTIFICATION OF k = 4 BOUNDED-DIFFERENCE LADDER (D = 1..22) ===\n";
    for (int D = 1; D <= 10; ++D) {
        std::string best_w;
        int best_p = 0, best_q = 1, best_ap = 0;
        for (int P = D + 1; P <= 15; ++P) {
            for (int mask = 1; mask < (1 << P); ++mask) {
                int ones = std::popcount(static_cast<unsigned>(mask));
                if (ones * best_q <= best_p * P) continue;
                std::string w(P, '0');
                for (int i = 0; i < P; ++i) if ((mask >> i) & 1) w[i] = '1';
                auto chk = verify_cyclic_word_k4(D, w);
                if (chk.valid) {
                    best_w = w; best_p = chk.p; best_q = chk.q; best_ap = chk.first_ap_step;
                }
            }
        }
        auto up = check_upper_k4(D, best_p, best_q);
        std::cout << "D=" << std::setw(2) << D
                  << " | lower=" << best_p << "/" << best_q
                  << " (" << best_w.size() << "p=" << (double(best_p) / best_q) << ")"
                  << " first_ap=" << std::setw(2) << best_ap
                  << " | upper_test=" << best_p << "/" << best_q
                  << " -> " << (up.proved ? "EXACT" : "NOT_CLOSED")
                  << " states=" << up.states
                  << " max_surplus=" << up.max_surplus
                  << " verified_edges=" << up.verified_edges
                  << " word=" << best_w << std::endl;
    }

    struct Case { int D; std::string word; int try_up_p; int try_up_q; };
    std::vector<Case> cases = {
        {11, w11, 27, 56},
        {12, w12, 33, 70},
        {13, w12, 33, 70},
        {14, w14, 8, 17},
        {15, w14, 8, 17},
        {16, w14, 8, 17},
        {17, w17, 5, 11},
        {18, w17, 5, 11},
        {19, w17, 5, 11},
        {20, w17, 5, 11},
        {21, w17, 5, 11},
        {22, w22, 4, 9},
    };
    for (const auto& c : cases) {
        auto chk = verify_cyclic_word_k4(c.D, c.word);
        if (!chk.valid) {
            std::cerr << "ERROR: invalid witness at D=" << c.D << "\n";
            return 1;
        }
        auto up = check_upper_k4(c.D, c.try_up_p, c.try_up_q);
        bool exact = up.proved && (chk.p == c.try_up_p && chk.q == c.try_up_q);
        std::cout << "D=" << std::setw(2) << c.D
                  << " | lower=" << chk.p << "/" << chk.q
                  << " (" << chk.ones << "/" << chk.period << "=" << (double(chk.ones) / chk.period) << ")"
                  << " first_ap=" << std::setw(2) << chk.first_ap_step
                  << " | upper_test=" << c.try_up_p << "/" << c.try_up_q
                  << " -> " << (exact ? "EXACT" : (up.proved ? "UPPER_PROVED" : "NOT_CLOSED"))
                  << " states=" << up.states
                  << " max_surplus=" << up.max_surplus
                  << " verified_edges=" << up.verified_edges << std::endl;

        if (!up.proved) {
            std::cout << "  -> Extracting positive cycle beating " << c.try_up_p << "/" << c.try_up_q << " at D=" << c.D << "...\n";
            auto cyc = find_positive_cycle_k4(c.D, c.try_up_p, c.try_up_q);
            if (!cyc.empty()) {
                auto c2 = verify_cyclic_word_k4(c.D, cyc);
                std::cout << "  -> BEATEN BY CYCLE: " << c2.p << "/" << c2.q
                          << " (" << c2.ones << "/" << c2.period << "=" << (double(c2.ones) / c2.period) << ")"
                          << " first_ap=" << c2.first_ap_step << " word=" << cyc << std::endl;
                auto up2 = check_upper_k4(c.D, c2.p, c2.q);
                std::cout << "  -> Upper test at " << c2.p << "/" << c2.q << ": "
                          << (up2.proved ? "EXACT" : "NOT_CLOSED")
                          << " states=" << up2.states << " max_surplus=" << up2.max_surplus
                          << " verified_edges=" << up2.verified_edges << std::endl;
            } else {
                std::cout << "  -> No cycle found within visit cap.\n";
            }
        }
    }

    // Also probe whether D=22 admits a positive cycle beating 11/27, and test tighter upper bounds below 4/9!
    std::cout << "\n=== D=22 TIGHTENING PROBE (between 11/27 = 0.407407 and 4/9 = 0.444444) ===\n";
    for (auto [p, q] : std::vector<std::pair<int,int>>{{3, 7}, {7, 16}, {9, 21}, {13, 30}, {11, 26}, {8, 19}, {5, 12}}) {
        int g = std::gcd(p, q);
        int rp = p / g, rq = q / g;
        auto up = check_upper_k4(22, rp, rq, 6000000, 25000000, 8000);
        std::cout << "D=22 upper test " << rp << "/" << rq << " (" << (double(rp)/rq) << "): "
                  << (up.proved ? "PROVED" : "NOT_CLOSED")
                  << " states=" << up.states << " max_surplus=" << up.max_surplus
                  << " verified_edges=" << up.verified_edges << std::endl;
        if (!up.proved) {
            auto cyc = find_positive_cycle_k4(22, rp, rq, 3000000, 12000000);
            if (!cyc.empty()) {
                auto c2 = verify_cyclic_word_k4(22, cyc);
                std::cout << "  -> D=22 NEW LOWER WITNESS beating " << rp << "/" << rq << ": "
                          << c2.p << "/" << c2.q << " (" << c2.ones << "/" << c2.period << "=" << (double(c2.ones)/c2.period)
                          << ") first_ap=" << c2.first_ap_step << " word=" << cyc << std::endl;
            }
        }
    }
    return 0;
}
