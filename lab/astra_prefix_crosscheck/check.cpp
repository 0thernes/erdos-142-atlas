// Positive-prefix certificate for progressions with bounded differences.
// g++ -O3 -std=c++17 check.cpp -o check   (GCC or Clang with unsigned __int128)
#include <algorithm>
#include <cstdint>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>

using Word = unsigned __int128;
struct Hash {
    std::size_t operator()(Word w) const {
        std::uint64_t low = static_cast<std::uint64_t>(w);
        std::uint64_t high = static_cast<std::uint64_t>(w >> 64);
        return low ^ (high * 0x9e3779b97f4a7c15ULL);
    }
};
struct Score { int best; bool pending; };
struct Instance { int d, p, q; std::string lower; };

void verify_period(const Instance &in) {
    int length = static_cast<int>(in.lower.size());
    for (char c : in.lower)
        if (c != '0' && c != '1') throw std::runtime_error("bad witness bit");
    for (int start = 0; start < length; ++start)
        for (int d = 1; d <= in.d; ++d)
            if (in.lower[start] == '1' && in.lower[(start+d)%length] == '1'
                && in.lower[(start+2*d)%length] == '1')
                throw std::runtime_error("period contains a forbidden triple");
}

bool permits(int d, Word previous, int gap) {
    if (gap > d) return true;
    // For an occupied midpoint of age a, the earlier endpoint has age 2a+gap.
    auto candidates = static_cast<std::uint64_t>(previous)
                    & ((std::uint64_t(1) << (d - gap + 1)) - 1);
    while (candidates) {
        int age = __builtin_ctzll(candidates);
        if ((previous >> (2 * age + gap)) & 1) return false;
        candidates &= candidates - 1;
    }
    return true;
}

void check_transition_coordinates(int d) {
    // Test all histories with at most two occupied sites, including age zero optionally.
    // Every rejection is witnessed by a pair, so this checks every forbidden position.
    for (int a = 0; a < 2*d; ++a)
        for (int b = a; b < 2*d; ++b) {
            Word history = (Word(1) << a) | (Word(1) << b);
            for (int gap = 1; gap <= d + 1; ++gap) {
                // Actual sites have coordinates -a,-b,gap on the integer line.
                bool forbidden = a != b && b-a == gap+a && gap+a <= d;
                if (permits(d, history, gap) == forbidden)
                    throw std::runtime_error("integer coordinate test fails");
            }
        }
}

void solve(const Instance &in, std::size_t state_limit, std::uint64_t step_limit) {
    verify_period(in);
    check_transition_coordinates(in.d);
    const Word history_mask = (Word(1) << (2 * in.d)) - 1;
    std::unordered_map<Word, Score, Hash> labels;
    std::deque<Word> pending;
    labels.emplace(1, Score{in.q - in.p, true});
    pending.push_back(1);
    int maximum = in.q - in.p;
    std::uint64_t visits = 0, verified_edges = 0;
    bool limited = false;
    auto extensions = [&](Word state, int surplus, auto process) {
        const int max_gap = 1 + (surplus - 1) / in.p;
        for (int gap = 1; gap <= max_gap; ++gap) {
            if (!permits(in.d, state, gap)) continue;
            Word next = gap >= 2 * in.d ? 1 : ((state << gap) | 1) & history_mask;
            int score = surplus + in.q - in.p * gap;
            process(next, score);
        }
    };
    while (!pending.empty() && !limited) {
        Word state = pending.front();
        pending.pop_front();
        auto &current = labels.at(state);
        int surplus = current.best;
        current.pending = false;
        ++visits;
        extensions(state, surplus, [&](Word next, int score) {
            auto [where, inserted] = labels.try_emplace(next, Score{score, false});
            if (!inserted && score <= where->second.best) return;
            where->second.best = score;
            maximum = std::max(maximum, score);
            if (!where->second.pending) {
                pending.push_back(next);
                where->second.pending = true;
            }
        });
        if (labels.size() >= state_limit || visits >= step_limit || maximum >= 10000)
            limited = true;
    }
    if (!limited) {
        // An independent final sweep over the stored post-fixed upper labels.
        if (labels.at(1).best < in.q - in.p)
            throw std::runtime_error("initial state fails");
        for (const auto &[state, label] : labels) {
            if (label.pending) throw std::runtime_error("unfinished state");
            extensions(state, label.best, [&](Word next, int score) {
                auto dest = labels.find(next);
                if (dest == labels.end() || dest->second.best < score)
                    throw std::runtime_error("potential inequality fails");
                ++verified_edges;
            });
        }
    }
    std::cout << in.d << '\t' << in.p << '/' << in.q << '\t'
              << std::count(in.lower.begin(), in.lower.end(), '1') << '/' << in.lower.size()
              << '\t' << (limited ? "LIMIT" : "UPPER") << '\t' << labels.size() << '\t'
              << visits << '\t' << maximum << '\t' << verified_edges << std::endl;
}

int main(int argc, char **argv) {
    if (argc < 4 || argc > 6) return 2;
    Instance in {std::stoi(argv[1]), std::stoi(argv[2]), std::stoi(argv[3]), ""};
    if (in.d < 28 || (in.d > 39 && in.d != 52) || in.p <= 0 || in.q <= in.p || in.q > 1000) return 2;
    if (in.d == 28) in.lower = "11000000000000000110110000110";
    else if (in.d <= 36) in.lower = "0100010000000001000000110011000001011";
    else if (in.d <= 38) in.lower = "000100000001100110000001011010001000000";
    else if (in.d == 39) in.lower = "1101000110100000001000000000000010000110010100000000";
    else in.lower = "11000001100000000110011000000001100000110000000000010100000000000";
    solve(in, argc >= 5 ? std::stoull(argv[4]) : 2500000,
              argc >= 6 ? std::stoull(argv[5]) : 15000000);
    return 0;
}

