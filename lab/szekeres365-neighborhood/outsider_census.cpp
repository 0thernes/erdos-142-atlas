// SPDX-License-Identifier: Apache-2.0
// Independent census around the 64-site ternary seed on [1,365].
// Build with a C++20 compiler. An optional argument is the maximum deletion count (0..7).
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <charconv>
#include <string_view>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Occupied = std::bitset<366>;
constexpr int seed_size = 64;
constexpr int max_radius = 7;
std::array<std::array<std::uint64_t, max_radius + 1>, seed_size + 1> choose{};
std::array<int, seed_size> seed{};

struct Outsider {
    int value;
    Mask involved;
    std::vector<Mask> edges;
    std::vector<Mask> covers;
};

template <typename Visit>
void subsets(Mask available, int needed, Mask chosen, const Visit& visit) {
    if (needed == 0) {
        visit(chosen);
        return;
    }
    while (std::popcount(available) >= needed) {
        const Mask first = available & -available;
        available ^= first;
        subsets(available, needed - 1, chosen | first, visit);
    }
}

bool covers_all(const std::vector<Mask>& edges, Mask removed) {
    for (const Mask edge : edges) {
        if ((edge & removed) == 0) return false;
    }
    return true;
}

bool ap_free(const Occupied& support);

std::vector<Outsider> make_rules(int radius) {
    Occupied in_seed;
    for (int index = 0; index < seed_size; ++index) {
        int site = 1;
        for (int digit = 0, power = 1; digit < 6; ++digit, power *= 3)
            if (index & (1 << digit)) site += power;
        seed[index] = site;
        in_seed.set(site);
    }
    if (in_seed.count() != seed_size || !in_seed.test(1) || !in_seed.test(365) || !ap_free(in_seed))
        throw std::logic_error("invalid ternary seed");
    std::vector<Outsider> rules;
    for (int site = 1; site <= 365; ++site) {
        if (in_seed.test(site)) continue;
        Outsider rule{site, 0, {}, {}};
        Mask matching = 0;
        for (int i = 0; i < seed_size; ++i) {
            for (int j = i + 1; j < seed_size; ++j) {
                const int a = seed[i], b = seed[j];
                if (a + b != 2 * site && a + site != 2 * b && b + site != 2 * a) continue;
                const Mask edge = (Mask{1} << i) | (Mask{1} << j);
                rule.edges.push_back(edge);
                rule.involved |= edge;
                if ((matching & edge) == 0) matching |= edge;
            }
        }
        // Each of these disjoint edges requires its own deleted endpoint.
        if (std::popcount(matching) > 2 * radius) continue;
        for (int weight = 0; weight <= radius; ++weight) {
            subsets(rule.involved, weight, 0, [&](Mask core) {
                if (covers_all(rule.edges, core)) rule.covers.push_back(core);
            });
        }
        if (!rule.covers.empty()) rules.push_back(std::move(rule));
    }
    return rules;
}

std::uint64_t rank_mask(Mask mask) {
    // Colexicographic rank of {i_1 < ... < i_t} is the sum of C(i_j,j).
    std::uint64_t rank = 0;
    for (int j = 1; mask; ++j) {
        rank += choose[std::countr_zero(mask)][j];
        mask &= mask - 1;
    }
    return rank;
}

Mask unrank(std::uint64_t rank, int weight, int limit) {
    Mask mask = 0;
    for (int j = weight; j > 0; --j) {
        do { --limit; } while (choose[limit][j] > rank);
        mask |= Mask{1} << limit;
        rank -= choose[limit][j];
    }
    if (rank != 0) throw std::logic_error("invalid colex rank");
    return mask;
}

bool ap_free(const Occupied& support) {
    for (int step = 1; step <= 182; ++step) {
        if ((support & (support << step) & (support << (2 * step))).any()) return false;
    }
    return true;
}

struct Count {
    std::uint64_t deletions = 0, supports = 0, solutions = 0;
};

void check_additions(const std::vector<int>& candidates, int start, int need,
                     Occupied& occupied, Count& count) {
    if (need == 0) {
        ++count.supports;
        if (occupied.count() != 65) throw std::logic_error("support size");
        if (ap_free(occupied)) {
            ++count.solutions;
            std::cerr << "65-site witness:";
            for (int x = 1; x <= 365; ++x)
                if (occupied.test(x)) std::cerr << " " << x;
            std::cerr << "\n";
        }
        return;
    }
    for (int i = start; i + need <= static_cast<int>(candidates.size()); ++i) {
        occupied.set(candidates[i]);
        check_additions(candidates, i + 1, need - 1, occupied, count);
        occupied.reset(candidates[i]);
    }
}

void inspect(Mask removed, unsigned eligible, const std::vector<Outsider>& rules, Count& count) {
    std::vector<int> candidates;
    Occupied occupied;
    for (int i = 0; i < seed_size; ++i)
        if (!(removed & (Mask{1} << i))) occupied.set(seed[i]);
    for (const auto& rule : rules)
        if (covers_all(rule.edges, removed)) candidates.push_back(rule.value);
    if (candidates.size() != eligible) throw std::logic_error("candidate list disagrees with bins");
    check_additions(candidates, 0, std::popcount(removed) + 1, occupied, count);
}

void census(int k, const std::vector<Outsider>& rules) {
    std::array<Count, 302> histogram{};
    // Fix the two largest deleted indices. Each bin now needs only a rank
    // for the remaining k-2 sites below both of them.
    auto slice = [&](Mask forced, int limit) {
        const Mask lower = limit == seed_size ? ~Mask{0} : (Mask{1} << limit) - 1;
        const int weight = k - std::popcount(forced);
        std::vector<std::uint16_t> bins(choose[limit][weight]);
        for (const auto& rule : rules) {
            for (const Mask core : rule.covers) {
                // The intersection of a deletion set with involved is exactly core.
                if (core & ~(lower | forced)) continue;
                if (forced & rule.involved & ~core) continue;
                const Mask fixed = core & lower;
                const int missing = weight - std::popcount(fixed);
                if (missing >= 0) {
                    subsets(lower & ~rule.involved, missing, fixed, [&](Mask selected) {
                        ++bins[rank_mask(selected)];
                    });
                }
            }
        }
        for (std::size_t rank = 0; rank < bins.size(); ++rank) {
            const auto eligible = bins[rank];
            auto& bin = histogram.at(eligible);
            ++bin.deletions;
            if (eligible <= k) continue;
            const Mask low = unrank(rank, weight, limit);
            if (rank_mask(low) != rank) throw std::logic_error("colex round trip");
            inspect(low | forced, eligible, rules, bin);
        }
    };
    if (k < 2) {
        slice(0, seed_size);
    } else {
        for (int high = k - 1; high < seed_size; ++high) {
            for (int second = k - 2; second < high; ++second) {
                slice((Mask{1} << high) | (Mask{1} << second), second);
            }
        }
    }
    std::uint64_t total = 0;
    for (std::size_t eligible = 0; eligible < histogram.size(); ++eligible) {
        const auto& bin = histogram[eligible];
        if (!bin.deletions) continue;
        total += bin.deletions;
        std::cout << k << '\t' << eligible << '\t' << bin.deletions << '\t'
                  << bin.supports << '\t' << bin.solutions << '\n';
    }
    if (total != choose[seed_size][k]) throw std::logic_error("deletion sets missing");
    std::cout.flush();
}

int main(int argc, char** argv) {
    int radius = max_radius;
    if (argc > 2) return 2;
    if (argc == 2) {
        const std::string_view argument(argv[1]);
        const auto end = argument.data() + argument.size();
        const auto parsed = std::from_chars(argument.data(), end, radius);
        if (parsed.ec != std::errc{} || parsed.ptr != end || radius < 0 || radius > max_radius) {
            std::cerr << "Expected a deletion radius from 0 through " << max_radius << "\n";
            return 2;
        }
    }
    for (int n = 0; n <= seed_size; ++n) {
        choose[n][0] = 1;
        for (int j = 1; j <= n && j <= max_radius; ++j)
            choose[n][j] = choose[n-1][j-1] + choose[n-1][j];
    }
    const auto rules = make_rules(radius);
    std::cout << "deleted\teligible\tdeletion_sets\tcomplete_65_supports\tap_free_65_supports\n";
    for (int k = 0; k <= radius; ++k) census(k, rules);
}
