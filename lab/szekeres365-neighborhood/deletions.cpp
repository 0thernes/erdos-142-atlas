// Enumerate deletion sets of the six-digit ternary seed in [1,365].
// Each blocker consists of two retained seed sites and an outside site.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

constexpr int length = 365;
constexpr int seed_size = 64;
constexpr int max_depth = 7;

struct Counts {
    std::uint64_t deletion_sets = 0;
    std::uint64_t candidates = 0;
    std::uint64_t solutions = 0;
};

class Census {
    std::array<int, seed_size> seed{};
    std::array<bool, seed_size> retained{};
    std::array<bool, length + 1> occupied{};
    std::vector<int> outsiders;
    // Entries for seed site i record the other seed site and their completion.
    std::array<std::vector<std::pair<int, int>>, seed_size> incident;
    std::array<int, length + 1> blockers{};
    int eligible = 0;
    std::array<std::array<Counts, length + 1>, max_depth + 1> counts{};

    void record_pair(int i, int j, int x) {
        if (x < 1 || x > length) return;
        if (occupied[x]) throw std::logic_error("seed contains a progression");
        incident[i].emplace_back(j, x);
        incident[j].emplace_back(i, x);
        ++blockers[x];
    }

    // Only pairs with a retained second endpoint change status.
    void toggle(int i, bool restore) {
        for (auto [j, x] : incident[i]) {
            if (!retained[j]) continue;
            if (restore) {
                if (blockers[x]++ == 0) --eligible;
            } else {
                if (--blockers[x] == 0) ++eligible;
            }
        }
        retained[i] = restore;
        occupied[seed[i]] = restore;
    }

    bool progression_free() const {
        for (int mid = 2; mid < length; ++mid) {
            if (!occupied[mid]) continue;
            for (int d = 1; d <= std::min(mid - 1, length - mid); ++d) {
                if (occupied[mid - d] && occupied[mid + d]) return false;
            }
        }
        return true;
    }

    void check_additions(const std::vector<int>& pool, int start, int needed, Counts& out) {
        if (needed == 0) {
            ++out.candidates;
            if (progression_free()) {
                ++out.solutions;
                std::cerr << "65-site witness:";
                for (int x = 1; x <= length; ++x) if (occupied[x]) std::cerr << ' ' << x;
                std::cerr << '\n';
            }
            return;
        }
        for (int k = start; k <= static_cast<int>(pool.size()) - needed; ++k) {
            occupied[pool[k]] = true;
            check_additions(pool, k + 1, needed - 1, out);
            occupied[pool[k]] = false;
        }
    }

    void visit(int start, int depth, int limit) {
        auto& out = counts.at(depth)[eligible];
        ++out.deletion_sets;
        if (eligible > depth) {
            std::vector<int> pool;
            for (int x : outsiders) if (blockers[x] == 0) pool.push_back(x);
            if (static_cast<int>(pool.size()) != eligible) throw std::logic_error("pool mismatch");
            check_additions(pool, 0, depth + 1, out);
        }
        if (depth == limit) return;
        for (int i = start; i < seed_size; ++i) {
            toggle(i, false);
            visit(i + 1, depth + 1, limit);
            toggle(i, true);
        }
    }

public:
    Census() {
        retained.fill(true);
        seed[0] = 1;
        int power = 1;
        for (int size = 1; size < seed_size; size *= 2) {
            for (int i = 0; i < size; ++i) seed[size + i] = seed[i] + power;
            power *= 3;
        }
        for (int x : seed) occupied[x] = true;
        for (int x = 1; x <= length; ++x) if (!occupied[x]) outsiders.push_back(x);
        for (int i = 0; i < seed_size; ++i) {
            for (int j = i + 1; j < seed_size; ++j) {
                const int a = seed[i], b = seed[j];
                record_pair(i, j, 2 * a - b);
                record_pair(i, j, 2 * b - a);
                if ((a + b) % 2 == 0) record_pair(i, j, (a + b) / 2);
            }
        }
        for (int x : outsiders) if (blockers[x] == 0) ++eligible;
    }

    void run(int limit) {
        visit(0, 0, limit);
        std::cout << "deleted\teligible\tdeletion_sets\tcomplete_65_supports\tap_free_65_supports\n";
        std::uint64_t expected = 1;
        for (int d = 0; d <= limit; ++d) {
            std::uint64_t total = 0;
            for (int e = 0; e <= length; ++e) {
                const Counts& out = counts[d][e];
                if (out.deletion_sets == 0) continue;
                total += out.deletion_sets;
                std::cout << d << '\t' << e << '\t' << out.deletion_sets << '\t'
                          << out.candidates << '\t' << out.solutions << '\n';
            }
            if (total != expected) throw std::logic_error("incomplete deletion census");
            expected = expected * (seed_size - d) / (d + 1);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2 || argv[1][0] < '0' || argv[1][0] > '0' + max_depth || argv[1][1] != '\0') {
        std::cerr << "Usage: deletions MAX_DELETIONS (0 through " << max_depth << ")\n";
        return EXIT_FAILURE;
    }
    Census().run(argv[1][0] - '0');
}
