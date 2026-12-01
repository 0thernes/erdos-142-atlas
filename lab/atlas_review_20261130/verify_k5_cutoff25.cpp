// Independent gap-first traversal with direct membership tests for arithmetic progressions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
constexpr int cutoff = 25;
constexpr int first_empty = 103;
std::array<bool, first_empty + 1> occupied{};
std::array<std::uint64_t, first_empty> counts{};
int maximum = 0;

bool may_occupy(int site) {
    for (int d = 1; d <= cutoff && 4 * d <= site; ++d) {
        if (occupied[site - d] && occupied[site - 2*d] &&
            occupied[site - 3*d] && occupied[site - 4*d]) return false;
    }
    return true;
}

// A node fixes the last occupied site. Enumerate every admissible trailing-zero count
// before choosing the next occupied site. The untouched suffix of occupied[] is empty.
void visit(int length, int surplus) {
    for (;; ++length, surplus -= 5) {
        if (length >= first_empty) throw std::runtime_error("Unexpected surviving word");
        ++counts[length];
        maximum = std::max(maximum, surplus);
        if (may_occupy(length)) {
            occupied[length] = true;
            visit(length + 1, surplus + 3);
            occupied[length] = false;
        }
        if (surplus <= 5) return;
    }
}
}

int main() {
    visit(0, 0);
    std::uint64_t total = 0;
    for (auto count : counts) {
        if (count == 0) return 1;
        total += count;
    }
    std::cout << total << " words including empty; first empty level " << first_empty
              << "; maximum surplus " << maximum << std::endl;
    return total == 1017956 && maximum == 42 ? 0 : 1;
}
