// SPDX-License-Identifier: Apache-2.0
// Compare the actual 128-bit kernel against interval coordinates.
#define main archived_prefix_main
#include "../../neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp"
#undef main

static bool check_case(int cutoff, int gap, u128 history) {
    // Coordinates 0..125 precede the gap. Coordinate 125 is the latest one.
    constexpr int last = 125;
    const auto occupied = [&](int x) {
        return x >= 0 && x <= last && ((history >> (last - x)) & 1) != 0;
    };
    const int end = last + gap;
    bool allowed = true;
    for (int step = 1; step <= cutoff; ++step) {
        const int start = end - 3 * step;
        if (occupied(start) && occupied(start + step) && occupied(start + 2 * step)) {
            allowed = false;
            break;
        }
    }
    if (permits_k4(cutoff, history, gap) == allowed) return true;
    std::cerr << "Mismatch at D=" << cutoff << ", gap=" << gap
              << ", history hi=" << static_cast<u64>(history >> 64)
              << ", lo=" << static_cast<u64>(history) << '\n';
    return false;
}

int main() {
    unsigned checks = 0;
    // All eleven-bit histories that end in an occupied site, including old
    // histories containing a progression. The kernel checks the new endpoint.
    for (int d = 0; d <= 6; ++d) {
        for (int g = 1; g <= 8; ++g) {
            for (unsigned mask = 1; mask < (1u << 11); mask += 2) {
                if (!check_case(d, g, mask)) return 1;
                ++checks;
            }
        }
    }
    // Place every subset of the three predecessors, at every step and gap
    // for which all three might exist. Covers the two-word boundary and
    // the maximum trailing age of each positive cutoff through D=42.
    for (int d = 1; d <= 42; ++d) {
        for (int step = 1; step <= d; ++step) {
            for (int g = 1; g <= step; ++g) {
                for (unsigned subset = 0; subset < 8; ++subset) {
                    u128 history = 1;
                    for (int j = 1; j <= 3; ++j) {
                        if (subset & (1u << (j - 1))) history |= bit128(j * step - g);
                    }
                    if (!check_case(d, g, history)) return 1;
                    ++checks;
                }
            }
        }
    }
    std::cout << checks << " transition comparisons passed\n";
}
