// SPDX-License-Identifier: Apache-2.0
// Independent verifier for a closed positive-prefix labelling. The producer uses
// shifts and a hash table. Here successors are rebuilt from occupied positions
// and located in a sorted array. See README.md for the induction and file format.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <new>
#include <vector>

struct History {
  uint64_t hi, lo;
  int32_t score;
};

static bool precedes(const History &a, const History &b) {
  return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo;
}

static uint32_t read32(const unsigned char *p) {
  return uint32_t(p[0]) | (uint32_t(p[1]) << 8) |
         (uint32_t(p[2]) << 16) | (uint32_t(p[3]) << 24);
}

static uint64_t read64(const unsigned char *p) {
  return read32(p) | (uint64_t(read32(p + 4)) << 32);
}

static bool fits(uint64_t word, int bits) {
  return bits >= 64 || (word >> bits) == 0;
}

static bool occupied(const History &h, int age) {
  return age < 64 ? ((h.lo >> age) & 1) : ((h.hi >> (age - 64)) & 1);
}

// Extract ages in increasing order. The lookup table is portable C++17.
static constexpr auto make_offsets() {
  std::array<unsigned char, 256> offsets{};
  for (int i = 2; i < 256; i += 2) offsets[i] = 1 + offsets[i / 2];
  return offsets;
}
static constexpr auto offsets = make_offsets();

static void append_ages(uint64_t word, int base, int *ages, int &count) {
  while (word) {
    unsigned byte = word & 255;
    if (!byte) {
      word >>= 8;
      base += 8;
    } else {
      ages[count++] = base + offsets[byte];
      word &= word - 1;
    }
  }
}

// For a fixed gap, successor keys increase until the high bits roll out
// of the history window. Bound the binary search near its preceding result.
static const History *lookup(const std::vector<History> &v, const History &key,
                             size_t &cursor) {
  size_t begin = 0, end = v.size();
  if (cursor < end && !precedes(key, v[cursor])) {
    begin = cursor;
    size_t span = 1;
    while (span < end - begin && precedes(v[begin + span], key))
      span *= 2;
    end = begin + std::min(end - begin, span + 1);
  }
  auto it = std::lower_bound(v.begin() + begin, v.begin() + end, key, precedes);
  cursor = size_t(it - v.begin());
  return it != v.end() && it->hi == key.hi && it->lo == key.lo ? &*it : nullptr;
}

static int check(const char *path) {
  std::ifstream input(path, std::ios::binary);
  std::array<unsigned char, 24> header;
  if (!input.read(reinterpret_cast<char *>(header.data()), header.size())) {
    std::puts("MISSING OR INCOMPLETE HEADER"); return 2;
  }
  const uint32_t k = read32(header.data()), dmax = read32(header.data() + 4);
  const uint32_t p = read32(header.data() + 8), q = read32(header.data() + 12);
  const uint64_t count = read64(header.data() + 16);
  if (k < 2 || dmax == 0 || uint64_t(k - 1) * dmax > 128 ||
      p == 0 || p >= q || q > INT32_MAX) {
    std::puts("INVALID PARAMETERS"); return 2;
  }
  const int width = int((k - 1) * dmax);
  constexpr size_t record_size = 20;
  std::error_code error;
  const auto bytes = std::filesystem::file_size(path, error);
  std::vector<History> histories;
  if (error || bytes < header.size() || count == 0 || count > histories.max_size() ||
      (bytes - header.size()) % record_size || (bytes - header.size()) / record_size != count) {
    std::puts("INVALID DUMP LENGTH"); return 2;
  }
  histories.reserve(size_t(count));
  std::array<unsigned char, 4096 * record_size> buffer;
  while (histories.size() < count) {
    const auto rows = std::min<size_t>(count - histories.size(), buffer.size() / record_size);
    if (!input.read(reinterpret_cast<char *>(buffer.data()), rows * record_size)) {
      std::puts("INCOMPLETE DUMP"); return 2;
    }
    for (size_t i = 0; i < rows; ++i) {
      const auto *row = buffer.data() + i * record_size;
      uint64_t lo = read64(row), hi = read64(row + 8);
      uint32_t score = read32(row + 16);
      if (!(lo & 1) || !fits(lo, width) || !fits(hi, std::max(width - 64, 0)) ||
          !score || score > INT32_MAX) {
        std::puts("INVALID HISTORY OR LABEL"); return 1;
      }
      histories.push_back({hi, lo, int32_t(score)});
    }
  }
  if (input.peek() != std::ifstream::traits_type::eof() || input.bad()) {
    std::puts("INVALID DUMP END"); return 2;
  }
  std::sort(histories.begin(), histories.end(), precedes);
  for (size_t i = 1; i < histories.size(); ++i) {
    if (!precedes(histories[i - 1], histories[i])) { std::puts("DUPLICATE"); return 1; }
  }
  const History &initial = histories.front();
  if (initial.hi != 0 || initial.lo != 1 || initial.score < int32_t(q - p)) {
    std::puts("INITIAL FAILS"); return 1;
  }
  int32_t maximum = 0;
  // At most INT32_MAX gaps per row. Large dumps can exceed a 64-bit edge total.
  constexpr uint64_t radix = 1000000000000000000ULL;
  uint64_t edge_blocks = 0, edge_units = 0;
  std::array<size_t, 129> cursors{};
  for (const History &h : histories) {
    maximum = std::max(maximum, h.score);
    uint32_t accepted_gaps = 0;
    const int64_t last_gap = 1 + (int64_t(h.score) - 1) / p;
    // When g >= width all old positions drop out. When g > D no progression
    // can end at g. All such gaps have successor {0} and decreasing scores.
    const int reset_gap = std::max(width, int(dmax) + 1);
    if (last_gap >= reset_gap) {
      if (initial.score < int64_t(h.score) + q - int64_t(p) * reset_gap) {
        std::puts("RESET INEQUALITY FAILS"); return 1;
      }
      accepted_gaps = uint32_t(last_gap - reset_gap + 1);
    }
    const int limit = int(std::min<int64_t>(last_gap, reset_gap - 1));
    int ages[128], nages = 0;
    append_ages(h.lo, 0, ages, nages);
    append_ages(h.hi, 64, ages, nages);
    for (int gap = 1; gap <= limit; ++gap) {
      // If an AP ends at gap, its penultimate one is at some -ages[i].
      // This determines its positive difference and the remaining k-2 ages.
      bool forbidden = false;
      for (int i = 0; i < nages && ages[i] + gap <= int(dmax); ++i) {
        const int diff = ages[i] + gap;
        bool all = true;
        for (int j = 2; j < int(k); ++j) {
          if (!occupied(h, j * diff - gap)) { all = false; break; }
        }
        if (all) { forbidden = true; break; }
      }
      if (forbidden) continue;
      History next{0, 1, 0};
      for (int i = 0; i < nages && ages[i] + gap < width; ++i) {
        const int age = ages[i] + gap;
        if (age < 64) next.lo |= uint64_t(1) << age;
        else next.hi |= uint64_t(1) << (age - 64);
      }
      const History *target = lookup(histories, next, cursors[gap]);
      const int64_t required = int64_t(h.score) + q - int64_t(p) * gap;
      if (!target || target->score < required) { std::puts("INEQUALITY FAILS"); return 1; }
      ++accepted_gaps;
    }
    edge_units += accepted_gaps;
    if (edge_units >= radix) { edge_units -= radix; ++edge_blocks; }
  }
  char edge_count[48];
  if (edge_blocks) {
    std::snprintf(edge_count, sizeof edge_count, "%llu%018llu", (unsigned long long)edge_blocks,
                  (unsigned long long)edge_units);
  } else {
    std::snprintf(edge_count, sizeof edge_count, "%llu", (unsigned long long)edge_units);
  }
  std::printf("VERIFIED k=%u D=%u %u/%u histories=%llu edges=%s max_label=%d"
              "  =>  %u*f(n) <= %u*n + %d\n", k, dmax, p, q, (unsigned long long)count,
              edge_count, maximum, q, p, maximum);
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 2) { std::fputs("Usage: verify_dump dumpfile\n", stderr); return 2; }
  try { return check(argv[1]); }
  catch (const std::bad_alloc &) { std::fputs("Insufficient memory for dump\n", stderr); return 2; }
}
