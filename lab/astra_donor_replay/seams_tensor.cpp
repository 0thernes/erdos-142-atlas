// Factor each crossing triple at the junction, then multiply with Tsotchke's AVX2 GEMM.
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

extern "C" int tc_avx2_gemm_f32_available();
extern "C" int tc_avx2_gemm_f32(int, int, int, float, const float*, int,
                               const float*, int, float, float*, int);

int bit(int phase, int x) {
    const static std::array<std::string,2> words{
        "0000000000000011011000011011", "0000010001100010000010100101"};
    return words[phase / 28][(x + phase + 112) % 28] - '0';
}

int main() {
    constexpr int phases = 56, edges = 756;
    std::vector<float> left(phases * edges), right(edges * phases), result(phases * phases);
    int e = 0;
    for (int d = 1; d <= 27; ++d) {
        for (int start = -2*d; start < 0; ++start, ++e) {
            int middle = start + d;
            for (int p = 0; p < phases; ++p) {
                left[p*edges+e] = bit(p,start) * (middle < 0 ? bit(p,middle) : 1);
                right[e*phases+p] = (middle >= 0 ? bit(p,middle) : 1) * bit(p,start+2*d);
            }
        }
    }
    if (e != edges || !tc_avx2_gemm_f32_available())
        throw std::runtime_error("expected 756 edges and an available real AVX2 kernel");
    if (tc_avx2_gemm_f32(phases,phases,edges,1.0f,left.data(),edges,
                         right.data(),phases,0.0f,result.data(),phases))
        throw std::runtime_error("native donor matrix multiplication failed");
    for (int i = 0; i < phases; ++i) {
        for (int j = 0; j < phases; ++j) {
            float value = result[i*phases+j];
            if (!(value >= 0 && value <= edges) || value != static_cast<int>(value))
                throw std::runtime_error("nonintegral or invalid matrix cell");
            std::cout << (j ? "," : "") << static_cast<int>(value);
        }
        std::cout << '\n';
    }
}
