/* Read out the complement triple count of the ten maximizers in [7]. */
#include "state.h"
#include <stdlib.h>

static int triple_count(unsigned mask) {
    int count = 0;
    for (int d = 1; d <= 3; ++d) {
        for (int a = 0; a + 2*d < 7; ++a) {
            unsigned edge = (1u << a) | (1u << (a+d)) | (1u << (a+2*d));
            count += (mask & edge) == edge;
        }
    }
    return count;
}

int main(void) {
    complex_t amplitudes[256] = {0};
    int counts[128], total = 0;
    for (unsigned mask = 0; mask < 128; ++mask) {
        counts[mask] = -1;
        if (triple_count(mask) != 0) continue;
        if (__builtin_popcount(mask) > 4) return 1;
        if (__builtin_popcount(mask) != 4) continue;
        int cost = triple_count(127u ^ mask);
        if (cost > 1) return 1;
        counts[mask] = cost;
        amplitudes[mask | ((unsigned)cost << 7)] = 1.0 / sqrt(10.0);
        ++total;
    }
    if (total != 10) return 1;
    quantum_state_t state = {0};
    if (quantum_state_from_amplitudes(&state, amplitudes, 256) != QS_SUCCESS) return 2;
    int best_by_size[8] = {0}, ways[8] = {0}, first[8] = {0};
    double max_error = 0.0;
    for (unsigned sensor = 0; sensor < 127; ++sensor) {
        int removed[7], removed_count = 0;
        for (int site=0; site<7; ++site)
            if (!(sensor & (1u<<site))) removed[removed_count++] = site;
        int kept = 7 - removed_count, observations = 1<<kept, dim = 2*observations;
        complex_t *matrix = calloc((size_t)dim*dim, sizeof(*matrix));
        if (!matrix || quantum_state_partial_trace(&state, removed, removed_count, matrix) != QS_SUCCESS) return 3;
        int exact[128] = {0};
        for (unsigned mask=0; mask<128; ++mask) {
            if (counts[mask] < 0) continue;
            unsigned obs=0, shift=0;
            for (int site=0; site<7; ++site)
                if (sensor & (1u<<site)) obs |= ((mask>>site)&1u) << shift++;
            ++exact[obs + counts[mask]*observations];
        }
        int success = 0;
        for (int obs=0; obs<dim; ++obs) {
            double error = cabs(matrix[obs*dim+obs] - exact[obs]/10.0);
            if (error > max_error) max_error = error;
            if (error > 1e-12) return 4;
        }
        for (int obs=0; obs<observations; ++obs) {
            double p0 = creal(matrix[obs*dim+obs]), p1 = creal(matrix[(observations+obs)*dim+observations+obs]);
            success += (int)lround(10*fmax(p0,p1));
        }
        if (success > best_by_size[kept]) {
            best_by_size[kept] = success; ways[kept] = 0; first[kept] = (int)sensor;
        }
        if (success == best_by_size[kept]) ++ways[kept];
        free(matrix);
    }
    quantum_state_free(&state);
    for (int k=0; k<=6; ++k)
        printf("sites=%d correct_of_10=%d optimal_sensors=%d first_mask=%d\n",
               k,best_by_size[k],ways[k],first[k]);
    printf("native_diagonal_error=%.3g\n",max_error);
    return 0;
}
