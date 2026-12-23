/* Learning from cases that are measured as vectors, through elisa_agent_discovery.h alone. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202, UNEVEN = 223, INFINITE = 224, CROWDED = 225, CASES = 9, WIDE = 100 };

typedef struct {
    int64_t width, stop, longer, bad, asked;
} Cases;

/* The points of a square of three by three, about its middle. */
static double point(int64_t row, int64_t place) { return place == 0 ? (double)(row % 3 - 1) : place == 1 ? (double)(row / 3 - 1) : 0.; }

static int64_t measure(uintptr_t context, int64_t row, double *values, size_t room) {
    Cases *cases = (Cases *)context;
    int64_t width = cases->width + (row == cases->longer);
    cases->asked++;
    if (row == cases->stop) return -1;
    if (room >= (size_t)width)
        for (int64_t place = 0; place < width; place++) values[place] = row == cases->bad ? NAN : point(row, place);
    return width;
}

static uintptr_t measured(Cases *cases, int32_t status) {
    uintptr_t vectors = 0;
    ANSWERS(status, elisa_agent_vectors_measure(CASES, (uintptr_t)measure, (uintptr_t)cases, &vectors, 1));
    REQUIRE((vectors != 0) == (status == 0));
    return vectors;
}

static void measuring(void) {
    Cases cases = {2, -1, -1, -1, 0}, wide = {WIDE, -1, -1, -1, 0}, stopped = {2, 4, -1, -1, 0}, longer = {2, -1, 8, -1, 0}, bad = {2, -1, -1, 3, 0};
    double values[2 * CASES];
    int64_t sizes[2];
    uintptr_t vectors = measured(&cases, 0);
    REQUIRE(cases.asked == CASES);
    ANSWERS(SMALL, elisa_agent_vectors_read(vectors, values, 1, sizes, 2));
    ANSWERS(0, elisa_agent_vectors_read(vectors, values, 2 * CASES, sizes, 2));
    REQUIRE(sizes[0] == CASES && sizes[1] == 2);
    for (int64_t at = 0; at < 2 * CASES; at++) REQUIRE(values[at] == point(at / 2, at % 2));
    elisa_agent_vectors_close(vectors);
    /* Only the first vector is longer than expected and asked for again. */
    elisa_agent_vectors_close(measured(&wide, 0));
    REQUIRE(wide.asked == CASES + 1);
    measured(&stopped, STOPPED);
    REQUIRE(stopped.asked == 5);
    measured(&longer, UNEVEN);
    measured(&bad, INFINITE);
    ANSWERS(SHAPE, elisa_agent_vectors_measure(CASES, 0, 0, &vectors, 1));
}

static void directions(uintptr_t vectors) {
    ElisaAgentDirectionRule rule = {2, 3, 5, 1};
    int64_t labels[CASES], chosen[4], ends[4], sides[8], sizes[2];
    const int64_t degrees[] = {1, 2};
    double numbers[20], boundaries[4];
    for (int64_t row = 0; row < CASES; row++) labels[row] = row % 3 == 2;
#define CUT(status, degrees, count) \
    ANSWERS(status, elisa_agent_directions_cut(vectors, labels, CASES, degrees, count, &rule, chosen, 4, ends, 4, numbers, 20, boundaries, 4, sides, 8, sizes, 2))
    CUT(0, degrees, 0);
    REQUIRE(sizes[0] == 1 && sizes[1] == 2 && chosen[0] == -1 && ends[0] == 2 && numbers[0] == 1.5 && numbers[1] == 0);
    REQUIRE(boundaries[0] == .75 && labels[sides[0]] == 0 && labels[sides[1]] == 1);
    /* The middle against its surroundings is told apart by squares alone. */
    for (int64_t row = 0; row < CASES; row++) labels[row] = row != 4;
    CUT(0, degrees, 0);
    REQUIRE(sizes[0] == 0);
    CUT(0, degrees, 2);
    REQUIRE(sizes[0] == 1 && sizes[1] == 5 && chosen[0] == 1 && numbers[2] == numbers[4] && numbers[2] == .75 && boundaries[0] == .375);
    ANSWERS(SMALL, elisa_agent_directions_cut(vectors, labels, CASES, degrees, 2, &rule, chosen, 4, ends, 4, numbers, 4, boundaries, 4, sides, 8, sizes, 2));
    rule.products = 4;
    CUT(CROWDED, degrees, 2);
    labels[0] = 2;
    CUT(MALFORMED, degrees, 0);
}

static void regressions(uintptr_t vectors) {
    ElisaAgentPolynomialRule rule = {4, 20, 1e-9};
    int64_t degrees[4], ends[4], places[8], sizes[2];
    double targets[CASES], direction[2], numbers[40];
    for (int64_t row = 0; row < CASES; row++) targets[row] = 3 * point(row, 0) - point(row, 1) + 7;
    ANSWERS(0, elisa_agent_slopes_fit(vectors, targets, CASES, direction, 2));
    REQUIRE(fabs(direction[0] - 3) < 1e-12 && fabs(direction[1] + 1) < 1e-12);
    ANSWERS(SMALL, elisa_agent_slopes_fit(vectors, targets, CASES, direction, 1));
    for (int64_t row = 0; row < CASES; row++) targets[row] = point(row, 0) + 2 * point(row, 0) * point(row, 1);
#define GROW(status) ANSWERS(status, elisa_agent_polynomials_fit(vectors, targets, CASES, &rule, degrees, 4, ends, 4, numbers, 40, sizes, 2))
    GROW(0);
    REQUIRE(sizes[0] == 2 && sizes[1] == 7 && degrees[0] == 1 && degrees[1] == 2 && ends[0] == 2 && ends[1] == 7);
    REQUIRE(fabs(numbers[2] - 1) < 1e-12 && fabs(numbers[5] - 2) < 1e-12 && fabs(numbers[4]) < 1e-12);
    ANSWERS(0, elisa_agent_products_list(2, 2, 5, ends, 5, places, 8, sizes, 2));
    REQUIRE(sizes[0] == 5 && sizes[1] == 8 && ends[2] == 4 && ends[3] == 6 && places[4] == 0 && places[5] == 1);
    ANSWERS(CROWDED, elisa_agent_products_list(2, 2, 4, ends, 5, places, 8, sizes, 2));
    rule.products = 4;
    GROW(0);
    REQUIRE(sizes[0] == 1);
    targets[2] = INFINITY;
    GROW(INFINITE);
    rule.degree = 0;
    GROW(MALFORMED);
}

static void maps(void) {
    /* Two numbers to one: their difference and a half. */
    const double inputs[] = {0, 0, 1, 0, 0, 1, 1, 1}, outputs[] = {.5, 1.5, -.5, .5}, huge[] = {1e308, -1e308};
    double weights[3], mapped[4];
    ANSWERS(0, elisa_agent_affine_fit(inputs, 8, outputs, 4, 4, 2, weights, 3));
    REQUIRE(fabs(weights[0] - 1) < 1e-12 && fabs(weights[1] + 1) < 1e-12 && fabs(weights[2] - .5) < 1e-12);
    ANSWERS(0, elisa_agent_affine_apply(weights, 3, 4, 2, inputs, 8, mapped, 4));
    for (int at = 0; at < 4; at++) REQUIRE(fabs(mapped[at] - outputs[at]) < 1e-12);
    ANSWERS(INFINITE, elisa_agent_affine_apply(weights, 3, 1, 2, huge, 2, mapped, 1));
    ANSWERS(MALFORMED, elisa_agent_affine_apply(weights, 3, 3, 2, inputs, 8, mapped, 4));
    ANSWERS(SHAPE, elisa_agent_affine_fit(inputs, 8, outputs, 4, 4, 2, weights, 2));
}

int main(void) {
    Cases cases = {2, -1, -1, -1, 0};
    uintptr_t vectors;
    measuring();
    vectors = measured(&cases, 0);
    directions(vectors);
    regressions(vectors);
    elisa_agent_vectors_close(vectors);
    maps();
    /* What a call takes it gives back. */
    for (int round = 0; round < 200; round++) elisa_agent_vectors_close(measured(&cases, 0));
    int64_t before = most_held();
    for (int round = 0; round < 20000; round++) elisa_agent_vectors_close(measured(&cases, 0));
    REQUIRE(most_held() - before < 1 << 20);
    return 0;
}
