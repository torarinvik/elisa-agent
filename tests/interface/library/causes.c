/* Asks what goes with what, what follows from doing and what would have been, and learns structures from rows. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "elisa_agent.h"
#include "elisa_agent_causes.h"
#include "require.h"

enum { SMALL = 7, SHAPE = 20, SETTING = 23, MALFORMED = 90, BUDGET = 91, IMPOSSIBLE = 92, UNEXPLAINED = 173 };
#define ALL(array) (array), sizeof(array) / sizeof *(array)
#define NEAR(left, right) (fabs((left) - (right)) < 1e-9)

static const int64_t domains[2] = {2, 2};

/* A fair coin, and a second value that repeats it but for one time in ten. */
static void known(void) {
    const int64_t parent_ends[2] = {0, 1}, parents[1] = {0}, noise_ends[2] = {2, 4}, responses[6] = {0, 1, 0, 1, 1, 0};
    const double noise[4] = {0.5, 0.5, 0.9, 0.1};
    const int64_t questions[4][7] = {
        {0, -1, -1, -1, 1, -1, -1}, /* the coin, where the copy is seen to be 1 */
        {0, -1, 1, -1, -1, -1, 1},  /* the coin, where the copy is made 1 */
        {1, 1, -1, -1, -1, 1, -1},  /* the copy, where the coin is made 1 */
        {1, -1, -1, 1, 0, 0, -1},   /* the copy, had the coin been 0 when 1 and a copy of 0 were seen */
    };
    double chances[8];
    ANSWERS(0, elisa_agent_causes_infer(ALL(domains), ALL(parent_ends), ALL(parents), ALL(noise_ends), ALL(noise), ALL(responses), questions[0], 28, 100, ALL(chances)));
    REQUIRE(NEAR(chances[1], 0.9) && NEAR(chances[3], 0.5) && NEAR(chances[5], 0.9));
    REQUIRE(chances[6] == -1 && NEAR(chances[7], 1));
    ANSWERS(SHAPE, elisa_agent_causes_infer(ALL(domains), ALL(parent_ends), ALL(parents), ALL(noise_ends), ALL(noise), ALL(responses), questions[0], 28, 100, chances, 7));
    ANSWERS(BUDGET, elisa_agent_causes_infer(ALL(domains), ALL(parent_ends), ALL(parents), ALL(noise_ends), ALL(noise), ALL(responses), questions[0], 28, 3, ALL(chances)));
    ANSWERS(MALFORMED, elisa_agent_causes_infer(ALL(domains), ALL(parent_ends), ALL(parents), ALL(noise_ends), ALL(noise), responses, 5, questions[0], 28, 100, ALL(chances)));
    const int64_t impossible[7] = {1, 1, -1, 0, -1, 1, -1};
    ANSWERS(IMPOSSIBLE, elisa_agent_causes_infer(ALL(domains), ALL(parent_ends), ALL(parents), ALL(noise_ends), ALL(noise), ALL(responses), ALL(impossible), 100, chances, 2));
}

/* Which of the graphs gives CHILD the other variable as its parent. */
static int place_of(const int64_t *graphs, int64_t count, int child) {
    int found = -1;
    for (int64_t graph = 0, at = 0; graph < count; graph++)
        for (int variable = 0; variable < 2; variable++) {
            const int64_t degree = graphs[at++];
            if (variable == child && degree == 1) found = (int)graph;
            at += degree;
        }
    return found;
}

static void learned(void) {
    int64_t graphs[16], size;
    double weights[3], gains[2];
    uintptr_t structures;
    ANSWERS(0, elisa_agent_structures_open(ALL(domains), 1, 100, 1000, 1.0, &structures, 1));
    REQUIRE(elisa_agent_structures_count(structures) == 3);
    ANSWERS(SMALL, elisa_agent_structures_graphs(ALL(domains), 1, 100, graphs, 0, &size, 1));
    REQUIRE(size == 8);
    ANSWERS(0, elisa_agent_structures_graphs(ALL(domains), 1, 100, ALL(graphs), &size, 1));
    const int forward = place_of(graphs, 3, 1), backward = place_of(graphs, 3, 0);
    REQUIRE(forward >= 0 && backward >= 0 && forward != backward);
    /* Watched rows cannot tell which copies which, but they rule out that neither does. */
    for (int64_t step = 0; step < 20; step++) {
        const int64_t row[2] = {step % 2, step % 2};
        ANSWERS(0, elisa_agent_structures_observe(structures, ALL(row)));
    }
    ANSWERS(0, elisa_agent_structures_weights(structures, ALL(weights)));
    REQUIRE(NEAR(weights[forward], weights[backward]) && weights[forward] > 0.49);
    const int64_t settings[2][2] = {{-1, -1}, {1, -1}};
    ANSWERS(0, elisa_agent_structures_telling(structures, settings[0], 4, 100, ALL(gains)));
    REQUIRE(gains[0] < 0.01 && gains[1] > 0.1);
    /* Setting the first does tell them apart, once the second follows. */
    for (int64_t step = 0; step < 20; step++) {
        const int64_t row[2] = {-1 - step % 2, step % 2};
        ANSWERS(0, elisa_agent_structures_observe(structures, ALL(row)));
    }
    ANSWERS(0, elisa_agent_structures_weights(structures, ALL(weights)));
    REQUIRE(weights[forward] > 0.99 && NEAR(weights[0] + weights[1] + weights[2], 1));
    const int64_t outside[2] = {2, 0};
    ANSWERS(MALFORMED, elisa_agent_structures_observe(structures, ALL(outside)));
    ANSWERS(BUDGET, elisa_agent_structures_telling(structures, settings[0], 4, 1, ALL(gains)));
    ANSWERS(SHAPE, elisa_agent_structures_weights(structures, weights, 2));
    elisa_agent_structures_close(structures);
    ANSWERS(BUDGET, elisa_agent_structures_open(ALL(domains), 1, 2, 1000, 1.0, &structures, 1));
    ANSWERS(SETTING, elisa_agent_structures_open(ALL(domains), 1, 100, 1000, 0.0, &structures, 1));
}

/* Two explanations and the open one: the evidence turns, a newcomer enters and one is let go. */
static void explained(void) {
    const double start[3] = {0.1, 0.45, 0.45}, uneven[3] = {0.1, 0.45, 0.4};
    const double first[3] = {-3, -0.5, -4}, second[3] = {-3, -4, -0.5}, never[3] = {-INFINITY, -INFINITY, -INFINITY};
    double weights[4], surprise, whole = exp(-3) * 0.1 + exp(-0.5) * 0.45 + exp(-4) * 0.45;
    int64_t best[2];
    uintptr_t held;
    ANSWERS(SETTING, elisa_agent_explanations_open(0.05, ALL(uneven), &held, 1));
    ANSWERS(0, elisa_agent_explanations_open(0.05, ALL(start), &held, 1));
    ANSWERS(0, elisa_agent_explanations_observe(held, ALL(first), &surprise, 1, best, 2));
    REQUIRE(NEAR(surprise, -log(whole)) && best[0] == 1 && best[1] == 1);
    ANSWERS(UNEXPLAINED, elisa_agent_explanations_observe(held, ALL(never), &surprise, 1, best, 2));
    for (int step = 0; step < 5; step++) {
        ANSWERS(0, elisa_agent_explanations_spread(held));
        ANSWERS(0, elisa_agent_explanations_observe(held, ALL(second), &surprise, 1, best, 2));
    }
    REQUIRE(best[1] == 2);
    ANSWERS(0, elisa_agent_explanations_propose(held, 0.5));
    ANSWERS(SHAPE, elisa_agent_explanations_weights(held, weights, 3));
    ANSWERS(0, elisa_agent_explanations_weights(held, weights, 4));
    REQUIRE(NEAR(weights[0], weights[3]) && NEAR(weights[0] + weights[1] + weights[2] + weights[3], 1));
    whole = weights[0] + weights[1];
    ANSWERS(SHAPE, elisa_agent_explanations_drop(held, 0));
    ANSWERS(0, elisa_agent_explanations_drop(held, 1));
    ANSWERS(0, elisa_agent_explanations_weights(held, weights, 3));
    REQUIRE(NEAR(weights[0], whole) && weights[1] > 0.9);
    elisa_agent_explanations_close(held);
}

int main(void) {
    known();
    learned();
    explained();
    return 0;
}
