/* Forecasts, causal queries and plans through elisa_agent_planning.h. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_planning.h"

enum { SMALL = 7, SHAPE = 20, MALFORMED = 90, EXCEEDED = 91, IMPOSSIBLE = 92 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)
#define ANSWERS(expected, call)                                                          \
    do {                                                                                 \
        int32_t status = (call);                                                         \
        if (status != (expected)) {                                                      \
            fprintf(stderr, "line %d: %s\n", __LINE__, elisa_agent_status_text(status)); \
            exit(1);                                                                     \
        }                                                                                \
    } while (0)
/* A whole array as the two arguments a view takes. */
#define ALL(array) (array), sizeof(array) / sizeof *(array)

static void forecast(void) {
    /* One action, two models, two outcomes: the first model expects outcome 0 and the second outcome 1. */
    const double probabilities[4] = {0.75, 0.25, 0.25, 0.75};
    const int64_t episode[4] = {0, 0, 0, 0}, unknown[2] = {1, 0};
    double scores[4], weights[3] = {-INFINITY, log(0.5), log(0.5)}, kept[3], surprise;
    ANSWERS(0, elisa_agent_forecast_seal(ALL(probabilities), 1e-6, ALL(scores)));
    ANSWERS(MALFORMED, elisa_agent_forecast_seal(ALL(probabilities), 0.0, ALL(scores)));
    ANSWERS(0, elisa_agent_forecast_score(1, 2, ALL(scores), ALL(episode), -INFINITY, 0.0, ALL(weights), &surprise, 1));
    REQUIRE(fabs(exp(weights[1]) - 0.9) < 1e-12 && fabs(exp(weights[2]) - 0.1) < 1e-12);
    REQUIRE(fabs(surprise + log(0.3125)) < 1e-12);
    memcpy(kept, weights, sizeof kept);
    ANSWERS(MALFORMED, elisa_agent_forecast_score(1, 2, ALL(scores), ALL(unknown), -INFINITY, 0.0, ALL(weights), &surprise, 1));
    REQUIRE(memcmp(kept, weights, sizeof kept) == 0);
    const double losses[3] = {0.0, log(2.0), log(2.0)}, endless[3] = {0.0, INFINITY, INFINITY};
    ANSWERS(0, elisa_agent_forecast_mix(ALL(losses), ALL(weights), &surprise, 1));
    REQUIRE(fabs(surprise - log(2.0)) < 1e-12);
    ANSWERS(MALFORMED, elisa_agent_forecast_mix(ALL(endless), ALL(weights), &surprise, 1));
}

/* Two fair roots and their parity. Seeing the first root and the parity at 1 fixes the other root at 0, so the
 * parity would have been 0 had the first root been 0. */
static void cause(void) {
    const int64_t domains[3] = {2, 2, 2}, parent_ends[3] = {0, 0, 2}, parents[2] = {0, 1}, noise_ends[3] = {2, 4, 5};
    const int64_t responses[8] = {0, 1, 0, 1, 0, 1, 1, 0}, request[10] = {2, -1, -1, -1, 1, -1, 1, 0, -1, -1};
    const double noise[5] = {0.5, 0.5, 0.5, 0.5, 1.0};
    double masses[2];
    ANSWERS(0, elisa_agent_causal_infer(ALL(domains), ALL(parent_ends), ALL(parents), ALL(noise_ends), ALL(noise), ALL(responses),
                                        ALL(request), 4, ALL(masses)));
    REQUIRE(masses[0] == 1.0 && masses[1] == -1.0);
    ANSWERS(EXCEEDED, elisa_agent_causal_infer(ALL(domains), ALL(parent_ends), ALL(parents), ALL(noise_ends), ALL(noise), ALL(responses),
                                               ALL(request), 3, ALL(masses)));
    ANSWERS(SHAPE, elisa_agent_causal_infer(ALL(domains), ALL(parent_ends), ALL(parents), ALL(noise_ends), ALL(noise), ALL(responses),
                                            ALL(request), 4, masses, 1));
}

/* Two hidden states. Action 0 pays in the first and costs in the second, action 1 the reverse, and action 2 tells which. */
static const int64_t ends[6] = {1, 2, 3, 4, 5, 6}, targets[6] = {0, 0, 0, 1, 1, 1}, observations[6] = {0, 0, 0, 0, 0, 1};
static const double chances[6] = {1, 1, 1, 1, 1, 1}, rewards[6] = {1, -1, 0, -1, 1, 0}, leaves[2] = {0, 0};

static void plan(void) {
    const double unsure[2] = {0.5, 0.5}, none[2] = {0, 0};
    int64_t action, chosen[8], seen[8], parents[8];
    double worth, worths[8];
    uint64_t count[2];
    ANSWERS(0, elisa_agent_plan_decide(3, 2, ALL(ends), ALL(targets), ALL(observations), ALL(chances), ALL(rewards), ALL(leaves), ALL(unsure),
                                       2, 1000, 0.9, &action, 1, &worth, 1));
    REQUIRE(action == 2 && fabs(worth - 0.9) < 1e-12);
    ANSWERS(SMALL, elisa_agent_plan_contingent(3, 2, ALL(ends), ALL(targets), ALL(observations), ALL(chances), ALL(rewards), ALL(leaves),
                                               ALL(unsure), 2, 1000, 0.9, NULL, 0, NULL, 0, NULL, 0, NULL, 0, count, 2));
    REQUIRE(count[0] >= 3 && count[0] <= 8);
    ANSWERS(0, elisa_agent_plan_contingent(3, 2, ALL(ends), ALL(targets), ALL(observations), ALL(chances), ALL(rewards), ALL(leaves),
                                           ALL(unsure), 2, 1000, 0.9, ALL(chosen), ALL(seen), ALL(parents), ALL(worths), count, 2));
    REQUIRE(chosen[0] == 2 && seen[0] == -1 && parents[0] == -1 && worths[0] == worth);
    int followed = 0;
    for (uint64_t node = 1; node < count[0]; node++)
        if (parents[node] == 0) {
            REQUIRE(chosen[node] == seen[node] && worths[node] == 1.0);
            followed++;
        }
    REQUIRE(followed == 2);
    ANSWERS(EXCEEDED, elisa_agent_plan_decide(3, 2, ALL(ends), ALL(targets), ALL(observations), ALL(chances), ALL(rewards), ALL(leaves),
                                              ALL(unsure), 2, 2, 0.9, &action, 1, &worth, 1));
    ANSWERS(MALFORMED, elisa_agent_plan_decide(3, 2, ALL(ends), ALL(targets), ALL(observations), ALL(chances), ALL(rewards), ALL(leaves),
                                               ALL(none), 2, 1000, 0.9, &action, 1, &worth, 1));
}

static void adapt(void) {
    const int64_t depths[3] = {0, 1, 2}, contexts[2] = {0, 0};
    const double costs[3] = {0, 0.04, 0.08}, beliefs[4] = {1, 0, 1, 0};
    int64_t visits[1] = {0}, chosen[2], reached[2], steps[2];
    double losses[3] = {-1, -1, -1}, worths[2];
    ANSWERS(SHAPE, elisa_agent_plan_adaptive(ALL(depths), ALL(costs), 0.1, 1, 4, ALL(contexts), ALL(beliefs), ALL(visits), ALL(losses), 1, 15, 3, 2,
                                             NULL, 0, ALL(targets), ALL(observations), NULL, 0, ALL(rewards), ALL(leaves), 0.9, ALL(chosen),
                                             ALL(reached), ALL(worths), steps, 1));
    REQUIRE(visits[0] == 0);
    ANSWERS(0, elisa_agent_plan_adaptive(ALL(depths), ALL(costs), 0.1, 1, 4, ALL(contexts), ALL(beliefs), ALL(visits), ALL(losses), 1, 15, 3, 2,
                                         NULL, 0, ALL(targets), ALL(observations), NULL, 0, ALL(rewards), ALL(leaves), 0.9, ALL(chosen),
                                         ALL(reached), ALL(worths), ALL(steps)));
    REQUIRE(visits[0] == 2 && reached[0] == 2 && reached[1] == 1 && chosen[0] == 0 && chosen[1] == 0);
    REQUIRE(steps[0] == 15 && steps[1] == 3);
}

int main(void) {
    forecast();
    cause();
    plan();
    adapt();
    return 0;
}
