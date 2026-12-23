/* Infers goals through elisa_agent_planning.h. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "elisa_agent.h"
#include "elisa_agent_planning.h"

enum { SHAPE = 20, MALFORMED = 90 };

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

/* Three places in a row. Move 0 goes left and move 1 right. One goal is the left end, the other the right. */
static const int64_t ends[6] = {1, 2, 3, 4, 5, 6}, targets[6] = {0, 1, 0, 2, 1, 2};
static const double chances[6] = {1, 1, 1, 1, 1, 1}, values[6] = {1, 0, 0, 0, 0, 1};

static void watched(void) {
    const double priors[2] = {0.5, 0.5}, odds = exp(1.0) / (exp(1.0) + 1);
    const int64_t evidence[2] = {1 * 2 + 1, 1}, query[2] = {1, 1};
    double weights[2], moves[2];
    ANSWERS(0, elisa_agent_goals_infer(2, ALL(ends), ALL(targets), ALL(chances), ALL(values), ALL(evidence), ALL(priors), 1.0, 0, ALL(weights)));
    /* From the middle, whoever wants the right end goes there with these odds, and whoever does not with the rest. */
    REQUIRE(fabs(weights[1] - odds) < 1e-12 && fabs(weights[0] + weights[1] - 1) < 1e-12);
    ANSWERS(0, elisa_agent_goals_expect(2, ALL(ends), ALL(targets), ALL(chances), ALL(values), ALL(query), ALL(priors), ALL(weights), 1.0, 0, ALL(moves)));
    REQUIRE(fabs(moves[1] - (odds * odds + (1 - odds) * (1 - odds))) < 1e-12);
    ANSWERS(SHAPE, elisa_agent_goals_infer(2, ALL(ends), ALL(targets), ALL(chances), ALL(values), ALL(evidence), ALL(priors), 1.0, 0, weights, 1));
    ANSWERS(MALFORMED, elisa_agent_goals_infer(2, ALL(ends), ALL(targets), ALL(chances), ALL(values), evidence, 1, ALL(priors), 1.0, 0, ALL(weights)));

    const int64_t choices[2] = {0 * 2 + 1, 1 * 2 + 1}, path_ends[1] = {2};
    double fitted[2] = {0, 0};
    ANSWERS(0, elisa_agent_goals_fit(2, ALL(ends), ALL(targets), ALL(chances), ALL(values), ALL(choices), ALL(path_ends), 1.0, 0.1, 100, ALL(fitted)));
    REQUIRE(fitted[1] > 0.1 && fitted[0] < 0);
}

int main(void) {
    watched();
    return 0;
}
