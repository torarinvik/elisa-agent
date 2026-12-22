/* Infers goals and plans over typed contracts through elisa_agent_planning.h. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_planning.h"

enum { SMALL = 7, SHAPE = 20, MALFORMED = 90, EXCEEDED = 91 };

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

/* The types a, b, c and seq[?], numbered from 0. Contract 0 makes a c of two of a kind of a, contract 1 a b of an a. */
static void typed(void) {
    const int64_t arities[4] = {0, 0, 0, 1}, contracts[5] = {2, 0, 0, 1, 0}, contract_ends[2] = {3, 5}, contract_slots[2] = {0, 0};
    /* Two a give a c, a sequence of a gives a sequence of b, and a b gives nothing asked for. */
    const int64_t givens[5] = {0, 0, 3, 0, 1}, given_ends[3] = {2, 4, 5}, goals[4] = {2, 3, 1, 2}, goal_ends[3] = {1, 3, 4};
    const int64_t limits[4] = {1 << 16, 1 << 16, 1 << 16, 1 << 16};
    /* The second a, the first one, contract 0 of the first and the second, and that node as the root. */
    const int64_t wanted[] = {-1, 1, 1, 0, -1, -1, 1, 0, 0, 0, 2, 1, 0, 0, 2};
    int64_t plans[64], plan_ends[3], statuses[3], answered;
    ANSWERS(SMALL, elisa_agent_plan_types(ALL(arities), ALL(contracts), ALL(contract_ends), NULL, 0, NULL, 0, NULL, 0, NULL, 0, ALL(contract_slots), 3,
                                          ALL(givens), ALL(given_ends), ALL(goals), ALL(goal_ends), 4, ALL(limits), 0, plans, 4, ALL(plan_ends),
                                          ALL(statuses), &answered, 1));
    REQUIRE(answered == 0);
    ANSWERS(0, elisa_agent_plan_types(ALL(arities), ALL(contracts), ALL(contract_ends), NULL, 0, NULL, 0, NULL, 0, NULL, 0, ALL(contract_slots), 3,
                                      ALL(givens), ALL(given_ends), ALL(goals), ALL(goal_ends), 4, ALL(limits), 0, ALL(plans), ALL(plan_ends),
                                      ALL(statuses), &answered, 1));
    REQUIRE(answered == 3 && statuses[0] == 0 && statuses[1] == 0 && statuses[2] == 0);
    REQUIRE(plan_ends[0] == sizeof wanted / sizeof *wanted && memcmp(plans, wanted, sizeof wanted) == 0);
    /* The second maps contract 1, and the third request has no plan. */
    REQUIRE(plan_ends[1] == 35 && plans[plan_ends[1] - 1] == 3 && plans[29] == -2 && plan_ends[2] == plan_ends[1]);
}

int main(void) {
    watched();
    typed();
    return 0;
}
