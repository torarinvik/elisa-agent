/* Exchanges experts, adds up their risks, and chooses answers and tests from evidence. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_judging.h"
#include "require.h"

enum { SHAPE = 20, SETTING = 23 };
#define ALL(array) (array), sizeof(array) / sizeof *(array)

static int near(double left, double right) { return fabs(left - right) < 1e-12; }

/* The seed alone decides what is kept. */
static void sampled(void) {
    enum { TOTAL = 1000 };
    int64_t kept[TOTAL], again[TOTAL], count, second;
    ANSWERS(0, elisa_agent_sampled_places(7, 0.25, TOTAL, ALL(kept), &count, 1));
    ANSWERS(0, elisa_agent_sampled_places(7, 0.25, TOTAL, ALL(again), &second, 1));
    REQUIRE(count > 180 && count < 320 && count == second && memcmp(kept, again, count * sizeof *kept) == 0);
    for (int64_t place = 1; place < count; place++) REQUIRE(kept[place - 1] < kept[place] && kept[place] < TOTAL);
    ANSWERS(0, elisa_agent_sampled_places(7, 1, TOTAL, ALL(kept), &count, 1));
    REQUIRE(count == TOTAL && kept[TOTAL - 1] == TOTAL - 1);
    ANSWERS(0, elisa_agent_sampled_places(7, 0, TOTAL, ALL(kept), &count, 1));
    REQUIRE(count == 0);
    ANSWERS(SETTING, elisa_agent_sampled_places(7, 1.5, TOTAL, ALL(kept), &count, 1));
    ANSWERS(SHAPE, elisa_agent_sampled_places(7, 0.5, TOTAL + 1, ALL(kept), &count, 1));
}

/* Experts 0, 2 and 3 have one contract. Expert 3 is right where 0 is wrong, eleven times of twelve. */
static void exchanged(void) {
    const int64_t contracts[4] = {7, 8, 7, 7}, starts[4] = {0, -1, 12, 24}, lengths[4] = {12, 0, 12, 12};
    uint8_t outcomes[36] = {0};
    memset(outcomes + 24, 1, 11);
    int64_t made[16], order[4], count;
    double chances[8];
    ANSWERS(0, elisa_agent_exchange_experts(ALL(contracts), ALL(starts), ALL(lengths), ALL(outcomes), 0.05, ALL(made), ALL(chances), ALL(order), &count, 1));
    REQUIRE(count == 1 && made[0] == 0 && made[1] == 3 && made[2] == 11 && made[3] == 0);
    REQUIRE(near(chances[0], pow(2, -11)) && chances[1] == 0.025);
    REQUIRE(order[0] == 3 && order[1] == 1 && order[2] == 2 && order[3] == 0);
    ANSWERS(SETTING, elisa_agent_exchange_experts(ALL(contracts), ALL(starts), ALL(lengths), ALL(outcomes), 1.5, ALL(made), ALL(chances), ALL(order), &count, 1));
    const int64_t uneven[4] = {12, 0, 11, 12};
    ANSWERS(SHAPE, elisa_agent_exchange_experts(ALL(contracts), ALL(starts), ALL(uneven), ALL(outcomes), 0.05, ALL(made), ALL(chances), ALL(order), &count, 1));
    const int64_t experts[4] = {5, 9, 5, 2};
    const double reports[4] = {0.25, 0.5, 0.25, 0.75};
    int64_t charged[4];
    double totals[4];
    ANSWERS(0, elisa_agent_charge_experts(ALL(experts), ALL(reports), ALL(charged), ALL(totals), &count, 1));
    REQUIRE(count == 3 && charged[0] == 2 && totals[0] == 0.75 && charged[1] == 5 && totals[1] == 0.5 && charged[2] == 9);
}

/* The first case's alternatives lead twice to answer 4, the second case has none, and the third's charge is unknown. */
static void answered(void) {
    const int64_t ends[3] = {3, 3, 4}, answers[4] = {4, 6, 4, 1};
    const double weights[4] = {0.5, 0.1, 0.4, 1}, charges[4] = {0, 0, 0.5, -1}, before[3] = {0.1, 0, 0};
    int64_t chosen[3], answer, agreeing;
    double bounds[3];
    ANSWERS(0, elisa_agent_supported_answers(ALL(ends), ALL(answers), ALL(weights), ALL(charges), ALL(before), 0.5, ALL(chosen), ALL(bounds)));
    REQUIRE(chosen[0] == 4 && near(bounds[0], 0.4) && chosen[1] == -1 && bounds[1] == 1 && chosen[2] == -1 && bounds[2] == 1);
    const uint8_t accepted[3] = {1, 0, 1};
    const double risks[3] = {0.5, 0, -1};
    ANSWERS(0, elisa_agent_verified_answers(ALL(accepted), ALL(risks), 0.1, 0.5, 0.25, ALL(chosen), ALL(bounds)));
    REQUIRE(chosen[0] == 0 && near(bounds[0], 0.2) && chosen[1] == -1 && chosen[2] == -1 && bounds[2] == 1);
    ANSWERS(0, elisa_agent_majority_answer(answers, 3, 3, &answer, 1, &agreeing, 1));
    REQUIRE(answer == 4 && agreeing == 2);
    ANSWERS(0, elisa_agent_majority_answer(answers, 3, 4, &answer, 1, &agreeing, 1));
    REQUIRE(answer == -1 && agreeing == 0);
    /* One stratum of twenty cases that are all right at the first rank and wrong at the second. */
    int64_t strata[20] = {0};
    uint8_t right[40];
    for (int place = 0; place < 40; place++) right[place] = place % 2 == 0;
    ANSWERS(0, elisa_agent_rate_table(ALL(strata), ALL(right), 2, 0.1, bounds, 2));
    REQUIRE(bounds[0] > 0.85 && bounds[0] < pow(0.05, 0.05) + 1e-9 && bounds[1] == 0);
    ANSWERS(SHAPE, elisa_agent_rate_table(ALL(strata), ALL(right), 2, 0.1, bounds, 3));
}

static void asked(void) {
    /* Three rules for two tests. */
    const int64_t outcomes[6] = {1, 1, 1, 2, 1, 3}, shown[2] = {1, 2};
    uint8_t kept[3];
    int64_t test, count;
    ANSWERS(0, elisa_agent_fitting_rules(ALL(outcomes), ALL(shown), ALL(kept)));
    REQUIRE(!kept[0] && kept[1] && !kept[2]);
    ANSWERS(0, elisa_agent_splitting_test(ALL(outcomes), 2, &test, 1));
    REQUIRE(test == 1);
    const double prior[2] = {0.5, 0.5}, likelihoods[6] = {1, 0, 0, 0.5, 0.5, 0};
    double rows[9], worth;
    ANSWERS(0, elisa_agent_test_posteriors(ALL(prior), ALL(likelihoods), 3, ALL(rows), &count, 1));
    REQUIRE(count == 2 && rows[0] == 0.75 && near(rows[1], 2. / 3) && rows[3] == 0.25 && rows[4] == 0 && rows[5] == 1);
    const double chances[2] = {rows[0], rows[3]}, after[2] = {rows[1], rows[5]};
    ANSWERS(0, elisa_agent_test_gain(ALL(chances), ALL(after), 0.5, 4, 0.5, &worth, 1));
    REQUIRE(near(worth, 4 * (0.75 * (2. / 3 - 0.5) + 0.25 * 0.5) - 0.5));
    const double wrong[2] = {0.5, 0.6};
    ANSWERS(SETTING, elisa_agent_test_posteriors(ALL(wrong), ALL(likelihoods), 3, ALL(rows), &count, 1));
}

int main(void) {
    sampled();
    exchanged();
    answered();
    asked();
    puts("judging: ok");
    return 0;
}
