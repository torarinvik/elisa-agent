/* Merges evaluations, compares outcomes, averages reports, pairs contradictions and finds the nodes of a new version. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_gating.h"
#include "require.h"

enum { SHAPE = 20, SETTING = 23, REPEATED = 243, DISAGREE = 244, BUDGET = 245 };
#define ALL(array) (array), sizeof(array) / sizeof *(array)

/* Two evaluations of route 1 around one of route 0. They share record 2. */
static void merged(void) {
    const int64_t routes[3] = {1, 0, 1}, ends[3] = {2, 3, 5}, records[5] = {0, 2, 2, 2, 1};
    const uint8_t right[5] = {1, 0, 1, 0, 1}, wrong[5] = {1, 0, 1, 1, 1};
    int64_t route_ends[2], places[5];
    ANSWERS(0, elisa_agent_merge_evaluations(ALL(routes), ALL(ends), ALL(records), ALL(right), 2, NULL, 0, 4, ALL(route_ends), ALL(places)));
    REQUIRE(route_ends[0] == 1 && route_ends[1] == 4);
    REQUIRE(places[0] == 2 && places[1] == 0 && places[2] == 1 && places[3] == 4);
    const int64_t standing[5] = {1, -1, -1, -1, -1};
    ANSWERS(0, elisa_agent_merge_evaluations(ALL(routes), ALL(ends), ALL(records), ALL(right), 2, ALL(standing), 3, ALL(route_ends), ALL(places)));
    REQUIRE(route_ends[1] == 3 && places[1] == 1 && places[2] == 4);
    ANSWERS(BUDGET, elisa_agent_merge_evaluations(ALL(routes), ALL(ends), ALL(records), ALL(right), 2, NULL, 0, 3, ALL(route_ends), ALL(places)));
    ANSWERS(DISAGREE, elisa_agent_merge_evaluations(ALL(routes), ALL(ends), ALL(records), ALL(wrong), 2, NULL, 0, 4, ALL(route_ends), ALL(places)));
    const int64_t twice[5] = {2, 2, 2, 2, 1};
    ANSWERS(REPEATED, elisa_agent_merge_evaluations(ALL(routes), ALL(ends), ALL(twice), ALL(right), 2, NULL, 0, 4, ALL(route_ends), ALL(places)));
    const int64_t short_ends[3] = {2, 3, 4};
    ANSWERS(SHAPE, elisa_agent_merge_evaluations(ALL(routes), ALL(short_ends), ALL(records), ALL(right), 2, NULL, 0, 4, ALL(route_ends), ALL(places)));
    int64_t losses, wins;
    ANSWERS(0, elisa_agent_compare_outcomes(ALL(right), ALL(wrong), &losses, 1, &wins, 1));
    REQUIRE(losses == 0 && wins == 1);
    const int64_t keys[3] = {2, 0, 2};
    const double reports[3] = {0.25, 0.5, 0.75}, high[3] = {0.25, 1.5, 0.75};
    const uint8_t refuted[4] = {1, 0, 0, 0};
    double means[4];
    ANSWERS(0, elisa_agent_mean_reports(ALL(keys), ALL(reports), ALL(refuted), ALL(means)));
    REQUIRE(means[0] == 1 && means[1] == 0 && means[2] == 0.5 && means[3] == 0);
    ANSWERS(SETTING, elisa_agent_mean_reports(ALL(keys), ALL(high), ALL(refuted), ALL(means)));
}

/* Different labels contradict each other. */
static void paired(void) {
    const int64_t keys[6] = {0, 1, 0, 0, 1, 0};
    const int labels[6] = {5, 5, 5, 6, 5, 6};
    uintptr_t pairing;
    int64_t compared[2], pairs[6], count;
    uint32_t contradicts = 0;
    int asked = 0;
    ANSWERS(0, elisa_agent_pairing_open(ALL(keys), &pairing, 1));
    for (;; asked++) {
        ANSWERS(0, elisa_agent_pairing_next(pairing, contradicts, ALL(compared)));
        if (compared[0] < 0) break;
        REQUIRE(keys[compared[0]] == keys[compared[1]] && compared[0] < compared[1]);
        contradicts = labels[compared[0]] != labels[compared[1]];
    }
    REQUIRE(asked == 4);
    ANSWERS(0, elisa_agent_pairing_pairs(pairing, ALL(pairs), &count, 1));
    REQUIRE(count == 2 && pairs[0] == 0 && pairs[1] == 3 && pairs[2] == 2 && pairs[3] == 5);
    ANSWERS(SHAPE, elisa_agent_pairing_pairs(pairing, pairs, 3, &count, 1));
    elisa_agent_pairing_close(pairing);
    const int64_t unknown[2] = {0, 2};
    ANSWERS(SHAPE, elisa_agent_pairing_open(ALL(unknown), &pairing, 1));
}

/* f(g(x), x), where only g changes. */
static void rewired(void) {
    const int64_t nodes[18] = {0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 0, 1, 2, 0}, links[3] = {0, 1, 0};
    const uint8_t changed[2] = {0, 1};
    int64_t places[3], count;
    ANSWERS(0, elisa_agent_changed_nodes(ALL(nodes), ALL(links), 2, ALL(changed), ALL(places), &count, 1));
    REQUIRE(count == 2 && places[0] == 1 && places[1] == 2);
    ANSWERS(SHAPE, elisa_agent_changed_nodes(ALL(nodes), ALL(links), 3, ALL(changed), ALL(places), &count, 1));
}

int main(void) {
    merged();
    paired();
    rewired();
    puts("gating: ok");
    return 0;
}
