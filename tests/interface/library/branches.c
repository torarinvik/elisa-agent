/* Plans that branch on what is seen, through elisa_agent_acting.h alone. One of two doors hides a prize: action 0 looks,
 * and actions 1 and 2 open a door. A place is 2 * the door with the prize + whether a door was opened. */
#include <math.h>

#include "elisa_agent.h"
#include "elisa_agent_acting.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, BUDGET = 91, MALFORMED = 280, STOPPED = 281 };
enum { NOTHING, LEFT, RIGHT, PRIZE };

typedef struct {
    int64_t asked, stop_at;
    double left;
} Doors;

static int32_t moved(void *context, int64_t place, int64_t action, int64_t *leads, double *paid) {
    Doors *doors = context;
    if (++doors->asked == doors->stop_at) return 1;
    const int64_t prize = place / 2, opened = place % 2;
    leads[0] = action == 0 ? place : 2 * prize + 1;
    leads[1] = action == 0 ? (prize == 0 ? LEFT : RIGHT) : action - 1 == prize ? PRIZE : NOTHING;
    *paid = action == 0 ? -0.1 : !opened && action - 1 == prize;
    return 0;
}

static int32_t horizon(void *context, const int64_t *places, size_t n, const double *weights, size_t m, double *said) {
    (void)context, (void)places, (void)weights;
    REQUIRE(n == m);
    *said = 0;
    return 0;
}

/* Opens the door that it holds to be likelier, once it is sure, and looks before. */
static int64_t followed(void *context, const int64_t *places, size_t n, const double *weights, size_t m) {
    (void)context;
    REQUIRE(n == m && n > 0);
    return n == 1 && weights[0] == 1 ? 1 + places[0] / 2 : 0;
}

int main(void) {
    Doors doors = {0};
    ElisaAgentBranchCaller caller = {(uintptr_t)moved, (uintptr_t)horizon, (uintptr_t)&doors};
    const int64_t places[] = {0, 2}, reversed[] = {2, 0}, twice[] = {2, 2};
    const double even[] = {0.5, 0.5};
    int64_t node, again, action, outcomes[4], nodes[4];
    double worth, chances[4];
    size_t count;
    uintptr_t branches;
    ANSWERS(MALFORMED, elisa_agent_branches_open(3, 100, 1.5, &branches, 1));
    ANSWERS(0, elisa_agent_branches_open(3, 100, 1, &branches, 1));
    ANSWERS(0, elisa_agent_branches_plan(branches, &caller, places, 2, even, 2, 2, &node, 1));
    ANSWERS(SMALL, elisa_agent_branches_read(branches, node, &action, 1, &worth, 1, outcomes, 1, chances, 1, nodes, 1, &count, 1));
    ANSWERS(0, elisa_agent_branches_read(branches, node, &action, 1, &worth, 1, outcomes, 4, chances, 4, nodes, 4, &count, 1));
    REQUIRE(action == 0 && fabs(worth - 0.9) < 1e-12 && count == 2 && chances[0] == 0.5); /* it looks first */
    for (int side = 0; side < 2; side++) {
        int64_t then, last[4], leaves[4];
        ANSWERS(0, elisa_agent_branches_read(branches, nodes[side], &then, 1, &worth, 1, last, 4, chances, 4, leaves, 4, &count, 1));
        REQUIRE(then == outcomes[side] && worth == 1 && count == 1 && last[0] == PRIZE);
    }
    const int64_t asked = doors.asked;
    ANSWERS(0, elisa_agent_branches_plan(branches, &caller, reversed, 2, even, 2, 2, &again, 1));
    REQUIRE(again == node && doors.asked == asked);
    ANSWERS(MALFORMED, elisa_agent_branches_plan(branches, &caller, twice, 2, even, 2, 2, &again, 1));
    ANSWERS(BUDGET, elisa_agent_branches_plan(branches, &caller, places, 2, even, 2, 9, &again, 1));
    ANSWERS(SHAPE, elisa_agent_branches_read(branches, 1 << 20, &action, 1, &worth, 1, outcomes, 4, chances, 4, nodes, 4, &count, 1));
    elisa_agent_branches_close(branches);

    doors = (Doors){.stop_at = 2};
    ANSWERS(0, elisa_agent_branches_open(3, 100, 1, &branches, 1));
    ANSWERS(STOPPED, elisa_agent_branches_plan(branches, &caller, places, 2, even, 2, 2, &node, 1));
    ANSWERS(0, elisa_agent_branches_plan(branches, &caller, places, 2, even, 2, 2, &node, 1)); /* and goes on */
    elisa_agent_branches_close(branches);

    ElisaAgentBranchCaller policy = {(uintptr_t)moved, (uintptr_t)followed, (uintptr_t)&doors};
    ANSWERS(0, elisa_agent_policy_worth(&policy, places, 2, even, 2, 2, 1, &worth, 1));
    REQUIRE(fabs(worth - 0.9) < 1e-12);

    int64_t held = 0;
    ANSWERS(0, elisa_agent_branches_open(3, 100, 1, &branches, 1));
    for (int round = 0; round < 40000; round++) {
        if (round == 10000) held = most_held();
        ANSWERS(0, elisa_agent_branches_plan(branches, &caller, places, 2, even, 2, 2, &node, 1));
        ANSWERS(0, elisa_agent_policy_worth(&policy, places, 2, even, 2, 3, 1, &worth, 1));
    }
    REQUIRE(most_held() - held < 2 << 20);
    elisa_agent_branches_close(branches);
    return 0;
}
