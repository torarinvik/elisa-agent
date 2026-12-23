/* Ways to a goal and what is kept of them, through elisa_agent_acting.h alone. States lie on a line: action 0 goes on by
 * one and action 1 by three, but not from a multiple of five, where that is unknown. */
#include "elisa_agent.h"
#include "elisa_agent_acting.h"
#include "require.h"

enum { SMALL = 87, SPENT = 91, MALFORMED = 280, STOPPED = 281, NOWHERE = 284, FULL = 285 };

typedef struct {
    int64_t goal, end, calls, stop_at;
} Line;

static int64_t predicted(void *context, int64_t state, int64_t action, int64_t *next) {
    Line *line = context;
    if (++line->calls == line->stop_at) return -1;
    if (action == 1 && state % 5 == 0) return 1;
    *next = state + (action == 1 ? 3 : 1);
    if (*next > line->end) *next = line->end;
    return *next == line->goal ? 2 : 0;
}

static int64_t walked(const int64_t *actions, size_t count, int64_t state) {
    for (size_t place = 0; place < count; place++) {
        REQUIRE(actions[place] == 0 || state % 5 != 0);
        state += actions[place] == 1 ? 3 : 1;
    }
    return state;
}

int main(void) {
    Line line = {.goal = 12, .end = 100};
    const uintptr_t entry = (uintptr_t)predicted, context = (uintptr_t)&line;
    int64_t states[64], actions[64], action;
    size_t count;
    uint32_t searched;
    ANSWERS(0, elisa_agent_way_shortest(entry, context, 0, 2, 1000, 1000, states, 64, actions, 64, &count, 1));
    REQUIRE(walked(actions, count, 0) == 12 && states[0] == 0 && count == 6);
    ANSWERS(SMALL, elisa_agent_way_shortest(entry, context, 0, 2, 1000, 1000, states, 5, actions, 5, &count, 1));
    REQUIRE(count == 6);
    ANSWERS(SPENT, elisa_agent_way_shortest(entry, context, 0, 2, 4, 1000, states, 64, actions, 64, &count, 1));
    ANSWERS(FULL, elisa_agent_way_shortest(entry, context, 0, 2, 1000, 4, states, 64, actions, 64, &count, 1));
    ANSWERS(NOWHERE, elisa_agent_way_shortest(entry, context, 13, 2, 1000, 1000, states, 64, actions, 64, &count, 1));
    ANSWERS(MALFORMED, elisa_agent_way_shortest(entry, context, -1, 2, 1000, 1000, states, 64, actions, 64, &count, 1));
    line.stop_at = line.calls + 3;
    ANSWERS(STOPPED, elisa_agent_way_shortest(entry, context, 0, 2, 1000, 1000, states, 64, actions, 64, &count, 1));

    const int64_t waypoints[] = {4, 8, 70};
    const double estimates[] = {4, 2, 1};
    ANSWERS(0, elisa_agent_way_through(entry, context, 0, 2, waypoints, 3, estimates, 3, 3, 1000, states, 64, actions, 64, &count, 1));
    REQUIRE(walked(actions, count, 0) == 12);
    ANSWERS(MALFORMED, elisa_agent_way_through(entry, context, 0, 2, waypoints, 3, estimates, 2, 3, 1000, states, 64, actions, 64, &count, 1));

    uintptr_t follower;
    ANSWERS(0, elisa_agent_way_follower_open(&follower, 1));
    int64_t state = 0, held = 0;
    for (int round = 0; round < 60000; round++) {
        if (round == 15000) held = most_held();
        ANSWERS(0, elisa_agent_way_follower_next(follower, entry, context, state, 2, 1000, 1000, &action, 1, &searched, 1));
        REQUIRE(searched == (state == 0)); /* the way kept covers the rest */
        REQUIRE(predicted(&line, state, action, &state) != 1);
        if (state == 12) state = 0;
    }
    REQUIRE(most_held() - held < 2 << 20);
    ANSWERS(0, elisa_agent_way_follower_drop(follower));
    ANSWERS(NOWHERE, elisa_agent_way_follower_next(follower, entry, context, 13, 2, 1000, 1000, &action, 1, &searched, 1));
    elisa_agent_way_follower_close(follower);

    const int64_t one[] = {0, 4, 7, 4, 12}, other[] = {4, 7, 12};
    double left[8];
    uintptr_t counts;
    ANSWERS(0, elisa_agent_waypoints_open(&counts, 1));
    ANSWERS(0, elisa_agent_waypoints_learn(counts, one, 5));
    ANSWERS(0, elisa_agent_waypoints_learn(counts, other, 3));
    ANSWERS(0, elisa_agent_waypoints_most(counts, 0.6, states, 8, left, 8, &count, 1));
    REQUIRE(count == 1 && states[0] == 7 && left[0] == 1.5);
    ANSWERS(0, elisa_agent_waypoints_most(counts, 0.5, states, 8, left, 8, &count, 1));
    REQUIRE(count == 2 && states[0] == 4 && left[0] == 3);
    ANSWERS(SMALL, elisa_agent_waypoints_most(counts, 0.5, states, 1, left, 1, &count, 1));
    elisa_agent_waypoints_close(counts);
    return 0;
}
