/* What acting is worth, what another wants and what a choice is worth, through elisa_agent_acting.h alone. The world is a
 * line of places: move 0 stays, 1 goes left and 2 right. Goal g values place g. */
#include <math.h>

#include "elisa_agent.h"
#include "elisa_agent_acting.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 280, STOPPED = 281, UNBOUNDED = 282, IMPOSSIBLE = 283 };
enum { MOVES = 3 };

typedef struct {
    int64_t places, asked, valued, stop_at;
    double slip, high;
} Line;

static int64_t limited(const Line *line, int64_t place) { return place < 0 ? 0 : place >= line->places ? line->places - 1 : place; }

static int64_t outcomes(void *context, int64_t state, int64_t move, int64_t *targets, double *chances, size_t room) {
    Line *line = context;
    line->asked++;
    if (state == line->stop_at) return -1;
    const int64_t steps[] = {0, -1, 1, 0};
    const int64_t world = move / (MOVES + 1), step = steps[move % (MOVES + 1)];
    if (room < 2) return 2;
    targets[0] = limited(line, state + (world == 1 ? 0 : step)); /* among others it cannot move */
    targets[1] = state;
    chances[0] = 1 - line->slip;
    chances[1] = line->slip;
    return 2;
}

static int32_t worth(void *context, int64_t goal, int64_t state, double *said) {
    Line *line = context;
    line->valued++;
    *said = state == goal ? line->high : 0;
    return 0;
}

/* Every state leads to 300 states, which do not fit at first. */
static int64_t wide(void *context, int64_t state, int64_t move, int64_t *targets, double *chances, size_t room) {
    (void)context, (void)state, (void)move;
    for (size_t place = 0; place < 300 && room >= 300; place++) targets[place] = (int64_t)place, chances[place] = 1.0 / 300;
    return 300;
}

static int close_to(double one, double other) { return fabs(one - other) < 1e-12; }

static void test_prospects(void) {
    Line line = {.places = 5, .stop_at = -1, .slip = 0.25, .high = 1};
    ElisaAgentActingCaller caller = {(uintptr_t)outcomes, (uintptr_t)worth, (uintptr_t)&line};
    uintptr_t prospects;
    double value;
    int64_t move;
    ANSWERS(MALFORMED, elisa_agent_prospects_open(0, MOVES, 0, &prospects, 1));
    ANSWERS(0, elisa_agent_prospects_open(5, MOVES, 0, &prospects, 1));
    ANSWERS(0, elisa_agent_prospects_worth(prospects, &caller, 4, 2, 2, &value, 1));
    REQUIRE(close_to(value, 0.75 * 0.75));
    ANSWERS(0, elisa_agent_prospects_move(prospects, &caller, 4, 2, 2, &move, 1));
    REQUIRE(move == 2);
    ANSWERS(0, elisa_agent_prospects_worth(prospects, &caller, 4, 4, 0, &value, 1));
    REQUIRE(value == 1);
    for (int64_t goal = 0; goal < 5; goal++)
        for (int64_t place = 0; place < 5; place++) ANSWERS(0, elisa_agent_prospects_worth(prospects, &caller, goal, place, 9, &value, 1));
    REQUIRE(line.asked == 5 * MOVES && line.valued == 5 * 5); /* each question once */
    ANSWERS(MALFORMED, elisa_agent_prospects_worth(prospects, &caller, 5, 0, 1, &value, 1));
    ANSWERS(MALFORMED, elisa_agent_prospects_move(prospects, &caller, 0, 0, 0, &move, 1));
    ANSWERS(SHAPE, elisa_agent_prospects_move(prospects, &caller, 0, 0, 1, &move, 0));
    elisa_agent_prospects_close(prospects);
}

static void test_watching(void) {
    Line line = {.places = 5, .stop_at = -1, .high = 1};
    ElisaAgentActingCaller caller = {(uintptr_t)outcomes, (uintptr_t)worth, (uintptr_t)&line};
    const double weights[] = {1, 0, 0, 0, 1}, turned[] = {3, 0, 0, 0, 1}, none[] = {0, 0, 0, 0, 0};
    double now[5], chances[MOVES], before[5];
    uintptr_t watching;
    ANSWERS(MALFORMED, elisa_agent_watching_open(none, 5, MOVES, 3, 0, &watching, 1));
    ANSWERS(0, elisa_agent_watching_open(weights, 5, MOVES, 3, 0, &watching, 1));
    ANSWERS(0, elisa_agent_watching_seen(watching, &caller, 2, 2, 2));
    ANSWERS(0, elisa_agent_watching_weights(watching, now, 5));
    /* Going right rules out the left end: it takes chance 1/3 there, and at the right end e^3 / (e^3 + 2). */
    const double right = exp(3) / (exp(3) + 2), left = 1 / (exp(3) + 2);
    REQUIRE(close_to(now[4], right / (right + left)) && now[1] == 0);
    ANSWERS(0, elisa_agent_watching_chances(watching, &caller, 4, 3, 1, chances, MOVES));
    REQUIRE(close_to(chances[2], right));
    ANSWERS(0, elisa_agent_watching_expected(watching, &caller, 3, 1, chances, MOVES));
    REQUIRE(close_to(chances[0] + chances[1] + chances[2], 1) && chances[2] > chances[1]);
    ANSWERS(MALFORMED, elisa_agent_watching_seen(watching, &caller, 2, MOVES, 2));
    ANSWERS(MALFORMED, elisa_agent_watching_seen(watching, &caller, 2, 0, 0));
    ANSWERS(MALFORMED, elisa_agent_watching_weights(watching, now, 4));
    ANSWERS(0, elisa_agent_watching_weights(watching, before, 5));
    for (int place = 0; place < 5; place++) REQUIRE(before[place] == now[place]);
    ANSWERS(0, elisa_agent_watching_afresh(watching, turned, 5));
    ANSWERS(0, elisa_agent_watching_weights(watching, now, 5));
    REQUIRE(close_to(now[0], 0.75) && close_to(now[4], 0.25));
    ANSWERS(MALFORMED, elisa_agent_watching_afresh(watching, none, 5));
    ANSWERS(0, elisa_agent_watching_afresh(watching, NULL, 0));

    /* What is worked out is kept, so that watching on takes no more memory. */
    int64_t held = 0;
    for (int round = 0; round < 400000; round++) {
        if (round == 100000) held = most_held();
        ANSWERS(0, elisa_agent_watching_seen(watching, &caller, round % 5, round % MOVES, 1 + round % 7));
        ANSWERS(0, elisa_agent_watching_expected(watching, &caller, round % 5, 3, chances, MOVES));
        if (round % 50 == 0) ANSWERS(0, elisa_agent_watching_afresh(watching, NULL, 0));
    }
    REQUIRE(most_held() - held < 2 << 20);
    elisa_agent_watching_close(watching);

    line.stop_at = 3;
    ANSWERS(0, elisa_agent_watching_open(weights, 5, MOVES, 3, 0, &watching, 1));
    ANSWERS(STOPPED, elisa_agent_watching_seen(watching, &caller, 2, 2, 2));
    line.stop_at = -1;
    ANSWERS(0, elisa_agent_watching_seen(watching, &caller, 2, 2, 2)); /* and goes on */
    elisa_agent_watching_close(watching);
    line.high = INFINITY;
    ANSWERS(0, elisa_agent_watching_open(weights, 5, MOVES, 3, 0, &watching, 1));
    ANSWERS(UNBOUNDED, elisa_agent_watching_seen(watching, &caller, 3, 2, 1));
    elisa_agent_watching_close(watching);
    line.high = 1e200;
    ANSWERS(0, elisa_agent_watching_open(weights + 4, 1, MOVES, 1e200, 0, &watching, 1));
    ANSWERS(IMPOSSIBLE, elisa_agent_watching_seen(watching, &caller, 1, 2, 1));
    elisa_agent_watching_close(watching);
}

static void test_choices(void) {
    Line line = {.places = 5, .stop_at = -1, .high = 1};
    ElisaAgentActingCaller caller = {(uintptr_t)outcomes, (uintptr_t)worth, (uintptr_t)&line};
    int64_t states[300];
    size_t count;
    ANSWERS(SMALL, elisa_agent_acting_reached(&caller, MOVES, 2, 1, states, 2, &count, 1));
    REQUIRE(count == 3);
    ANSWERS(0, elisa_agent_acting_reached(&caller, MOVES, 2, 1, states, 5, &count, 1));
    REQUIRE(count == 3 && states[0] == 2 && states[1] == 1 && states[2] == 3);
    ElisaAgentActingCaller broad = {(uintptr_t)wide, 0, 0};
    ANSWERS(0, elisa_agent_acting_reached(&broad, 1, 0, 2, states, 300, &count, 1));
    REQUIRE(count == 300 && states[299] == 299);
    /* It can reach either end of three places alone, and nothing among others. */
    line.places = 3;
    const double weights[] = {1, 0, 1};
    double parts[6];
    ANSWERS(0, elisa_agent_choice_parts(&caller, weights, 3, MOVES, 1, 1, parts, 6));
    REQUIRE(close_to(parts[0], log(3)) && parts[1] == 1 && parts[2] == 1 && parts[3] == 1 && parts[4] == 0 && parts[5] == 0);
    ANSWERS(MALFORMED, elisa_agent_choice_parts(&caller, weights, 3, MOVES, 1, 0, parts, 6));
    ANSWERS(MALFORMED, elisa_agent_choice_parts(&caller, weights + 1, 1, MOVES, 1, 1, parts, 6));
    int64_t held = 0;
    for (int round = 0; round < 40000; round++) {
        if (round == 10000) held = most_held();
        ANSWERS(0, elisa_agent_choice_parts(&caller, weights, 3, MOVES, 1, 3, parts, 6));
    }
    REQUIRE(most_held() - held < 2 << 20);
}

static void test_floors(void) {
    const double floors[] = {1, -INFINITY, 2}, levels[] = {0, 9, 2, /**/ 1, 1, 3, /**/ 1, 2, 2, /**/ 0.5, 0, 2};
    double totals[4], shortfalls[4], price;
    size_t best;
    ANSWERS(0, elisa_agent_floors_weigh(levels, 12, floors, 3, 1e-9, totals, 4, shortfalls, 4, &best, 1, &price, 1));
    REQUIRE(best == 1 && totals[0] == 11 && shortfalls[0] == 1 && shortfalls[1] == 0 && shortfalls[3] == 0.5);
    REQUIRE(price == (11 - 2.5) / 0.5);
    ANSWERS(0, elisa_agent_floors_weigh(levels, 3, floors, 3, 1e-9, totals, 1, shortfalls, 1, &best, 1, &price, 1));
    REQUIRE(best == 0 && price == 0);
    ANSWERS(SHAPE, elisa_agent_floors_weigh(levels, 11, floors, 3, 1e-9, totals, 4, shortfalls, 4, &best, 1, &price, 1));
}

static void test_looks(void) {
    const double belief[] = {0.5, 0.5}, worths[] = {1, 0, /**/ 0, 1}, tells[] = {1, 0, /**/ 0, 1}, broken[] = {1, 0, /**/ 0, 2};
    const double both[] = {1, 1, /**/ 1, 0, 0, 1}, prices[] = {0, 0.1}, first[] = {1, 0}, never[] = {0, 0};
    const int64_t outcomes[] = {1, 2};
    int64_t action, look;
    double worth, gain, left[2];
    ANSWERS(0, elisa_agent_action_best(belief, 2, worths, 4, &action, 1, &worth, 1));
    REQUIRE(action == 0 && worth == 0.5);
    ANSWERS(0, elisa_agent_look_gain(belief, 2, worths, 4, tells, 4, 0.1, 3, &gain, 1));
    REQUIRE(close_to(gain, 3 * 0.5 - 0.1));
    ANSWERS(289, elisa_agent_look_gain(belief, 2, worths, 4, broken, 4, 0.1, 3, &gain, 1));
    ANSWERS(SHAPE, elisa_agent_look_gain(belief, 2, worths, 3, tells, 4, 0.1, 3, &gain, 1));
    ANSWERS(0, elisa_agent_look_best(belief, 2, worths, 4, both, 6, outcomes, 2, prices, 2, 1, &look, 1));
    REQUIRE(look == 1);
    ANSWERS(0, elisa_agent_look_best(belief, 2, worths, 4, both, 2, outcomes, 1, prices, 1, 1, &look, 1));
    REQUIRE(look == -1);
    ANSWERS(0, elisa_agent_look_after(belief, 2, first, 2, left, 2));
    REQUIRE(left[0] == 1 && left[1] == 0);
    ANSWERS(92, elisa_agent_look_after(belief, 2, never, 2, left, 2));
}

static void test_depths(void) {
    const int64_t depths[] = {0, 2, 5}, wrong[] = {0, 5, 2};
    const double costs[] = {0, 0.1, 0.5}, all[] = {0.2, 1, 1}, high[] = {2, 1, 1};
    double losses[3];
    int64_t depth, made, held = 0;
    uintptr_t learned;
    ANSWERS(290, elisa_agent_depths_open(wrong, 3, costs, 3, 0.5, 1, 4, &learned, 1));
    ANSWERS(0, elisa_agent_depths_open(depths, 3, costs, 3, 0.5, 1, 4, &learned, 1));
    ANSWERS(0, elisa_agent_depths_choose(learned, 0, &depth, 1));
    REQUIRE(depth == 5);
    ANSWERS(0, elisa_agent_depths_judge(learned, 0, 1, all, 3));
    ANSWERS(0, elisa_agent_depths_choose(learned, 0, &depth, 1));
    REQUIRE(depth == 2);
    ANSWERS(291, elisa_agent_depths_judge(learned, 0, 1, high, 3));
    ANSWERS(291, elisa_agent_depths_choose(learned, 2, &depth, 1));
    ANSWERS(0, elisa_agent_depths_read(learned, 0, &made, 1, losses, 3));
    REQUIRE(made == 2 && losses[0] == 0.8 && losses[1] == 0 && losses[2] == 0);
    ANSWERS(0, elisa_agent_depths_resume(learned, 1, INT64_MAX, losses, 3));
    ANSWERS(292, elisa_agent_depths_choose(learned, 1, &depth, 1));
    for (int round = 0; round < 400000; round++) {
        if (round == 100000) held = most_held();
        ANSWERS(0, elisa_agent_depths_choose(learned, 0, &depth, 1));
        ANSWERS(0, elisa_agent_depths_judge(learned, 0, 1, all, 3));
    }
    REQUIRE(most_held() - held < 1 << 20);
    elisa_agent_depths_close(learned);
}

int main(void) {
    test_depths();
    test_looks();
    test_floors();
    test_prospects();
    test_watching();
    test_choices();
    return 0;
}
