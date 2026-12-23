/* Admits changes on fresh cases, tests candidates, and follows how ready keys are to change and why they surprise. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_retention.h"
#include "require.h"

enum { SHAPE = 20, SETTING = 23, DISAGREES = 170, FULL = 171, MANY = 400 };
#define ALL(array) (array), sizeof(array) / sizeof *(array)

/* Draws until the pool is too short, and never one case twice. */
static void sampled(void) {
    static int64_t cases[MANY], drawn[MANY];
    static uint8_t right[MANY], marks[MANY], seen[2 * MANY];
    const int64_t routes[2] = {3, 8}, both[2] = {MANY / 2, MANY}, twice[2] = {3, 3}, other = 11, none = 0;
    int64_t decision[2], size[2], used = 0;
    uintptr_t gate;
    for (int64_t place = 0; place < MANY; place++) {
        cases[place] = place;
        right[place] = place % 3 != 0;
    }
    ANSWERS(SHAPE, elisa_agent_gate_open(0, 0.1, 1000, 7, &gate, 1));
    ANSWERS(0, elisa_agent_gate_open(0.2, 0.1, 500, 7, &gate, 1));
    ANSWERS(SHAPE, elisa_agent_gate_add(gate, twice, 2, both, 2, cases, MANY, right, MANY));
    ANSWERS(0, elisa_agent_gate_add(gate, routes, 2, both, 2, cases, MANY, right, MANY));
    ANSWERS(0, elisa_agent_gate_add(gate, routes, 2, both, 2, cases, MANY, right, MANY));
    marks[0] = !right[5];
    ANSWERS(DISAGREES, elisa_agent_gate_add(gate, routes, 1, (int64_t[1]){1}, 1, cases + 5, 1, marks, 1));
    ANSWERS(0, elisa_agent_gate_add(gate, &other, 1, &none, 1, NULL, 0, NULL, 0));
    ANSWERS(FULL, elisa_agent_gate_add(gate, &other, 1, both, 1, cases, MANY / 2, right, MANY / 2));
    for (int64_t number = 0;; number++) {
        ANSWERS(0, elisa_agent_gate_draw(gate, routes, 2, decision, 2));
        ANSWERS(0, elisa_agent_gate_size(gate, 3, size, 2));
        if (decision[0] < 0) {
            REQUIRE(size[1] < decision[1] && number > 0);
            break;
        }
        REQUIRE(decision[0] == number && size[0] == used + decision[1] && size[0] + size[1] == MANY / 2);
        ANSWERS(0, elisa_agent_gate_cases(gate, 3, used, drawn, (size_t)decision[1], marks, (size_t)decision[1]));
        for (int64_t place = 0; place < decision[1]; place++) {
            REQUIRE(drawn[place] < MANY / 2 && !seen[drawn[place]] && marks[place] == right[drawn[place]]);
            seen[drawn[place]] = 1;
        }
        used = size[0];
    }
    /* A drawn case does not come back, and an unused one may. */
    ANSWERS(0, elisa_agent_gate_withdraw(gate, cases, MANY));
    ANSWERS(0, elisa_agent_gate_size(gate, 3, size, 2));
    REQUIRE(size[0] == 0 && size[1] == 0);
    ANSWERS(0, elisa_agent_gate_add(gate, routes, 1, both, 1, cases, MANY / 2, right, MANY / 2));
    ANSWERS(0, elisa_agent_gate_size(gate, 3, size, 2));
    REQUIRE(size[1] == MANY / 2 - used);
    elisa_agent_gate_close(gate);
}

/* Gives the verdict on a candidate that errs on every ERRS-th case, and how many cases that took. */
static int32_t tested(int64_t cases, int64_t most, int64_t limit, int64_t errs, int64_t *took) {
    int64_t test[16], count, wanted = 1, batches = 0;
    int32_t verdict = 0;
    size_t size = elisa_agent_losses_size();
    REQUIRE(size <= 16);
    ANSWERS(0, elisa_agent_losses_begin(cases, most, limit, test, size));
    for (*took = 0; verdict == 0;) {
        ANSWERS(0, elisa_agent_losses_wanted(test, size, &count, 1));
        REQUIRE(count > 0 && count <= cases - *took && (limit == 0 || count <= limit) && (limit || count == wanted || count == cases - *took));
        wanted = 2 * count;
        batches++;
        for (int64_t place = 0; place < count && verdict == 0; place++)
            ANSWERS(0, elisa_agent_losses_note(test, size, ++*took % errs != 0, &verdict, 1));
    }
    ANSWERS(0, elisa_agent_losses_wanted(test, size, &count, 1));
    REQUIRE(count == 0 && batches > 0);
    ANSWERS(SETTING, elisa_agent_losses_note(test, size, 1, &verdict, 1));
    return verdict;
}

static void losses(void) {
    int64_t cases, took;
    ANSWERS(0, elisa_agent_losses_plan(0.05, 0.05, &cases, 1));
    REQUIRE(pow(0.95, (double)cases) <= 0.05 && pow(0.95, (double)cases - 1) > 0.05);
    REQUIRE(tested(cases, 0, 0, 1000, &took) == 1 && took == cases);
    REQUIRE(tested(cases, 0, 4, 10, &took) == -1 && took == 10);
    REQUIRE(tested(cases, 2, 0, 10, &took) == -1 && took == 30);
    REQUIRE(tested(cases, 6, 0, 10, &took) == 1 && took == cases);
}

static void ready(void) {
    double state[4];
    int64_t granted[3];
    uintptr_t readiness;
    ANSWERS(SETTING, elisa_agent_readiness_open(0.3, 0.6, 0, 0.2, &readiness, 1));
    ANSWERS(0, elisa_agent_readiness_open(0.6, 0.3, 0, 0.2, &readiness, 1));
    for (int step = 0; step < 40; step++) {
        ANSWERS(0, elisa_agent_readiness_observe(readiness, 0, 0.9, 0.8, state, 4));
        REQUIRE(state[2] == 0 && state[0] <= state[1]);
        ANSWERS(0, elisa_agent_readiness_observe(readiness, 1, 0.9, 0, state, 4));
        ANSWERS(0, elisa_agent_readiness_observe(readiness, 2, 0.75, 0, state, 4));
    }
    REQUIRE(state[2] == 1 && state[3] == 1);
    ANSWERS(0, elisa_agent_readiness_share(readiness, 11, granted, 3));
    REQUIRE(granted[0] == -1 && granted[1] == 6 && granted[2] == 5);
    ANSWERS(0, elisa_agent_readiness_settle(readiness, 1));
    ANSWERS(0, elisa_agent_readiness_share(readiness, INT64_MAX, granted, 3));
    REQUIRE(granted[1] == -1 && granted[2] == INT64_MAX);
    elisa_agent_readiness_close(readiness);
}

static void surprised(void) {
    const double levels[4] = {0.2, 0.8, 0.5, 0.05};
    int32_t reason;
    uintptr_t surprises;
    ANSWERS(0, elisa_agent_surprises_open(50, levels, 4, &surprises, 1));
    for (int step = 0; step < 200; step++)
        ANSWERS(0, elisa_agent_surprises_note(surprises, 0, step % 20 == 0, 1));
    ANSWERS(0, elisa_agent_surprises_reason(surprises, 0, -1, &reason, 1));
    REQUIRE(reason == 0);
    for (int step = 0; step < 60; step++)
        ANSWERS(0, elisa_agent_surprises_note(surprises, 0, 1, 1));
    ANSWERS(0, elisa_agent_surprises_reason(surprises, 0, -1, &reason, 1));
    REQUIRE(reason == 6);
    ANSWERS(0, elisa_agent_surprises_reason(surprises, 0, 0.1, &reason, 1));
    REQUIRE(reason == 3);
    ANSWERS(0, elisa_agent_surprises_forget(surprises, 0));
    ANSWERS(0, elisa_agent_surprises_note(surprises, 0, 1, 0));
    ANSWERS(0, elisa_agent_surprises_reason(surprises, 0, -1, &reason, 1));
    REQUIRE(reason == 2);
    elisa_agent_surprises_close(surprises);
}

/* However often cases leave a gate and come back, it holds no more than the cases. */
static void lasting(void) {
    static int64_t cases[MANY];
    static uint8_t right[MANY];
    const int64_t routes[2] = {3, 8}, both[2] = {MANY / 2, MANY};
    int64_t held = 0;
    uintptr_t gate;
    for (int64_t place = 0; place < MANY; place++)
        cases[place] = place;
    ANSWERS(0, elisa_agent_gate_open(0.2, 0.1, MANY, 7, &gate, 1));
    for (int turn = 0; turn < 1000; turn++) {
        ANSWERS(0, elisa_agent_gate_add(gate, routes, 2, both, 2, cases, MANY, right, MANY));
        ANSWERS(0, elisa_agent_gate_withdraw(gate, cases, MANY));
        if (turn == 100)
            held = most_held();
    }
    /* A byte for each case left behind by each turn would come to about half of this. */
    REQUIRE(most_held() - held < 800000);
    elisa_agent_gate_close(gate);
}

int main(void) {
    lasting();
    sampled();
    losses();
    ready();
    surprised();
    puts("retention: ok");
    return 0;
}
