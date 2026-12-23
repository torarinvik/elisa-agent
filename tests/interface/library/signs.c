/* Which ways of answering go with which signs, through elisa_agent_searches.h alone. */
#include <math.h>
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, RANGE = 230, CASES = 12 };

/* Parts 0 and 1 are of slot 0, and part 2 of slot 1 is in every way. Way 0 gives value 0 and way 1 value 1. */
static const int64_t PARTS[] = {0, 2, 1, 2}, WAY_ENDS[] = {2, 4}, VALUES[] = {0, 1};

static ElisaAgentSignRule rule(void) {
    return (ElisaAgentSignRule){.rounds = 8, .most = 200, .sample = 120, .settled = 1e-3, .unseen = 1e-6, .prior = 0.5};
}

static uintptr_t opened(void) {
    const double holds[] = {1, 2, 4};
    ElisaAgentSignRule given = rule();
    uintptr_t signs;
    ANSWERS(0, elisa_agent_signs_open(&given, holds, 3, &signs, 1));
    ANSWERS(0, elisa_agent_signs_add_part(signs, 0, -1, 1, NULL, 0));
    ANSWERS(0, elisa_agent_signs_add_part(signs, 0, -1, 1, NULL, 0));
    ANSWERS(0, elisa_agent_signs_add_part(signs, 1, -1, 1, NULL, 0));
    return signs;
}

/* The sign of each case is the number of the right way. */
static void learn(uintptr_t signs) {
    int64_t shown[CASES], sign_ends[CASES], parts[4 * CASES], way_ends[2 * CASES], values[2 * CASES], case_ends[CASES];
    int64_t reached, rounds;
    for (int at = 0; at < CASES; at++) {
        shown[at] = at % 2;
        sign_ends[at] = at + 1;
        case_ends[at] = 2 * at + 2;
        for (int way = 0; way < 2; way++) {
            way_ends[2 * at + way] = 4 * at + WAY_ENDS[way];
            values[2 * at + way] = VALUES[way];
        }
        memcpy(parts + 4 * at, PARTS, sizeof PARTS);
    }
#define LEARN(LAST) elisa_agent_signs_learn(signs, shown, CASES, sign_ends, CASES, parts, 4 * CASES, way_ends, 2 * CASES, values, 2 * CASES, case_ends, CASES, shown, LAST, &reached, 1)
    ANSWERS(SHAPE, LEARN(CASES - 1));
    way_ends[3] = 99;
    ANSWERS(SHAPE, LEARN(CASES));
    way_ends[3] = 8;
    parts[5] = 3;
    ANSWERS(SHAPE, LEARN(CASES));
    parts[5] = 2;
    ANSWERS(0, LEARN(CASES));
    REQUIRE(reached == CASES);
    ANSWERS(0, elisa_agent_signs_settle(signs, &rounds, 1));
    REQUIRE(rounds > 0);
}

static void asked(uintptr_t signs) {
    double weights[2], beliefs[3];
    int64_t way;
    for (int64_t sign = 0; sign < 2; sign++) {
        ANSWERS(0, elisa_agent_signs_weigh(signs, &sign, 1, PARTS, 4, WAY_ENDS, 2, VALUES, 2, weights, 2));
        REQUIRE(fabs(weights[sign] - 0x1.f4cea7ef0ef45p-1) < 1e-12 && fabs(weights[1 - sign] - 0x1.3c2a59bb4f003p-9) < 1e-12);
        ANSWERS(0, elisa_agent_signs_say(signs, &sign, 1, PARTS, 4, WAY_ENDS, 2, VALUES, 2, -1, &way, 1));
        REQUIRE(way == sign);
        ANSWERS(0, elisa_agent_signs_believe(signs, &sign, 1, (int64_t[]){0, 1, 2}, 3, beliefs, 3));
        REQUIRE(fabs(beliefs[sign] * beliefs[2] - weights[sign]) < 1e-12);
    }
    ANSWERS(0, elisa_agent_signs_weigh(signs, (int64_t[]){-1}, 1, PARTS, 4, WAY_ENDS, 2, VALUES, 2, weights, 2));
    REQUIRE(fabs(weights[0] - weights[1]) < 1e-9);
    ANSWERS(0, elisa_agent_signs_say(signs, NULL, 0, NULL, 0, NULL, 0, NULL, 0, -1, &way, 1));
    REQUIRE(way == -1);
    ANSWERS(SHAPE, elisa_agent_signs_weigh(signs, (int64_t[]){-2}, 1, PARTS, 4, WAY_ENDS, 2, VALUES, 2, weights, 2));
    ANSWERS(SHAPE, elisa_agent_signs_weigh(signs, NULL, 0, PARTS, 4, WAY_ENDS, 2, VALUES, 2, weights, 1));
    ANSWERS(SHAPE, elisa_agent_signs_believe(signs, NULL, 0, (int64_t[]){3}, 1, beliefs, 1));
}

static void refused(uintptr_t signs) {
    ElisaAgentSignRule given = rule();
    uintptr_t none;
    ANSWERS(RANGE, elisa_agent_signs_open(&given, (double[]){0}, 1, &none, 1));
    given.prior = 1.5;
    ANSWERS(RANGE, elisa_agent_signs_open(&given, (double[]){1}, 1, &none, 1));
    ANSWERS(RANGE, elisa_agent_signs_add_piece(signs, NAN));
    ANSWERS(SHAPE, elisa_agent_signs_add_part(signs, 3, -1, 1, NULL, 0));
    ANSWERS(SHAPE, elisa_agent_signs_add_part(signs, 0, -1, 1, (int64_t[]){0}, 1));
    ANSWERS(0, elisa_agent_signs_add_piece(signs, 0.5));
    ANSWERS(0, elisa_agent_signs_add_part(signs, 2, -1, 1, (int64_t[]){0}, 1));
    ANSWERS(SHAPE, elisa_agent_signs_forget(signs, 2, 0, 2, 0));
    ANSWERS(0, elisa_agent_signs_forget(signs, 3, 0, 2, 0));
    ANSWERS(SHAPE, elisa_agent_signs_add_piece(0, 0.5));
}

int main(void) {
    int64_t held = 0;
    for (int turn = 0; turn < 2000; turn++) {
        uintptr_t signs = opened();
        learn(signs);
        asked(signs);
        refused(signs);
        elisa_agent_signs_close(signs);
        if (turn == 200) held = most_held();
    }
    REQUIRE(most_held() < held + held / 4);
    elisa_agent_signs_close(0);
    return 0;
}
