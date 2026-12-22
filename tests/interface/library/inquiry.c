/* Runs an inquiring learner through elisa_agent.h alone: inquiry LIBRARY, a world that exports nca_world_v1.
 * The function below is the same world, so both ways of asking it must give the same run. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"

enum { SHAPE = 20, UNAVAILABLE = 64, RESPONSE = 65, PROBES = 6, OFFERED = 3, ENDS = 400, STEPS = 1000 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)

struct run {
    int64_t view[PROBES], actions[STEPS], counts[2];
    uint8_t verdicts[STEPS];
};

struct seen {
    int asked, judged, broken;
};

static uint64_t mixed(uint64_t state) {
    state += 0x9E3779B97F4A7C15;
    state = (state ^ (state >> 30)) * 0xBF58476D1CE4E5B9;
    state = (state ^ (state >> 27)) * 0x94D049BB133111EB;
    return state ^ (state >> 31);
}

static int64_t reading(int64_t step, int64_t offer, int64_t probe) {
    return (int64_t)(mixed((uint64_t)(step * 1000003 + offer * 101 + probe)) % 4);
}

static int64_t world(void *context, int64_t step, int64_t chosen, int64_t *rows, size_t room) {
    struct seen *seen = context;
    if (seen->broken) return chosen < 0 ? 0 : 2;
    if (chosen >= 0) {
        seen->judged++;
        return reading(step, chosen, 1) < 2 || (chosen == 2 && reading(step, 2, 3) == reading(step, 2, 4));
    }
    seen->asked++;
    if (step >= ENDS) return -1;
    if (room < OFFERED * (1 + PROBES)) return -2 - OFFERED * (1 + PROBES);
    for (int64_t offer = 0; offer < OFFERED; offer++) {
        *rows++ = offer;
        for (int64_t probe = 0; probe < PROBES; probe++) *rows++ = reading(step, offer, probe);
    }
    return OFFERED;
}

int main(int count, char **arguments) {
    static struct run asked, called;
    const int64_t turns[2 * PROBES] = {0, 1, 2, 3, 4, 5, 0, 1, 2, 4, 3, 5}, wrong[PROBES] = {1, 0, 2, 3, 4, 5};
    ElisaAgentInquiry rule = {.price = 1.0, .largest = 2, .limit = -1, .shortlist = -1, .seed = 3};
    REQUIRE(count == 2);
    for (int rows = 1; rows <= 2; rows++) {
        struct seen seen = {0};
        memset(&asked, 0, sizeof asked);
        memset(&called, 0, sizeof called);
        rule.alike = rule.sheds = rows == 2;
        REQUIRE(elisa_agent_inquiry_library(arguments[1], &rule, turns, (size_t)rows * PROBES, asked.view, PROBES, asked.actions, STEPS,
                                            asked.verdicts, STEPS, asked.counts, 2) == 0);
        REQUIRE(elisa_agent_inquiry_function((uintptr_t)world, (uintptr_t)&seen, &rule, turns, (size_t)rows * PROBES, called.view, PROBES,
                                             called.actions, STEPS, called.verdicts, STEPS, called.counts, 2) == 0);
        REQUIRE(memcmp(&asked, &called, sizeof asked) == 0);
        REQUIRE(called.counts[1] == ENDS && seen.judged == ENDS && seen.asked >= ENDS);
        int right = 0, looked = 0;
        for (int step = ENDS / 2; step < ENDS; step++) right += called.verdicts[step];
        for (int64_t probe = 0; probe < called.counts[0]; probe++) looked |= called.view[probe] == 1;
        /* Without turns the learner finds the probe that matters and mostly chooses well. */
        REQUIRE(looked && (rows == 2 || right > ENDS / 2 * 8 / 10));
    }
    struct seen broken = {.broken = 1};
    called.counts[0] = 0;
    REQUIRE(elisa_agent_inquiry_function((uintptr_t)world, (uintptr_t)&broken, &rule, turns, PROBES, called.view, PROBES, called.actions,
                                         STEPS, called.verdicts, STEPS, called.counts, 2) == RESPONSE);
    REQUIRE(elisa_agent_inquiry_function(0, 0, &rule, turns, PROBES, called.view, PROBES, called.actions, STEPS, called.verdicts, STEPS,
                                         called.counts, 2) == SHAPE);
    REQUIRE(elisa_agent_inquiry_library(arguments[1], &rule, wrong, PROBES, called.view, PROBES, called.actions, STEPS, called.verdicts,
                                        STEPS, called.counts, 2) == SHAPE);
    REQUIRE(elisa_agent_inquiry_library("/missing.so", &rule, turns, PROBES, called.view, PROBES, called.actions, STEPS, called.verdicts,
                                        STEPS, called.counts, 2) == UNAVAILABLE);
    return 0;
}
