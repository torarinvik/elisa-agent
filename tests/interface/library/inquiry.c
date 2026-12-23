/* Runs an inquiring learner through elisa_agent.h alone: inquiry LIBRARY, a world that exports nca_world_v1.
 * The function below is the same world, so both ways of asking it must give the same run, and so must a learner
 * that is asked for each decision and told each verdict. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"

enum { SHAPE = 20, UNAVAILABLE = 84, RESPONSE = 85, DAMAGED = 86, SMALL = 87, PROBES = 6, OFFERED = 3, ENDS = 400, STEPS = 1000 };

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

/* What a learner says of an offer from the whole situation and from the probes it names are the same. */
static void weighed(uintptr_t learner, int64_t offer, const int64_t *codes) {
    int64_t probes[2 * PROBES], read[2 * PROBES], looks;
    double whole[2], seen[2];
    REQUIRE(elisa_agent_inquiry_looks(learner, offer, probes, 2 * PROBES, &looks, 1) == 0);
    for (int64_t place = 0; place < looks; place++) read[place] = codes[probes[place]];
    REQUIRE(looks == 0 || elisa_agent_inquiry_looks(learner, offer, probes, 0, &looks, 1) == SMALL);
    REQUIRE(elisa_agent_inquiry_weigh(learner, offer, read, (size_t)looks, seen, 2) == 0);
    REQUIRE(elisa_agent_inquiry_votes(learner, codes, PROBES, &offer, 1, whole, 2) == 0);
    REQUIRE(memcmp(whole, seen, sizeof whole) == 0);
}

static uintptr_t copied(uintptr_t learner) {
    int64_t size;
    REQUIRE(elisa_agent_inquiry_save(learner, NULL, 0, &size, 1) == SMALL && size > 0);
    uint8_t *image = malloc((size_t)size);
    REQUIRE(image && elisa_agent_inquiry_save(learner, image, (size_t)size, &size, 1) == 0);
    uintptr_t copy = 0;
    image[size / 2] ^= 1;
    REQUIRE(elisa_agent_inquiry_resume(image, (size_t)size, &copy, 1) == DAMAGED);
    image[size / 2] ^= 1;
    REQUIRE(elisa_agent_inquiry_resume(image, (size_t)size, &copy, 1) == 0);
    free(image);
    elisa_agent_inquiry_close(learner);
    return copy;
}

/* The run of `expected` again, a step at a time and in parts, through a learner that is saved and resumed on the way. */
static void stepped(const struct run *expected, ElisaAgentInquiry *rule, const int64_t *turns, size_t rows) {
    struct seen seen = {0};
    uintptr_t learner = 0;
    REQUIRE(elisa_agent_inquiry_open(rule, PROBES, turns, rows * PROBES, NULL, 0, &learner, 1) == 0);
    int64_t offers[OFFERED * (1 + PROBES)], codes[OFFERED * PROBES], actions[OFFERED], chosen, taken, counts[2], view[PROBES], unmet;
    static int64_t later[ENDS];
    static uint8_t verdicts[ENDS];
    double cost, left[PROBES];
    for (int64_t step = 0; step < ENDS / 2; step++) {
        REQUIRE(world(&seen, step, -1, offers, OFFERED * (1 + PROBES)) == OFFERED);
        for (int64_t offer = 0; offer < OFFERED; offer++) {
            actions[offer] = offers[offer * (1 + PROBES)];
            memcpy(codes + offer * PROBES, offers + offer * (1 + PROBES) + 1, PROBES * sizeof *codes);
        }
        weighed(learner, actions[step % OFFERED], codes + step % OFFERED * PROBES);
        REQUIRE(elisa_agent_inquiry_decide(learner, codes, OFFERED * PROBES, actions, OFFERED, &chosen, 1) == 0);
        uint8_t good = (uint8_t)world(&seen, step, chosen, NULL, 0);
        REQUIRE(actions[chosen] == expected->actions[step] && good == expected->verdicts[step]);
        REQUIRE(elisa_agent_inquiry_judge(learner, codes + chosen * PROBES, PROBES, actions + chosen, 1, &good, 1) == 0);
        if (good) REQUIRE(elisa_agent_inquiry_unmet(learner, codes + chosen * PROBES, PROBES, actions[chosen], 2, &unmet, 1) == 0 && unmet == 0);
        if (step == ENDS / 4) learner = copied(learner);
    }
    REQUIRE(elisa_agent_inquiry_offers(learner, left, PROBES, &cost, 1) == 0 && cost > 0);
    for (int probe = 0; probe < PROBES; probe++) REQUIRE(left[probe] <= cost);
    REQUIRE(elisa_agent_inquiry_run_function(learner, (uintptr_t)world, (uintptr_t)&seen, ENDS / 2, later, ENDS, verdicts, ENDS, &taken, 1) == 0);
    REQUIRE(taken == ENDS / 2 && memcmp(later, expected->actions + ENDS / 2, ENDS / 2 * sizeof *later) == 0);
    REQUIRE(memcmp(verdicts, expected->verdicts + ENDS / 2, ENDS / 2) == 0);
    REQUIRE(elisa_agent_inquiry_view(learner, view, PROBES, counts, 2) == 0 && counts[0] == expected->counts[0] && counts[1] == ENDS);
    REQUIRE(memcmp(view, expected->view, (size_t)counts[0] * sizeof *view) == 0);
    /* A judgement that is not whole teaches nothing. */
    codes[0] = -1;
    uint8_t verdict = 1;
    REQUIRE(elisa_agent_inquiry_judge(learner, codes, PROBES, actions, 1, &verdict, 1) == SHAPE);
    codes[0] = INT64_MAX;
    REQUIRE(elisa_agent_inquiry_judge(learner, codes, PROBES - 1, actions, 1, &verdict, 1) == SHAPE);
    REQUIRE(elisa_agent_inquiry_judge(learner, codes, PROBES, actions, 1, &verdict, 1) == 0);
    REQUIRE(elisa_agent_inquiry_view(learner, view, PROBES, counts, 2) == 0 && counts[1] == ENDS + 1);
    elisa_agent_inquiry_close(learner);
    elisa_agent_inquiry_close(0);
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
        stepped(&called, &rule, turns, (size_t)rows);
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
