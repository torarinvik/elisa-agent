/* Learns programs from examples through elisa_agent.h alone: programs LIBRARY, whose step flips the lowest bit
 * of one byte and joins the first bytes of two. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"

enum { SHAPE = 20, UNAVAILABLE = 64, SMALL = 67, BYTE = 0, PAIR = 1, TRAIN = 8, CASES = 300, ROOM = 4096 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)

/* The flip of a byte to a byte, and the join of two bytes to a pair. */
static const int64_t patterns[] = {0, 1, 0, 1, 1, BYTE, 1, BYTE, 0, 1, 0, 2, 1, BYTE, 1, BYTE, 1, PAIR};
static const int64_t pattern_ends[] = {8, 18}, arities[] = {0, 0}, universe[] = {BYTE, PAIR}, universe_ends[] = {1, 2};
static const int64_t scope[] = {BYTE, BYTE};

static uint8_t values[ROOM];
static int64_t ends[ROOM];

static int opened(const char *path, const int64_t *columns, int64_t target, uintptr_t *programs) {
    const int64_t path_end = (int64_t)strlen(path) + 1;
    return elisa_agent_programs_open((const uint8_t *)path, (size_t)path_end, &path_end, 1, columns, 18, pattern_ends, 2, arities, 2,
                                     universe, 2, universe_ends, 2, scope, 2, target, programs, 1);
}

/* `count` examples of the pair of the second input's flip and the first input; every `spoiled`th label is wrong. */
static size_t examples(int count, int spoiled) {
    size_t length = 0;
    for (int index = 0; index < count; index++) {
        uint8_t first = (uint8_t)(index * 37 + 5), second = (uint8_t)(index * 91 + 14);
        uint8_t wrong = spoiled && index % spoiled == spoiled - 1;
        values[length++] = first;
        ends[3 * index] = (int64_t)length;
        values[length++] = second;
        ends[3 * index + 1] = (int64_t)length;
        values[length++] = second ^ 1;
        values[length++] = first ^ wrong;
        ends[3 * index + 2] = (int64_t)length;
    }
    return length;
}

int main(int count, char **arguments) {
    uintptr_t programs = 0;
    int64_t route[8], counts[6], size = 0;
    uint8_t answer[8];
    double level = 0;
    REQUIRE(count == 2);
    REQUIRE(opened(arguments[1], patterns, PAIR, &programs) == 0);

    ElisaAgentProgramRule rule = {.confidence = 0.05, .tolerance = 0.05, .train = TRAIN, .cases = CASES, .largest = 4, .work = 100000,
                                  .value_bytes = 8};
#define LEARN(total, spoiled, room)                                                                                                  \
    elisa_agent_programs_learn(programs, &rule, values, examples(total, spoiled), ends, 3 * (size_t)(total), route, room, counts, 6, \
                               &level, 1)
    REQUIRE(LEARN(TRAIN + CASES, 0, 8) == 0);
    REQUIRE(counts[0] == 1 && counts[1] == 4 && counts[3] == TRAIN + CASES && counts[4] == 0 && level == 0.025);
    REQUIRE(route[0] == 1 && route[1] == 0 && route[2] == -2 && route[3] == -1);
    REQUIRE(LEARN(TRAIN + CASES, 0, 3) == SMALL && counts[1] == 4);
    REQUIRE(LEARN(TRAIN + CASES, 0, 8) == 0);

    const uint8_t input[] = {200, 8};
    const int64_t input_ends[] = {1, 2};
    REQUIRE(elisa_agent_programs_answer(programs, route, 4, input, 2, input_ends, 2, answer, sizeof answer, &size, 1) == 0);
    REQUIRE(size == 2 && answer[0] == 9 && answer[1] == 200);
    REQUIRE(elisa_agent_programs_answer(programs, route, 3, input, 2, input_ends, 2, answer, sizeof answer, &size, 1) == SHAPE);
    REQUIRE(elisa_agent_programs_answer(programs, route, 4, input, 2, input_ends, 2, answer, 1, &size, 1) == 0 && size == -1);

    /* Labels wrong too often on the fresh examples, too few of them, too few cases to certify anything, and no program. */
    REQUIRE(LEARN(TRAIN + CASES, 10, 8) == 0 && counts[0] == 0 && counts[1] == 4 && counts[4] == counts[5] + 1);
    REQUIRE(LEARN(TRAIN + CASES - 1, 0, 8) == 0 && counts[0] == -1 && counts[3] == TRAIN + CASES - 1);
    rule.cases = 5;
    REQUIRE(LEARN(TRAIN + 5, 0, 8) == 0 && counts[0] == -2 && counts[1] == 0 && counts[3] == 0);
    rule.cases = CASES;
    rule.decision = 1;
    REQUIRE(LEARN(TRAIN + CASES, 0, 8) == 0 && counts[0] == 1 && level > 0.0083 && level < 0.0084);
    rule.work = 3;
    REQUIRE(LEARN(TRAIN + CASES, 0, 8) == 0 && counts[0] == -3 && counts[1] == 0 && counts[2] == 3);
    rule.work = 0;
    REQUIRE(LEARN(TRAIN + CASES, 0, 8) == SHAPE);
    rule.work = 100000;
    rule.confidence = 2;
    REQUIRE(LEARN(TRAIN + CASES, 0, 8) == SHAPE);
    elisa_agent_programs_close(programs);

    int64_t damaged[18];
    memcpy(damaged, patterns, sizeof damaged);
    damaged[5] = 2;
    REQUIRE(opened(arguments[1], damaged, PAIR, &programs) == SHAPE);
    REQUIRE(opened(arguments[1], patterns, 2, &programs) == SHAPE);
    REQUIRE(opened("/missing.so", patterns, PAIR, &programs) == 0);
    rule.confidence = 0.05;
    REQUIRE(LEARN(TRAIN + CASES, 0, 8) == UNAVAILABLE);
    elisa_agent_programs_close(programs);
    return 0;
}
