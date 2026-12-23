/* Searches for routes over expert libraries by their contracts, through elisa_agent.h alone: compositions LIBRARY, whose
 * step flips the lowest bit of one byte and joins the first bytes of two, and whose witness undoes the flip. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "require.h"

enum { SHAPE = 20, UNAVAILABLE = 84, SMALL = 87, UNLISTED = 231, UNBOUND = 232, EXAMPLES = 8, TARGETS = 2 };

#define BYTES(text) (const uint8_t *)(text), sizeof(text) - 1
#define CONTRACTS "byte -> byte\nbyte byte -> pair"

static uint8_t paths[8192];
static int64_t path_ends[TARGETS];

/* The flip and the join, both of one library. */
static void lend(const char *path) {
    const size_t length = strlen(path) + 1;
    REQUIRE(2 * length <= sizeof paths);
    for (int expert = 0; expert < 2; expert++) {
        memcpy(paths + expert * length, path, length);
        path_ends[expert] = (int64_t)((expert + 1) * length);
    }
}

#define OPENED(CONTRACT_LINES, UNIVERSE, REQUEST)                                                                        \
    elisa_agent_compositions_open(BYTES(CONTRACT_LINES), (int64_t[]){1, 1}, 2, (uint8_t[]){1, 0}, 2, BYTES(UNIVERSE),    \
                                  BYTES(REQUEST), 1, paths, (size_t)path_ends[1], path_ends, 2, &blamed, 1, &compositions, 1)

/* The first target is the pair of the second input's flip and the first input, the second the pair of both as they are. */
static uint8_t values[4 * EXAMPLES * TARGETS];
static int64_t ends[3 * EXAMPLES * TARGETS];
static const int64_t target_ends[TARGETS] = {EXAMPLES, 2 * EXAMPLES};

static void examples(void) {
    for (int at = 0; at < EXAMPLES * TARGETS; at++) {
        const uint8_t first = (uint8_t)(at * 37 + 5), second = (uint8_t)(at * 91 + 14);
        const uint8_t row[4] = {first, second, at < EXAMPLES ? second ^ 1 : first, at < EXAMPLES ? first : second};
        memcpy(values + 4 * at, row, 4);
        for (int value = 0; value < 3; value++) ends[3 * at + value] = 4 * at + (int64_t[]){1, 2, 4}[value];
    }
}

static void searched(void) {
    const int64_t wanted[] = {1, 0, -2, -1, 1, -1, -2};
    int64_t blamed, routes[16], route_ends[TARGETS], counters[5 * TARGETS];
    uintptr_t compositions;
    ANSWERS(0, OPENED(CONTRACTS, "byte\npair", "byte byte -> pair"));
    REQUIRE(blamed == -1);
#define ENUMERATED(WORK, ROOM)                                                                                             \
    elisa_agent_compositions_enumerate(compositions, values, sizeof values, ends, 3 * EXAMPLES * TARGETS, target_ends,     \
                                       TARGETS, 4, WORK, 8, routes, ROOM, route_ends, TARGETS, counters, 5 * TARGETS)
    ANSWERS(0, ENUMERATED(100000, 16));
    REQUIRE(route_ends[0] == 4 && route_ends[1] == 7 && !memcmp(routes, wanted, sizeof wanted));
    REQUIRE(counters[0] > 0 && counters[4] == 0);
    ANSWERS(SMALL, ENUMERATED(100000, 6));
    REQUIRE(route_ends[1] == 7);
    ANSWERS(0, ENUMERATED(1, 16));
    REQUIRE(route_ends[1] == 0 && counters[4] == 1);
    ANSWERS(SHAPE, ENUMERATED(0, 16));
    elisa_agent_compositions_close(compositions);
}

/* The witness of the flip says what its input must have been. */
static void suggested(void) {
    ElisaAgentCompositionRule rule = {.depth = 3, .expansions = 100, .work = 1000, .value_bytes = 8, .fallback_work = 1};
    const int64_t one_target = EXAMPLES;
    int64_t blamed, routes[16], route_end, counters[2], flip_ends[2 * EXAMPLES];
    uint8_t flips[2 * EXAMPLES];
    uintptr_t compositions;
    for (int at = 0; at < 2 * EXAMPLES; at++) {
        flips[at] = (uint8_t)(at / 2 * 37 + 5) ^ at % 2;
        flip_ends[at] = at + 1;
    }
    ANSWERS(0, OPENED(CONTRACTS, "byte\npair", "byte -> byte"));
    ANSWERS(0, elisa_agent_compositions_suggest(compositions, flips, sizeof flips, flip_ends, 2 * EXAMPLES, &one_target, 1, &rule,
                                                NULL, 0, routes, 16, &route_end, 1));
    REQUIRE(route_end == 2 && routes[0] == 0 && routes[1] == -1);
    ANSWERS(0, elisa_agent_compositions_deepen(compositions, flips, sizeof flips, flip_ends, 2 * EXAMPLES, &one_target, 1, &rule,
                                               NULL, 0, routes, 16, &route_end, 1, counters, 2));
    REQUIRE(route_end == 2 && routes[0] == 0 && routes[1] == -1 && counters[1] > 0);
    ANSWERS(SHAPE, elisa_agent_compositions_deepen(compositions, flips, sizeof flips, flip_ends, 2 * EXAMPLES, &one_target, 1, &rule,
                                                   NULL, 0, routes, 16, &route_end, 1, counters, 1));
    elisa_agent_compositions_close(compositions);
}

static void refused(void) {
    int64_t blamed;
    uintptr_t compositions = 0;
    ANSWERS(SHAPE, OPENED("byte -> byte", "byte\npair", "byte -> byte"));
    ANSWERS(SHAPE, OPENED("byte byte\nbyte byte -> pair", "byte\npair", "byte -> byte"));
    ANSWERS(UNLISTED, OPENED(CONTRACTS, "byte\npair", "byte -> other"));
    ANSWERS(UNBOUND, OPENED("box[other] -> byte\n-> box[?a]", "byte", "byte -> byte"));
    REQUIRE(blamed == 1 && compositions == 0);
}

int main(int count, char **arguments) {
    REQUIRE(count == 2);
    lend(arguments[1]);
    examples();
    /* A program that runs for weeks searches as often as this and more, and holds no more for it. */
    int64_t held = 0;
    for (int turn = 0; turn < 10000; turn++) {
        searched();
        suggested();
        refused();
        if (turn == 1000) held = most_held();
    }
    REQUIRE(most_held() < held + (256 << 10));
    lend("/missing.so");
    int64_t blamed, routes[16], route_ends[TARGETS], counters[5 * TARGETS];
    uintptr_t compositions;
    ANSWERS(0, OPENED(CONTRACTS, "byte\npair", "byte byte -> pair"));
    ANSWERS(UNAVAILABLE, ENUMERATED(100000, 16));
    elisa_agent_compositions_close(compositions);
    elisa_agent_compositions_close(0);
    return 0;
}
