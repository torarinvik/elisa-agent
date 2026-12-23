/* Tells structures apart through elisa_agent.h alone: a ring from two smaller rings whose parts are described alike,
 * and a structure read with doubts from what it may be. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

#include "elisa_agent.h"

enum { SHAPE = 20, PARTS = 6, JOINS = 12 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)

static const int64_t MARKS[2 * PARTS] = {0};
static const int64_t RING[JOINS] = {0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 0};
static const int64_t RINGS[JOINS] = {0, 1, 1, 2, 2, 0, 3, 4, 4, 5, 5, 3};

/* Whether two parts of a ring are neighbours. */
static int beside(int64_t one, int64_t other) {
    return (one + 1) % PARTS == other || (other + 1) % PARTS == one;
}

static void described(void) {
    int64_t joins[2 * JOINS], numbers[2 * PARTS];
    const int64_t ends[2] = {PARTS, 2 * PARTS}, join_ends[2] = {JOINS / 2, JOINS};
    for (int place = 0; place < JOINS; place++) {
        joins[place] = RING[place];
        joins[JOINS + place] = RINGS[place];
    }
    REQUIRE(elisa_agent_structures_describe(MARKS, 2 * PARTS, ends, 2, joins, 2 * JOINS, join_ends, 2, numbers, 2 * PARTS) == 0);
    for (int part = 0; part < 2 * PARTS; part++) REQUIRE(numbers[part] == numbers[0]);
    REQUIRE(elisa_agent_structures_describe(MARKS, PARTS, ends, 2, joins, JOINS, join_ends, 1, numbers, PARTS) == SHAPE);
}

static void renamed(void) {
    /* The ring with its parts in the order 3, 5, 1, 0, 4, 2. */
    const int64_t mixed[JOINS] = {3, 5, 5, 1, 1, 0, 0, 4, 4, 2, 2, 3};
    int64_t partners[PARTS], ring_place[PARTS] = {3, 2, 5, 0, 4, 1}, found;
    REQUIRE(elisa_agent_structures_rename(MARKS, PARTS, RING, JOINS, MARKS, PARTS, mixed, JOINS, partners, PARTS, &found, 1) == 0);
    REQUIRE(found == 1);
    for (int part = 0; part < PARTS; part++) REQUIRE(beside(ring_place[partners[part]], ring_place[partners[(part + 1) % PARTS]]));
    REQUIRE(elisa_agent_structures_rename(MARKS, PARTS, RING, JOINS, MARKS, PARTS, RINGS, JOINS, partners, PARTS, &found, 1) == 0);
    REQUIRE(found == 0);
    const int64_t looped[2] = {1, 1};
    REQUIRE(elisa_agent_structures_rename(MARKS, PARTS, looped, 2, MARKS, PARTS, RING, JOINS, partners, PARTS, &found, 1) == SHAPE);
}

static void doubted(void) {
    /* Parts 0, 1 and 2 joined by a run from 0 to 2 that may pass over part 1, or by both halves. */
    const int64_t read[8] = {0, 1, 1, 2, 0, 2, 2, 3}, line[6] = {0, 1, 1, 2, 2, 3}, pairs[4] = {0, 1, 2, 3};
    const int64_t joins[6] = {0, 2, 0, 1, 1, 2}, ways[2] = {1, 3}, doubts[1] = {2};
    int64_t found;
    REQUIRE(elisa_agent_structures_may_match(MARKS, 4, read, 8, joins, 6, ways, 2, doubts, 1, MARKS, 4, line, 6, NULL, 0, NULL, 0, NULL, 0,
                                             100, &found, 1) == 0);
    REQUIRE(found == 1);
    REQUIRE(elisa_agent_structures_may_match(MARKS, 4, read, 8, joins, 6, ways, 2, doubts, 1, MARKS, 4, pairs, 4, NULL, 0, NULL, 0, NULL, 0,
                                             100, &found, 1) == 0);
    REQUIRE(found == 0);
    /* With more readings than are allowed the structure is taken as it was given. */
    REQUIRE(elisa_agent_structures_may_match(MARKS, 4, read, 8, joins, 6, ways, 2, doubts, 1, MARKS, 4, line, 6, NULL, 0, NULL, 0, NULL, 0,
                                             1, &found, 1) == 0);
    REQUIRE(found == 0);
    REQUIRE(elisa_agent_structures_may_match(MARKS, 4, read, 8, joins, 6, ways, 1, doubts, 1, MARKS, 4, line, 6, NULL, 0, NULL, 0, NULL, 0,
                                             100, &found, 1) == SHAPE);
    /* The two readings: the run alone, and its halves. */
    int64_t told[6], counts[2];
    REQUIRE(elisa_agent_structures_read(MARKS, 4, read, 8, joins, 6, ways, 2, doubts, 1, 0, told, 6, counts, 2) == 0);
    REQUIRE(counts[0] == 2 && counts[1] == 2 && told[0] == 0 && told[1] == 2 && told[2] == 2 && told[3] == 3);
    REQUIRE(elisa_agent_structures_read(MARKS, 4, read, 8, joins, 6, ways, 2, doubts, 1, 1, told, 6, counts, 2) == 0);
    REQUIRE(counts[1] == 3 && memcmp(told, line, sizeof line) == 0);
    REQUIRE(elisa_agent_structures_read(MARKS, 4, read, 8, joins, 6, ways, 2, doubts, 1, 1, told, 4, counts, 2) == 7 && counts[1] == 3);
    REQUIRE(elisa_agent_structures_read(MARKS, 4, read, 8, joins, 6, ways, 2, doubts, 1, 2, told, 6, counts, 2) == SHAPE);
}

int main(void) {
    described();
    renamed();
    doubted();
    puts("structures are told apart");
    return 0;
}
