/* The order in which graphs of learned parts are kept, and trees as tables, through elisa_agent_discovery.h alone. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, CIRCULAR = 228, TABLE = 229, LONG = 100000 };

#define SAME(found, ...) (!memcmp(found, (int64_t[]){__VA_ARGS__}, sizeof((int64_t[]){__VA_ARGS__})))

static void orders(void) {
    /* 0 is made of 1 and 2, both of these of 3, and 4 of itself. */
    const int64_t parts[] = {1, 2, 3, 3, 4}, ends[] = {2, 3, 4, 4, 5};
    int64_t order[5], count;
    ANSWERS(0, elisa_agent_graph_order((int64_t[]){2, 0}, 2, parts, 5, ends, 5, order, 5, &count, 1));
    REQUIRE(count == 4 && SAME(order, 3, 2, 1, 0));
    ANSWERS(0, elisa_agent_graph_order(NULL, 0, parts, 5, ends, 5, order, 5, &count, 1));
    REQUIRE(count == 0);
    ANSWERS(CIRCULAR, elisa_agent_graph_order((int64_t[]){4}, 1, parts, 5, ends, 5, order, 5, &count, 1));
    ANSWERS(SHAPE, elisa_agent_graph_order((int64_t[]){5}, 1, parts, 5, ends, 5, order, 5, &count, 1));
    ANSWERS(SHAPE, elisa_agent_graph_order((int64_t[]){0}, 1, parts, 4, ends, 5, order, 5, &count, 1));
    ANSWERS(SHAPE, elisa_agent_graph_order((int64_t[]){0}, 1, parts, 5, ends, 5, order, 4, &count, 1));
    ANSWERS(CIRCULAR, elisa_agent_tree_order(parts, 5, ends, 5, order, 5, &count, 1));
}

static void tables(void) {
    const int64_t parts[] = {3, 1, 2}, ends[] = {2, 2, 2, 3}, features[] = {0, -1, -1, 1};
    const int64_t children[] = {1, 2, 3}, places[] = {2, 3, 3, 3}, back[] = {1, 2, 0};
    int64_t order[4], count;
    ANSWERS(0, elisa_agent_tree_order(parts, 3, ends, 4, order, 4, &count, 1));
    REQUIRE(count == 4 && SAME(order, 0, 3, 1, 2));
    ANSWERS(0, elisa_agent_tree_check(features, 4, 2, children, 3, places, 4));
    ANSWERS(TABLE, elisa_agent_tree_check(features, 4, 1, children, 3, places, 4));
    ANSWERS(CIRCULAR, elisa_agent_tree_check(features, 4, 2, back, 3, places, 4));
    ANSWERS(TABLE, elisa_agent_tree_check(NULL, 0, 2, NULL, 0, NULL, 0));
    ANSWERS(SHAPE, elisa_agent_tree_check(features, 3, 2, children, 3, places, 4));
}

/* Each node of a long chain is made of the next, which calls that go into one another could not follow. */
static void chain(void) {
    int64_t *parts = malloc(LONG * sizeof *parts), *ends = malloc(LONG * sizeof *ends), *order = malloc(LONG * sizeof *order);
    int64_t count, held = 0;
    REQUIRE(parts && ends && order);
    for (int64_t node = 0; node < LONG; node++) {
        parts[node] = node + 1;
        ends[node] = node < LONG - 1 ? node + 1 : LONG - 1;
    }
    for (int turn = 0; turn < 200; turn++) {
        ANSWERS(0, elisa_agent_graph_order((int64_t[]){0}, 1, parts, LONG - 1, ends, LONG, order, LONG, &count, 1));
        REQUIRE(count == LONG && order[0] == LONG - 1 && order[LONG - 1] == 0);
        if (turn == 20) held = most_held();
    }
    REQUIRE(most_held() < held + held / 4);
    free(parts);
    free(ends);
    free(order);
}

int main(void) {
    orders();
    tables();
    chain();
    return 0;
}
