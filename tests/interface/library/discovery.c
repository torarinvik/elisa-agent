/* Growing a tree of features, correcting an expert and choosing among experts, through elisa_agent_discovery.h alone.
 *
 * A case is a number, and feature f says its bit f. The label is whether bits 0 and 1 differ, which no single one tells. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202, CASES = 8 };

struct world { int64_t offset, asked, allowed, features, proposed; };

static int64_t ask(uintptr_t context, int64_t question, int64_t feature, int64_t place, const int64_t *cases, size_t count) {
    struct world *world = (struct world *)context;
    if (++world->asked > world->allowed) return -1;
    if (question == 1) {
        world->proposed += (int64_t)count;
        return cases[0] == 0 && count == CASES ? (world->features = 2) : world->features;
    }
    return (world->offset + place) >> feature & 1;
}

static double price(uintptr_t context, int64_t feature) {
    return context && feature == 2 ? 0.0 : 1.0;
}

static int64_t right(uintptr_t context, int64_t expert, int64_t place) {
    return expert > (int64_t)context ? -1 : expert == 0 ? place % 4 == 0 : expert == 1 ? place % 2 == 0 : expert == 2;
}

int main(void) {
    int64_t labels[CASES], size, node, pairs[4];
    for (int64_t place = 0; place < CASES; place++) labels[place] = (place ^ place >> 1) & 1;
    struct world world = {0, 0, 1000, 3, 0};
    ElisaAgentTreeLimits limits = {7, 2, 100, 0};
    ElisaAgentTreeNode nodes[7];
    uintptr_t tree;
    ANSWERS(0, elisa_agent_tree_grow(labels, CASES, 3, &limits, (uintptr_t)ask, (uintptr_t)price, (uintptr_t)&world, &tree, 1));
    ANSWERS(SMALL, elisa_agent_tree_nodes(tree, nodes, 6, &size, 1));
    REQUIRE(size == 7 && world.asked == 3 * CASES);
    ANSWERS(0, elisa_agent_tree_nodes(tree, nodes, 7, &size, 1));
    /* Bit 2 costs nothing, but bits 0 and 1 are right on all. */
    REQUIRE(nodes[0].feature == 0 && nodes[0].children == 1 && nodes[0].count == 2 && nodes[0].parent == -1);
    REQUIRE(nodes[1].feature == 1 && nodes[2].feature == 1 && nodes[2].place == 1 && nodes[4].parent == 1 && nodes[4].place == 2);
    REQUIRE(nodes[3].feature == -1 && labels[nodes[3].label] == 0 && labels[nodes[4].label] == 1);
    ANSWERS(0, elisa_agent_tree_counts(tree, 0, pairs, 4, &size, 1));
    REQUIRE(size == 4 && pairs[0] == 0 && pairs[1] == 4 && pairs[2] == 1 && pairs[3] == 4);
    /* Six halves by one bit, then four quarters below the root by bit 2; those by bit 1 have one label each. */
    uint32_t exhausted;
    REQUIRE(elisa_agent_tree_worked(tree, &exhausted, 1) == 10 && exhausted == 0);
    for (world.offset = 0; world.offset < 64; world.offset++) {
        ANSWERS(0, elisa_agent_tree_follow(tree, (uintptr_t)ask, (uintptr_t)&world, &node, 1));
        REQUIRE(labels[nodes[node].label] == ((world.offset ^ world.offset >> 1) & 1));
    }
    elisa_agent_tree_close(tree);

    /* Bit 1 is proposed when the root is to be split, and serves below it. */
    world = (struct world){0, 0, 1000, 1, 0};
    limits.proposing = 1;
    ANSWERS(0, elisa_agent_tree_grow(labels, CASES, 1, &limits, (uintptr_t)ask, (uintptr_t)price, (uintptr_t)&world, &tree, 1));
    ANSWERS(0, elisa_agent_tree_nodes(tree, nodes, 7, &size, 1));
    REQUIRE(size == 7 && world.proposed == CASES + 2 * CASES / 2 && nodes[1].feature == 1);
    elisa_agent_tree_close(tree);

    world = (struct world){0, 0, 5, 3, 0};
    ANSWERS(STOPPED, elisa_agent_tree_grow(labels, CASES, 3, &limits, (uintptr_t)ask, (uintptr_t)price, (uintptr_t)&world, &tree, 1));
    limits.nodes = 0;
    ANSWERS(MALFORMED, elisa_agent_tree_grow(labels, CASES, 3, &limits, (uintptr_t)ask, (uintptr_t)price, (uintptr_t)&world, &tree, 1));
    ANSWERS(SHAPE, elisa_agent_tree_grow(labels, CASES, 3, &limits, 0, (uintptr_t)price, (uintptr_t)&world, &tree, 1));

    /* Key 0 has labels 1, 1, 0, of which the expert has the last right; it has key 1 right altogether. */
    const int64_t keys[] = {0, 0, 0, 1}, targets[] = {1, 1, 0, 1};
    const uint8_t rights[] = {0, 0, 1, 1};
    int64_t places[2];
    ANSWERS(0, elisa_agent_corrections_fit(keys, 4, targets, 4, rights, 4, 2, 0, places, 2));
    REQUIRE(places[0] == 0 && places[1] == -1);
    ANSWERS(0, elisa_agent_corrections_fit(keys, 4, targets, 4, rights, 4, 2, 1, places, 2));
    REQUIRE(places[0] == -1);
    ANSWERS(MALFORMED, elisa_agent_corrections_fit(keys, 4, targets, 3, rights, 4, 2, 1, places, 2));

    /* The expert in use is right on every fourth case, the first proposed on every other and the second on all 40. */
    uint8_t outcomes[120], accepted[2];
    double chances[2];
    int64_t chosen;
    ANSWERS(0, elisa_agent_experts_select(40, 0.05, (uintptr_t)right, 2, outcomes, 120, chances, 2, accepted, 2, &chosen, 1));
    REQUIRE(chosen == 1 && accepted[0] && accepted[1] && chances[0] == 1.0 / 1024 && chances[1] == 1.0 / (1 << 30));
    REQUIRE(outcomes[4] == 1 && outcomes[5] == 0 && outcomes[42] == 1 && outcomes[119] == 1);
    ANSWERS(0, elisa_agent_experts_select(8, 0.05, (uintptr_t)right, 2, outcomes, 16, chances, 1, accepted, 1, &chosen, 1));
    REQUIRE(chosen == -1 && chances[0] == 0.25);
    ANSWERS(STOPPED, elisa_agent_experts_select(40, 0.05, (uintptr_t)right, 1, outcomes, 120, chances, 2, accepted, 2, &chosen, 1));
    ANSWERS(MALFORMED, elisa_agent_experts_select(40, 1.0, (uintptr_t)right, 2, outcomes, 120, chances, 2, accepted, 2, &chosen, 1));
    return 0;
}
