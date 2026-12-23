/* Acquiring bridges, heads, companions, quotients and states of trees through elisa_agent_discovery.h alone. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202, CASES = 8, MOST = 32 };

/* What was asked, in its order, and how much may be. */
struct trace { int64_t asked[MOST][4], count, allowed, bridges; };

static int64_t noted(struct trace *trace, int64_t question, int64_t first, int64_t second, int64_t third) {
    if (trace->count >= trace->allowed) return 0;
    int64_t row[4] = {question, first, second, third};
    memcpy(trace->asked[trace->count++], row, sizeof row);
    return 1;
}

static int64_t bridging(uintptr_t context, int64_t question, int64_t first, int64_t second, int64_t third) {
    struct trace *trace = (struct trace *)context;
    if (!noted(trace, question, first, second, third)) return -1;
    return question == 0 ? trace->bridges++ : 1;
}

static void bridges(void) {
    const uint8_t sources[] = {0, 1};
    const int64_t said[] = {5, -1, 7}, taken[] = {7, 5, -1, 5};
    ElisaAgentBridgeRule rule = {2, 100, 1};
    struct trace trace = {.allowed = MOST};
    int64_t routes;
#define BRIDGE() elisa_agent_bridges_complete(sources, 2, said, 3, taken, 4, &rule, (uintptr_t)bridging, (uintptr_t)&trace, &routes, 1)
    ANSWERS(0, BRIDGE());
    /* Source 1 with teacher 0 in two ways, each completed by consumers 1 and 3, then with teacher 2, by consumer 0. */
    const int64_t shared[][4] = {{0, 1, 0, 0}, {1, 0, 1, -1}, {1, 0, 3, -1}, {0, 1, 0, 1}, {1, 1, 1, -1}, {1, 1, 3, -1},
                                 {0, 1, 2, 0}, {1, 2, 0, -1}, {0, 1, 2, 1}, {1, 3, 0, -1}};
    REQUIRE(routes == 6 && trace.count == 10 && !memcmp(trace.asked, shared, sizeof shared));
    rule = (ElisaAgentBridgeRule){2, 2, 0};
    trace = (struct trace){.allowed = MOST};
    ANSWERS(0, BRIDGE());
    const int64_t apart[][4] = {{0, 1, 0, 0}, {1, 0, 1, -1}, {0, 1, 0, 0}, {1, 1, 3, -1}};
    REQUIRE(routes == 2 && trace.count == 4 && !memcmp(trace.asked, apart, sizeof apart));
    for (int64_t allowed = 0; allowed < 4; allowed++) {
        trace = (struct trace){.allowed = allowed};
        ANSWERS(STOPPED, BRIDGE());
    }
    rule.most = 0;
    ANSWERS(MALFORMED, BRIDGE());
    ANSWERS(SHAPE, elisa_agent_bridges_complete(sources, 2, said, 3, taken, 4, &rule, 0, 0, &routes, 1));
}

/* Feature f has f heads, of which head h is right on the first f + h cases. Two features are proposed for each. */
static int64_t heading(uintptr_t context, int64_t question, int64_t first, int64_t second, int64_t third) {
    struct trace *trace = (struct trace *)context;
    if (question == 1) return second < trace->bridges + first;
    if (!noted(trace, question, first, second, third)) return -1;
    if (question == 0) return trace->bridges = first, first < second ? first : second;
    return third < 2 ? third : 2;
}

static double price(uintptr_t context, int64_t head) {
    return context ? 9.0 - (double)head : 0.0;
}

static void heads(void) {
    ElisaAgentHeadRule rule = {2, 7, 3, 9, 3};
    struct trace trace = {.allowed = MOST};
    int64_t features;
#define HEADS() elisa_agent_heads_search(&rule, (uintptr_t)heading, (uintptr_t)price, (uintptr_t)&trace, &features, 1)
    ANSWERS(0, HEADS());
    /* Feature 0 has no head. From feature 2 on, one head is right on all three cases, so no more are proposed. */
    const int64_t asked[][4] = {{0, 0, 3, -1}, {2, 0, -1, 5}, {0, 1, 3, -1}, {2, 1, 0, 3},
                                {0, 2, 3, -1}, {0, 3, 3, -1}, {0, 4, 3, -1}, {0, 5, 3, -1}};
    REQUIRE(features == 6 && trace.count == 8 && !memcmp(trace.asked, asked, sizeof asked));
    rule.most_refinements = 0;
    trace = (struct trace){.allowed = MOST};
    ANSWERS(0, HEADS());
    REQUIRE(features == 2 && trace.count == 2);
    rule.most_refinements = 1;
    trace = (struct trace){.allowed = 1};
    ANSWERS(STOPPED, HEADS());
    rule.features = 8;
    ANSWERS(MALFORMED, HEADS());
    ANSWERS(SHAPE, elisa_agent_heads_search(&rule, (uintptr_t)heading, 0, 0, &features, 1));
}

/* Companion c says bit c of a case. */
static int64_t observe(uintptr_t context, int64_t companion, int64_t *answers, size_t count) {
    struct trace *trace = (struct trace *)context;
    if (!noted(trace, 0, companion, 0, 0)) return trace->bridges;
    for (size_t place = 0; place < count; place++) answers[place] = (int64_t)place >> companion & 1;
    return 1;
}

static void companions(void) {
    int64_t keys[CASES] = {0}, labels[CASES], sets[MOST], ends[MOST], sizes[2];
    for (int64_t place = 0; place < CASES; place++) labels[place] = (place ^ place >> 1) & 1;
    ElisaAgentCompanionRule rule = {3, 3, 100, 2, 0};
    struct trace trace = {.allowed = MOST};
#define REFINE(room) elisa_agent_companions_refine(keys, CASES, labels, CASES, &rule, (uintptr_t)observe, (uintptr_t)&trace, sets, MOST, ends, room, sizes, 2)
    ANSWERS(SMALL, REFINE(1));
    REQUIRE(sizes[0] == 2 && sizes[1] == 5 && trace.count == 3);
    ANSWERS(0, REFINE(2));
    /* Bits 0 and 1 tell the labels apart, and so do all three. */
    REQUIRE(ends[0] == 2 && ends[1] == 5 && sets[0] == 0 && sets[1] == 1 && sets[2] == 0 && sets[3] == 1 && sets[4] == 2);
    rule.early = 1;
    rule.wanted = 1;
    trace = (struct trace){.allowed = MOST};
    ANSWERS(0, REFINE(MOST));
    REQUIRE(sizes[0] == 1 && sizes[1] == 2 && trace.count == 3);
    rule.tried = 3;
    ANSWERS(0, REFINE(MOST));
    REQUIRE(sizes[0] == 0 && sizes[1] == 0);
    trace = (struct trace){.allowed = 0, .bridges = -1};
    ANSWERS(STOPPED, REFINE(MOST));
    /* Answers that were never written are no numbers of cases. */
    trace.bridges = 1;
    ANSWERS(STOPPED, REFINE(MOST));
    labels[0] = CASES;
    ANSWERS(MALFORMED, REFINE(MOST));
}

static void quotients(void) {
    const char *written = "\"b\"{\"$tuple\":[1,null]}\"a\"";
    int64_t ends[] = {3, 22, 25};
    /* Label 2 is the commonest, but neither key has it most often. */
    const int64_t keys[] = {0, 0, 0, 1, 1, 1, 2, 2, 2, 0, 1}, labels[] = {0, 0, 2, 1, 1, 2, 0, 0, 2, 2, 2};
    int64_t codes[3], fallback;
    uint8_t digest[32];
#define FIT() elisa_agent_quotient_fit(keys, 11, labels, 11, (const uint8_t *)written, 25, ends, 3, codes, 3, &fallback, 1, digest, 32)
    ANSWERS(0, FIT());
    REQUIRE(codes[0] == 0 && codes[1] == 1 && codes[2] == 0 && fallback == 2);
    const uint8_t expected[] = {0xf1, 0x15, 0x15, 0x27, 0x47, 0xc5, 0x9c, 0x0e, 0x51, 0x1f, 0x5d, 0x0f, 0x42, 0x21, 0xbd, 0x99,
                                 0x20, 0x1e, 0x17, 0x38, 0xde, 0x3e, 0x0e, 0x35, 0x33, 0xd1, 0xcd, 0xbd, 0xeb, 0x85, 0xcf, 0x0c};
    REQUIRE(!memcmp(digest, expected, sizeof expected));
    ends[1] = 3;
    ANSWERS(MALFORMED, FIT());
    ends[1] = 22;
    ends[2] = 24;
    ANSWERS(MALFORMED, FIT());
    ANSWERS(SHAPE, elisa_agent_quotient_fit(keys, 11, labels, 11, (const uint8_t *)written, 25, ends, 3, codes, 2, &fallback, 1, digest, 32));
}

static void states(void) {
    /* Two nodes with the same labels in another order, and one with fewer. */
    const char *written = "\"b\"\"a\"\"b\"" "\"b\"\"b\"\"a\"" "\"a\"\"a\"", *target = "\"answer\"";
    const char *expected = "{\"format\":\"empirical-node-counts-v1\",\"states\":["
                           "{\"chosen\":\"a\",\"counts\":[[\"a\",2]]},{\"chosen\":\"b\",\"counts\":[[\"a\",1],[\"b\",30]]}"
                           "],\"target\":\"answer\"}";
    const int64_t ends[] = {3, 6, 9, 12, 15, 18, 21, 24};
    int64_t counts[] = {0, 1, 30, 0, 30, 1, 0, 2}, nodes[] = {3, 6, 8}, codes[3], sizes[2];
    uint8_t meaning[256];
#define CODE(ROOM) elisa_agent_tree_states((const uint8_t *)written, 24, ends, 8, counts, 8, nodes, 3, (const uint8_t *)target, 8, codes, 3, \
                                           meaning, ROOM, sizes, 2)
    ANSWERS(SMALL, CODE(10));
    REQUIRE(sizes[0] == 2 && sizes[1] == (int64_t)strlen(expected));
    ANSWERS(0, CODE(sizeof meaning));
    REQUIRE(codes[0] == 1 && codes[1] == 1 && codes[2] == 0 && !memcmp(meaning, expected, strlen(expected)));
    counts[1] = -1;
    ANSWERS(MALFORMED, CODE(sizeof meaning));
    counts[1] = 1;
    nodes[0] = 0;
    ANSWERS(MALFORMED, CODE(sizeof meaning));
    nodes[0] = 6;
    ANSWERS(MALFORMED, CODE(sizeof meaning));
    ANSWERS(SHAPE, elisa_agent_tree_states((const uint8_t *)written, 24, ends, 8, counts, 7, nodes, 3, (const uint8_t *)target, 8, codes, 3,
                                           meaning, sizeof meaning, sizes, 2));
}

int main(void) {
    bridges();
    heads();
    companions();
    quotients();
    states();
    return 0;
}
