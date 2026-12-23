/* Proposing experts for the regions of an expert's errors, through elisa_agent_discovery.h alone.
 *
 * Case r is in region r % 3. The expert in use is right in region 0, on one case of two in region 1 and on none in region 2.
 * An expert says for one region on how many of its cases it is right. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202, FOREIGN = 215, COSTLY = 216, CASES = 12 };

struct expert { int64_t region, right; double cost; };
struct caller { struct expert experts[16]; int64_t count, asked, allowed, refined, stranger; double cost; };

static int64_t added(struct caller *caller, int64_t region, int64_t right, double cost) {
    caller->experts[++caller->count] = (struct expert){region, right, cost};
    return caller->count;
}

static int64_t ask(uintptr_t context, int64_t question, int64_t expert, const int64_t *rows, size_t count, double *cost) {
    struct caller *caller = (struct caller *)context;
    if (caller->asked++ == caller->allowed) return -1;
    if (question == 0) return rows[0] % 3;
    if (question == 1 && expert == 0) return rows[0] % 3 == 0 || (rows[0] % 3 == 1 && rows[0] % 2);
    if (question == 1) return rows[0] / 3 < caller->experts[expert].right;
    if (question == 4) {
        cost[0] = expert ? caller->experts[expert].cost : caller->cost;
        return expert == 0 ? 0 : expert == caller->stranger ? 2 : 1;
    }
    REQUIRE(count == CASES / 3 && rows[1] == rows[0] + 3);
    if (question == 3) {
        caller->refined = expert;
        return added(caller, rows[0], 4, 5.0);
    }
    added(caller, rows[0], 3, 2.0);
    return added(caller, rows[0], 3, 1.0);
}

int main(void) {
    struct caller caller = {.allowed = -1};
    ElisaAgentRegionLimits limits = {5, 3, 1};
    uintptr_t offers;
    int64_t pairs[40], ends[10], seeds[10], sizes[3];
    ANSWERS(0, elisa_agent_regions_propose(CASES, &limits, (uintptr_t)ask, (uintptr_t)&caller, &offers, 1));
    ANSWERS(0, elisa_agent_regions_offers(offers, pairs, 40, ends, 10, seeds, 10, sizes, 3));
    /* Region 2 has the most errors; the cheaper of its two experts is refined. */
    REQUIRE(caller.refined == 2 && sizes[1] == 5 + 3 && sizes[2] == 6 && seeds[3] == 2 && seeds[2] == 0 && seeds[5] == 0);
    REQUIRE(ends[4] == 10 && pairs[0] == 2 && pairs[1] == 1 && pairs[4] == 2 && pairs[5] == 3 && pairs[6] == 1 && pairs[7] == 4);
    /* Together the refined one and the cheaper of region 1 serve the most. */
    REQUIRE(ends[5] == 14 && pairs[10] == 2 && pairs[11] == 3 && pairs[12] == 1 && pairs[13] == 5);
    REQUIRE(pairs[15] == 3 && pairs[17] == 4 && pairs[19] == 2 && pairs[21] == 5);
    ANSWERS(SMALL, elisa_agent_regions_offers(offers, pairs, 40, ends, 7, seeds, 10, sizes, 3));
    ANSWERS(SHAPE, elisa_agent_regions_offers(offers, pairs, 40, ends, 10, seeds, 10, sizes, 2));
    elisa_agent_regions_close(offers);
#define REFUSED(status, ...) do { \
        caller = (struct caller){__VA_ARGS__}; \
        ANSWERS(status, elisa_agent_regions_propose(CASES, &limits, (uintptr_t)ask, (uintptr_t)&caller, &offers, 1)); \
    } while (0)
    for (int64_t allowed = 0; allowed < 20; allowed++) REFUSED(STOPPED, .allowed = allowed);
    REFUSED(FOREIGN, .allowed = -1, .stranger = 2);
    REFUSED(COSTLY, .allowed = -1, .cost = NAN);
    limits.regions = 0;
    REFUSED(MALFORMED, .allowed = -1);
    ANSWERS(SHAPE, elisa_agent_regions_propose(CASES, &limits, 0, 0, &offers, 1));
    return 0;
}
