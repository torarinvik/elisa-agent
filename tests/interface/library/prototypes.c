/* Growing prototypes until they tell categories apart, through elisa_agent_discovery.h alone. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, NUMERIC = 219, CASES = 8 };

int main(void) {
    /* Category 0 lies on both sides of category 1, so that one prototype for each says some wrongly. */
    double values[CASES] = {-4, 4, 0, 0, 0, 0, 1, 1};
    int64_t labels[CASES] = {0, 0, 1, 1, 1, 1, 1, 1}, allowances[20], ends[10], sizes[3];
    double prototypes[20];
    ElisaAgentGrowthLimits limits = {3, 6, 0, 3, 0, 1};
    uintptr_t growth;
#define GROW(status) ANSWERS(status, elisa_agent_prototypes_grow(values, CASES, 1, labels, CASES, 2, &limits, &growth, 1))
#define READ() \
    ANSWERS(0, elisa_agent_prototypes_read(growth, allowances, 20, ends, 10, prototypes, 20, sizes, 3)); \
    elisa_agent_prototypes_close(growth)
    GROW(0);
    ANSWERS(SMALL, elisa_agent_prototypes_read(growth, allowances, 1, ends, 10, prototypes, 20, sizes, 3));
    READ();
    REQUIRE(sizes[1] == 2 && allowances[0] == 1 && allowances[1] == 1 && allowances[2] == 2 && allowances[3] == 1);
    REQUIRE(ends[0] == 2 && ends[1] == 5 && prototypes[0] == 0 && fabs(prototypes[1] - 1. / 3) < 1e-15);
    REQUIRE(prototypes[2] == -4 && prototypes[3] == 4 && prototypes[4] == prototypes[1]);
    limits.of_all = 1;
    GROW(0);
    READ();
    REQUIRE(sizes[1] == 0);
    limits.of_all = 6, limits.trials = 1;
    GROW(0);
    READ();
    REQUIRE(sizes[1] == 1);
    for (int at = 0; at < CASES; at++) values[at] = labels[at] ? -1.7e308 : 1.7e308;
    GROW(NUMERIC);
    labels[0] = 2;
    GROW(MALFORMED);
    ANSWERS(SHAPE, elisa_agent_prototypes_grow(values, CASES, 1, labels, CASES, 2, &limits, &growth, 0));
    return 0;
}
