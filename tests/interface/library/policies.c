/* When to stop refining, what to refine next and which policies are safe, through elisa_agent_discovery.h alone. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, MALFORMED = 200 };

int main(void) {
    /* From a bound of ten times the target one run answered after 1 more, from a hundred times two spent 9 for nothing. */
    ElisaAgentRefiningState states[] = {{10, 5, 1}, {100, 50, 1}, {100, 1, 1}};
    const int64_t ends[] = {1, 2, 3};
    const double answered[] = {1, 0, 0}, costs[] = {2, 10, 10};
    ElisaAgentStoppingWay way = {1, .1, 1, 0};
    uintptr_t rule;
#define OPEN(status) ANSWERS(status, elisa_agent_stopping_open(&way, states, 3, ends, 3, answered, 3, costs, 3, &rule, 1))
    OPEN(0);
    ElisaAgentRefiningState near = {12, 6, 1}, far = {90, 50, 1}, unseen = {1e9, 0, 1}, split = {100, 1, 0};
    REQUIRE(!elisa_agent_stopping_stops(rule, &near) && elisa_agent_stopping_stops(rule, &far) && !elisa_agent_stopping_stops(rule, &unseen));
    elisa_agent_stopping_close(rule);
    way.by_charge = 1, way.width = .4;
    OPEN(0);
    split.open_charge = 80;
    REQUIRE(elisa_agent_stopping_stops(rule, &states[1]) && elisa_agent_stopping_stops(rule, &states[2]) && !elisa_agent_stopping_stops(rule, &split));
    elisa_agent_stopping_close(rule);
    way.width = 0;
    OPEN(MALFORMED);

    const double charges[] = {1, 3, 6}, prices[] = {1, 1, 2}, free_one[] = {1, 1, 0}, bad[] = {1, NAN, 0};
    int64_t item, order[4], safe;
    ANSWERS(0, elisa_agent_refining_next(charges, 3, prices, 3, &item, 1));
    REQUIRE(item == 1);
    ANSWERS(0, elisa_agent_refining_next(charges, 3, free_one, 3, &item, 1));
    REQUIRE(item == 2);
    ANSWERS(MALFORMED, elisa_agent_refining_next(charges, 3, bad, 3, &item, 1));

    ElisaAgentAudit audits[] = {{1000, 0}, {1000, 500}, {2000, 1}, {0, 0}};
    ANSWERS(0, elisa_agent_policies_order(audits, 4, .05, order, 4));
    REQUIRE(order[0] == 2 && order[1] == 0 && order[2] == 1 && order[3] == 3);
    ANSWERS(0, elisa_agent_policies_declare(audits, 4, order, 4, .05, .01, &safe, 1));
    REQUIRE(safe == 2);
    ANSWERS(SHAPE, elisa_agent_policies_order(audits, 4, .05, order, 3));
    audits[2].wrong = 2001;
    ANSWERS(MALFORMED, elisa_agent_policies_declare(audits, 4, order, 4, .05, .01, &safe, 1));
    return 0;
}
