/* Keeping the hypotheses that agree with what was observed, through elisa_agent_agreements.h alone.
 *
 * Part p of the first family answers p % 4 whatever the input, and part p of the second whether the input is below p. */
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_agreements.h"
#include "require.h"

enum { SHAPE = 20, MALFORMED = 200, STOPPED = 202, REFUTED = 209, DIVIDED = 210, FIRST = 6, PARTS = 12 };

struct world { int64_t inputs[8], numbers, asked, allowed; const int64_t *parts; };

static int64_t answer(int64_t family, int64_t part, int64_t input) {
    return family == 0 ? part % 4 : input < part - FIRST;
}

static int64_t ask(uintptr_t context, int64_t question, int64_t family, int64_t part, int64_t place) {
    struct world *world = (struct world *)context;
    if (++world->asked > world->allowed) return -1;
    int64_t said = answer(family, world->parts ? world->parts[part] : part, world->inputs[place]);
    return question == 1 ? said : said == (family == 0 ? 2 : world->inputs[place] < 3);
}

int main(void) {
    const int64_t ends[] = {FIRST, PARTS};
    struct world world = {{1, 5}, 0, 0, 1000, NULL};
    int64_t kept[PARTS], kept_ends[2], evaluations = 0, input;
    /* Only part 2 answers 2, and the parts 2 to 5 of the second family tell 1 and 5 apart as 3 does. */
    ANSWERS(0, elisa_agent_agreements_fit(ends, 2, 2, (uintptr_t)ask, (uintptr_t)&world, kept, PARTS, kept_ends, 2, &evaluations, 1));
    REQUIRE(kept_ends[0] == 1 && kept_ends[1] == 5 && kept[0] == 2 && kept[1] == FIRST + 2 && kept[4] == FIRST + 5);
    REQUIRE(evaluations == world.asked && evaluations == 5 + 2 + 2 + 2 * 4);

    /* Input 4 splits those four one to three, and 3 in halves. */
    world = (struct world){{1, 4, 3, 7}, 0, 0, 1000, kept};
    ANSWERS(0, elisa_agent_agreements_question(kept_ends, 2, 4, (uintptr_t)ask, (uintptr_t)&world, &input, 1, &evaluations, 1));
    REQUIRE(input == 2);
    ANSWERS(0, elisa_agent_agreements_unite(kept_ends, 2, (uintptr_t)ask, (uintptr_t)&world, &evaluations, 1));
    ANSWERS(0, elisa_agent_agreements_question(kept_ends, 2, 1, (uintptr_t)ask, (uintptr_t)&world, &input, 1, &evaluations, 1));
    REQUIRE(input == -1);
    world.inputs[0] = 4;
    ANSWERS(DIVIDED, elisa_agent_agreements_unite(kept_ends, 2, (uintptr_t)ask, (uintptr_t)&world, &evaluations, 1));

    const int64_t few[] = {2, PARTS}, none[] = {FIRST, FIRST};
    world.parts = NULL;
    ANSWERS(REFUTED, elisa_agent_agreements_fit(few, 2, 1, (uintptr_t)ask, (uintptr_t)&world, kept, PARTS, kept_ends, 2, &evaluations, 1));
    ANSWERS(MALFORMED, elisa_agent_agreements_fit(none, 2, 1, (uintptr_t)ask, (uintptr_t)&world, kept, PARTS, kept_ends, 2, &evaluations, 1));
    ANSWERS(SHAPE, elisa_agent_agreements_fit(ends, 2, 1, (uintptr_t)ask, (uintptr_t)&world, kept, 1, kept_ends, 2, &evaluations, 1));
    world.allowed = 0;
    ANSWERS(STOPPED, elisa_agent_agreements_question(ends, 2, 1, (uintptr_t)ask, (uintptr_t)&world, &input, 1, &evaluations, 1));
    return 0;
}
