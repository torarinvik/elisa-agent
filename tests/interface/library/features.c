/* Composing features from seeds by rules, through elisa_agent_discovery.h alone. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202, UNSCORED = 218, RULES = 4 };

struct rule { int64_t arity, inputs[2], output; double score; };
struct library { struct rule rules[RULES]; int64_t asked, allowed, furthest; };

/* 0 to 1; 0 and 1 to 0; one that cannot be applied; 5 to 6. */
static const struct library LIBRARY = {{{1, {0}, 1, 0}, {2, {0, 1}, 0, 1}, {0, {0}, 0, NAN}, {1, {5}, 6, 0}}, 0, -1, 0};

static int64_t ask(uintptr_t context, int64_t question, int64_t rule, int64_t place, double *score) {
    struct library *library = (struct library *)context;
    if (library->asked++ == library->allowed) return -1;
    if (rule > library->furthest) library->furthest = rule;
    if (question == 0) return library->rules[rule].arity;
    if (question == 2) return score[0] = library->rules[rule].score, 0;
    return place < 0 ? library->rules[rule].output : library->rules[rule].inputs[place];
}

int main(void) {
    const int64_t seeds[] = {0, 1}, target = 1;
    struct library library = LIBRARY;
    ElisaAgentComposingLimits limits = {1, 100, 100, 0};
    uintptr_t made;
    int64_t features[60], parts[60], sizes[2];
#define COMPOSE(status, targets) \
    ANSWERS(status, elisa_agent_features_compose(seeds, 2, RULES, &target, targets, &limits, (uintptr_t)ask, (uintptr_t)&library, &made, 1))
#define READ() ANSWERS(0, elisa_agent_features_read(made, features, 60, parts, 60, sizes, 2)); elisa_agent_features_close(made)
    COMPOSE(0, 0);
    ANSWERS(SMALL, elisa_agent_features_read(made, features, 60, parts, 2, sizes, 2));
    READ();
    /* Seed 0 of type 0, seed 1 of type 1, rule 0 of seed 0 and rule 1 of both, which its second input would only repeat. */
    REQUIRE(sizes[0] == 4 * 3 && sizes[1] == 3 && features[0] == -1 && features[1] == 0 && features[3] == -2 && features[4] == 1);
    REQUIRE(features[6] == 0 && features[7] == 1 && features[8] == 1 && parts[0] == 0);
    REQUIRE(features[9] == 1 && features[10] == 0 && features[11] == 3 && parts[1] == 0 && parts[2] == 1);
    limits.scored = 1;
    COMPOSE(0, 0);
    READ();
    REQUIRE(sizes[0] == 4 * 3 && features[6] == 1 && features[9] == 0);
    limits = (ElisaAgentComposingLimits){2, 3, 0, 0};
    library = LIBRARY;
    COMPOSE(0, 0);
    READ();
    REQUIRE(sizes[0] == 3 * 3 && library.furthest == 0);
    limits = (ElisaAgentComposingLimits){1, 100, 0, 0};
    library.rules[1].output = 7;
    COMPOSE(0, 1);
    READ();
    REQUIRE(sizes[0] == 3 * 3 && features[6] == 0);
    limits.scored = 1;
    library.rules[0].score = INFINITY;
    COMPOSE(UNSCORED, 0);
    for (int64_t allowed = 0; allowed < 6; allowed++) {
        library = LIBRARY, library.allowed = allowed;
        COMPOSE(STOPPED, 0);
        library = LIBRARY, library.allowed = allowed;
        COMPOSE(STOPPED, 1);
    }
    limits.features = 0;
    COMPOSE(MALFORMED, 0);
    ANSWERS(SHAPE, elisa_agent_features_compose(seeds, 2, RULES, &target, 0, &limits, 0, 0, &made, 1));
    return 0;
}
