/* Cutting a measured number into intervals by labels, through elisa_agent_discovery.h alone. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, MALFORMED = 200, STOPPED = 202, UNMEASURED = 212, UNRANKED = 213, MISPLACED = 214, CASES = 8 };
enum { LOWEST, PUREST, LIKED };
enum { UPPER, MIDDLE, CHOSEN };

struct caller { int64_t asked[3], allowed; double measured, liked, share; };

/* Cases measure 0, 7, 6, 5, 4, 3, 2, 1. The highest cut is liked most. */
static int64_t ask(uintptr_t context, int64_t question, int64_t row, const int64_t *below, const int64_t *above, size_t classes, double *numbers) {
    struct caller *caller = (struct caller *)context;
    caller->asked[question]++;
    if (caller->allowed-- == 0) return -1;
    if (question == 0) {
        numbers[0] = caller->measured * (double)((CASES - row) % CASES);
    } else if (question == 1) {
        int64_t low = 0, high = 0;
        for (size_t label = 0; label < classes; label++) low += below[label], high += above[label];
        numbers[0] = caller->liked * (double)(low - high);
    } else {
        numbers[0] += caller->share * (numbers[1] - numbers[0]);
    }
    return 0;
}

int main(void) {
    /* By what they measure the labels are 0 0 1 1 1 0 0 0. */
    const int64_t labels[CASES] = {0, 0, 0, 0, 1, 1, 1, 0};
    double values[CASES], boundaries[CASES];
    int64_t rows[CASES], count;
    struct caller caller = {{0, 0, 0}, -1, 1.0, 1.0, .25};
    ElisaAgentIntervalOptions options = {LOWEST, UPPER, 1};
#define FIT(what, room) elisa_agent_intervals_##what(values, CASES, labels, CASES, 2, &options, (uintptr_t)ask, \
                                                     (uintptr_t)&caller, boundaries, CASES, rows, room, &count, 1)
    ANSWERS(0, FIT(fit, 3));
    REQUIRE(caller.asked[0] == CASES && values[1] == 7.0 && count == 3 && boundaries[0] == 2.0 && boundaries[1] == 5.0);
    REQUIRE(labels[rows[0]] == 0 && labels[rows[1]] == 1 && labels[rows[2]] == 0);
    options.measuring = 0;
    options.placing = MIDDLE;
    ANSWERS(0, FIT(fit, CASES));
    REQUIRE(caller.asked[0] == CASES && count == 3 && boundaries[0] == 1.5 && boundaries[1] == 4.5);
    ANSWERS(0, FIT(cut, 2));
    REQUIRE(count == 2 && boundaries[0] == 4.5 && caller.asked[1] == 0);
    options = (ElisaAgentIntervalOptions){LIKED, CHOSEN, 0};
    ANSWERS(0, FIT(cut, 2));
    REQUIRE(count == 2 && boundaries[0] == 4.25 && caller.asked[1] == CASES - 1 && caller.asked[2] == 1);
    caller.share = 2;
    ANSWERS(MISPLACED, FIT(cut, 2));
    caller.liked = NAN;
    ANSWERS(UNRANKED, FIT(fit, 2));
    caller.allowed = 0;
    ANSWERS(STOPPED, FIT(fit, 2));
    ANSWERS(MALFORMED, FIT(cut, 1));
    options.ranking = 3;
    ANSWERS(MALFORMED, FIT(fit, 2));
    options = (ElisaAgentIntervalOptions){PUREST, UPPER, 1};
    caller.allowed = -1, caller.measured = INFINITY;
    ANSWERS(UNMEASURED, FIT(fit, 2));
    caller.measured = 0;
    ANSWERS(0, FIT(cut, 2));
    REQUIRE(count == 1);
    ANSWERS(SHAPE, elisa_agent_intervals_fit(values, CASES, labels, CASES, 2, &options, 0, 0, boundaries, CASES, rows, 2, &count, 1));
    return 0;
}
