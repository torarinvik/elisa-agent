/* Judges wholes by their parts through elisa_agent.h alone. A lamp is good when its colour is 1, and a pair when its
 * first mark is; one learner serves all lamps and one all pairs. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "elisa_agent.h"

enum { SHAPE = 20, LAMP = 0, PAIR = 1, SORTS = 2, FIRST = 10, SECOND = 11, THIRD = 12, TAKE = 4, OTHER = 5 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)

static int64_t judged(uintptr_t learner) {
    int64_t view[2], counts[2];
    REQUIRE(elisa_agent_inquiry_view(learner, view, 2, counts, 2) == 0);
    return counts[1];
}

int main(void) {
    ElisaAgentInquiry rule = {.price = 1.0, .largest = 2, .limit = -1, .shortlist = -1, .seed = 3};
    const int64_t unturned[2] = {0, 1};
    uintptr_t learners[SORTS];
    REQUIRE(elisa_agent_inquiry_open(&rule, 1, unturned, 1, NULL, 0, &learners[LAMP], 1) == 0);
    REQUIRE(elisa_agent_inquiry_open(&rule, 2, unturned, 2, NULL, 0, &learners[PAIR], 1) == 0);

    /* Taken over: the first lamp has another colour, the second is the same, and only the first whole has a third. */
    const int64_t lamps[5] = {LAMP, LAMP, LAMP, LAMP, LAMP}, names[5] = {FIRST, SECOND, THIRD, FIRST, SECOND};
    const int64_t halves[2] = {3, 5}, colours[5] = {0, 1, 2, 1, 1};
    for (int turn = 0; turn < 4; turn++)
        REQUIRE(elisa_agent_wholes_correct(learners, SORTS, lamps, 5, names, 5, halves, 2, colours, 5, TAKE, 1) == 0);
    REQUIRE(judged(learners[LAMP]) == 4 * 3 && judged(learners[PAIR]) == 0);

    /* Three wholes of a lamp and a pair, of which the second is right. The third differs in its pair alone. */
    const int64_t sorts[6] = {LAMP, PAIR, LAMP, PAIR, LAMP, PAIR}, parts[6] = {FIRST, SECOND, FIRST, SECOND, FIRST, SECOND};
    const int64_t ends[3] = {2, 4, 6}, codes[9] = {0, 1, 7, 1, 1, 7, 1, 0, 7}, actions[3] = {TAKE, TAKE, TAKE};
    /* Two pairs judged tell too little to look at a mark, four tell enough; then nothing is judged again. */
    const int64_t pairs[4] = {2, 4, 4, 4};
    for (int turn = 0; turn < 4; turn++) {
        REQUIRE(elisa_agent_wholes_study(learners, SORTS, sorts, 6, parts, 6, ends, 3, codes, 9, 1, TAKE) == 0);
        REQUIRE(judged(learners[LAMP]) == 4 * 3 && judged(learners[PAIR]) == pairs[turn]);
    }

    double against[6];
    REQUIRE(elisa_agent_wholes_weigh(learners, SORTS, sorts, 6, parts, 6, ends, 3, codes, 9, actions, 3, against, 6) == 0);
    REQUIRE(against[0] == 1 && against[2] == 0 && against[4] == 1);
    REQUIRE(against[3] < against[1] && against[3] < against[5]);
    /* Nothing is known of another action. */
    const int64_t others[3] = {OTHER, OTHER, OTHER};
    REQUIRE(elisa_agent_wholes_weigh(learners, SORTS, sorts, 6, parts, 6, ends, 3, codes, 9, others, 3, against, 6) == 0);
    REQUIRE(against[0] == 0 && against[1] == 0 && against[4] == 0 && against[5] == 0);
    /* A whole without parts has nothing against it, and no wholes have nothing at all. */
    const int64_t none = 0;
    REQUIRE(elisa_agent_wholes_weigh(learners, SORTS, NULL, 0, NULL, 0, &none, 1, NULL, 0, actions, 1, against, 2) == 0);
    REQUIRE(against[0] == 0 && against[1] == 0);
    REQUIRE(elisa_agent_wholes_weigh(learners, SORTS, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0) == 0);

    /* What does not fit is refused before anything is judged. */
    const int64_t falling[3] = {4, 2, 6}, unknown[6] = {LAMP, PAIR, LAMP, SORTS, LAMP, PAIR}, negative[9] = {0, 1, 7, 1, 1, 7, 1, -1, 7};
    const uintptr_t missing[SORTS] = {learners[LAMP], 0};
    REQUIRE(elisa_agent_wholes_study(learners, SORTS, sorts, 6, parts, 6, falling, 3, codes, 9, 1, TAKE) == SHAPE);
    REQUIRE(elisa_agent_wholes_study(learners, SORTS, unknown, 6, parts, 6, ends, 3, codes, 9, 1, TAKE) == SHAPE);
    REQUIRE(elisa_agent_wholes_study(learners, SORTS, sorts, 6, parts, 6, ends, 3, negative, 9, 1, TAKE) == SHAPE);
    REQUIRE(elisa_agent_wholes_study(missing, SORTS, sorts, 6, parts, 6, ends, 3, codes, 9, 1, TAKE) == SHAPE);
    REQUIRE(elisa_agent_wholes_study(learners, SORTS, sorts, 6, parts, 6, ends, 3, codes, 8, 1, TAKE) == SHAPE);
    REQUIRE(elisa_agent_wholes_study(learners, SORTS, sorts, 6, parts, 6, ends, 3, codes, 9, 3, TAKE) == SHAPE);
    REQUIRE(elisa_agent_wholes_study(learners, SORTS, sorts, 6, parts, 6, ends, 3, codes, 9, 1, -1) == SHAPE);
    REQUIRE(elisa_agent_wholes_correct(learners, SORTS, sorts, 6, parts, 6, ends, 3, codes, 9, TAKE, 1) == SHAPE);
    REQUIRE(elisa_agent_wholes_weigh(learners, SORTS, sorts, 6, parts, 6, NULL, 0, codes, 9, NULL, 0, against, 0) == SHAPE);
    REQUIRE(elisa_agent_wholes_weigh(learners, SORTS, sorts, 6, parts, 6, ends, 3, codes, 9, actions, 3, against, 5) == SHAPE);
    REQUIRE(judged(learners[LAMP]) == 4 * 3 && judged(learners[PAIR]) == 4);

    for (int sort = 0; sort < SORTS; sort++) elisa_agent_inquiry_close(learners[sort]);
    return 0;
}
