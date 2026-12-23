/* Teaches a learner of relevance through elisa_agent.h alone. What is good reads one component of five, another splits
 * the problem in two with opposite answers, and among good offers the teacher takes the largest reading of a third. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"

enum { SHAPE = 20, DAMAGED = 86, SMALL = 87, COMPONENTS = 5, OFFERS = 6, STEPS = 600, TAKE = 3 };
enum { SPLIT, NOISE, MATTERS, ORDERED, MORE_NOISE };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)

static uint64_t drawn(uint64_t *state) {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    return *state ^= *state << 17;
}

static int good(const int64_t *row) { return (row[MATTERS] == 1) != (row[SPLIT] == 1); }

/* The good offer with the largest ordered reading, or -1 where none is good. */
static int64_t best(int64_t rows[OFFERS][COMPONENTS]) {
    int64_t found = -1;
    for (int64_t offer = 0; offer < OFFERS; offer++)
        if (good(rows[offer]) && (found < 0 || rows[offer][ORDERED] > rows[found][ORDERED])) found = offer;
    return found;
}

static uintptr_t copied(uintptr_t learner) {
    int64_t size;
    uintptr_t copy = 0;
    REQUIRE(elisa_agent_relevance_save(learner, NULL, 0, &size, 1) == SMALL && size > 0);
    uint8_t *image = malloc((size_t)size);
    REQUIRE(image && elisa_agent_relevance_save(learner, image, (size_t)size, &size, 1) == 0);
    image[size / 2] ^= 1;
    REQUIRE(elisa_agent_relevance_resume(image, (size_t)size, &copy, 1) == DAMAGED);
    image[size / 2] ^= 1;
    REQUIRE(elisa_agent_relevance_resume(image, (size_t)size, &copy, 1) == 0);
    REQUIRE(elisa_agent_relevance_resume(image, 0, &copy, 1) == DAMAGED);
    free(image);
    return copy;
}

int main(void) {
    const int64_t always[] = {SPLIT}, ordered[] = {ORDERED}, twice[] = {1, 1};
    int64_t rows[OFFERS][COMPONENTS], taught[2], sets, chosen, again, actions[OFFERS], late = 0;
    double weights[2], same[2], direction;
    uintptr_t learner = 0, copy = 0;
    uint64_t random = 88172645463325252u;
    ElisaAgentRelevance rule = {.keep = 0.5, .negligible = 1e-9, .largest = 2, .seed = 5};
    REQUIRE(elisa_agent_relevance_open(&rule, COMPONENTS, always, 1, ordered, 1, &learner, 1) == 0);
    for (int offer = 0; offer < OFFERS; offer++) actions[offer] = TAKE;
    for (int step = 0; step < STEPS; step++) {
        for (int offer = 0; offer < OFFERS; offer++)
            for (int place = 0; place < COMPONENTS; place++)
                rows[offer][place] = (int64_t)(drawn(&random) % (place == SPLIT ? 2 : place == ORDERED ? 50 : 3));
        int64_t right = best(rows);
        if (right < 0) continue;
        REQUIRE(elisa_agent_relevance_decide(learner, rows[0], OFFERS * COMPONENTS, actions, OFFERS, &chosen, 1) == 0);
        REQUIRE(chosen >= 0 && chosen < OFFERS);
        if (copy) {
            REQUIRE(elisa_agent_relevance_decide(copy, rows[0], OFFERS * COMPONENTS, actions, OFFERS, &again, 1) == 0 && again == chosen);
            REQUIRE(elisa_agent_relevance_votes(learner, rows[chosen], COMPONENTS, actions, 1, weights, 2) == 0);
            REQUIRE(elisa_agent_relevance_votes(copy, rows[chosen], COMPONENTS, actions, 1, same, 2) == 0);
            REQUIRE(memcmp(weights, same, sizeof same) == 0);
        }
        if (rows[chosen][ORDERED] == rows[right][ORDERED] && good(rows[chosen])) continue;
        late += step >= STEPS / 2;
        uint8_t verdict = (uint8_t)good(rows[chosen]), yes = 1;
        int64_t preferred[OFFERS][COMPONENTS];
        memcpy(preferred, rows, sizeof rows);
        memcpy(preferred[0], rows[right], sizeof *rows);
        memcpy(preferred[right], rows[0], sizeof *rows);
        for (int which = 0; which < 2; which++) {
            uintptr_t taught_one = which ? copy : learner;
            if (!taught_one) continue;
            REQUIRE(elisa_agent_relevance_judge(taught_one, rows[chosen], COMPONENTS, actions, 1, &verdict, 1) == 0);
            REQUIRE(elisa_agent_relevance_judge(taught_one, rows[right], COMPONENTS, actions, 1, &yes, 1) == 0);
            REQUIRE(elisa_agent_relevance_prefer(taught_one, preferred[0], OFFERS * COMPONENTS, TAKE) == 0);
        }
        if (!copy && step > 20) copy = copied(learner);
    }
    /* It ends by choosing as the teacher does, having found the direction, and few sets still vote. */
    REQUIRE(copy && late <= STEPS / 100);
    REQUIRE(elisa_agent_relevance_directions(learner, &direction, 1) == 0 && direction > 0);
    REQUIRE(elisa_agent_relevance_surviving(learner, rows[0], COMPONENTS, TAKE, &sets, 1) == 0 && sets > 0 && sets <= 7);
    REQUIRE(elisa_agent_relevance_taught(learner, taught, 2) == 0 && taught[0] == 2 * taught[1] && taught[1] > 0);
    /* What is refused teaches nothing. */
    uint8_t yes = 1;
    rows[0][NOISE] = -1;
    REQUIRE(elisa_agent_relevance_judge(learner, rows[0], COMPONENTS, actions, 1, &yes, 1) == SHAPE);
    REQUIRE(elisa_agent_relevance_judge(learner, rows[1], COMPONENTS - 1, actions, 1, &yes, 1) == SHAPE);
    REQUIRE(elisa_agent_relevance_prefer(learner, rows[1], COMPONENTS + 1, TAKE) == SHAPE);
    REQUIRE(elisa_agent_relevance_decide(learner, rows[1], 0, actions, 0, &chosen, 1) == SHAPE);
    REQUIRE(elisa_agent_relevance_taught(learner, taught, 2) == 0 && taught[0] == 2 * taught[1]);
    REQUIRE(elisa_agent_relevance_open(&rule, COMPONENTS, twice, 2, NULL, 0, &copy, 0) == SHAPE);
    elisa_agent_relevance_close(copy);
    REQUIRE(elisa_agent_relevance_open(&rule, COMPONENTS, twice, 2, NULL, 0, &copy, 1) == SHAPE);
    rule.keep = 1.0;
    REQUIRE(elisa_agent_relevance_open(&rule, COMPONENTS, NULL, 0, NULL, 0, &copy, 1) == SHAPE);
    elisa_agent_relevance_close(learner);
    elisa_agent_relevance_close(0);
    return 0;
}
