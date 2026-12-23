/* Judging wholes by their parts and hearing choosers in turn, through elisa_agent_searches.h alone. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, STOPPED = 202, PARTS = 9 };

/* What each part shows, the votes on each value shown, and what the learner was told, 0 for nothing. */
typedef struct {
    int64_t seen[PARTS], told[PARTS], failing, asked;
    double good[4], bad[4];
    int64_t unmet[4];
} Learner;

static int64_t asked(void *context, int64_t question, int64_t part, int64_t other, double *votes) {
    Learner *learner = context;
    if (++learner->asked == learner->failing) return -1;
    if (question == 3) return learner->seen[part] == learner->seen[other];
    if (question == 2) return learner->unmet[learner->seen[part]];
    if (question == 1) return learner->told[part] = other ? 1 : -1, 0;
    votes[0] = learner->good[learner->seen[part]];
    votes[1] = learner->bad[learner->seen[part]];
    return 0;
}

#define TOLD(...) (!memcmp(learner.told, (int64_t[PARTS]){__VA_ARGS__}, sizeof learner.told))

static void blames(void) {
    Learner learner = {.seen = {0, 1, 2, 3, 3, 3}, .good = {1, 1, 0, 0}, .bad = {0, 1, 1, 0.5}, .unmet = {0, 2, 1, 0}};
    int64_t bad;
    double weight;
    ANSWERS(0, elisa_agent_wholes_against(4, (uintptr_t)asked, (uintptr_t)&learner, &bad, 1, &weight, 1));
    REQUIRE(bad == 2 && weight == 0.5);
    /* Part 2 has the least ground of the three that differ. */
    const int64_t names[] = {1, 2, 3, 3, 2, 1}, ends[] = {3, 6};
#define CORRECT(COUNT) elisa_agent_wholes_correct(names, COUNT, ends, 2, (uintptr_t)asked, (uintptr_t)&learner)
    ANSWERS(0, CORRECT(6));
    REQUIRE(TOLD(0, 0, -1, 1, 1, 1));
    /* All held alike: part 1 shows most that no good part has. */
    memset(learner.told, 0, sizeof learner.told);
    memset(learner.good, 0, sizeof learner.good);
    memset(learner.bad, 0, sizeof learner.bad);
    ANSWERS(0, CORRECT(6));
    REQUIRE(TOLD(0, -1, 0, 1, 1, 1));
    ANSWERS(SHAPE, CORRECT(5));
    learner.asked = 0;
    learner.failing = 3;
    ANSWERS(STOPPED, CORRECT(6));
}

static void studies(void) {
    /* Whole 1 is right. Whole 2 has what whole 0 has otherwise, and a part that whole 1 lacks. */
    Learner learner = {.seen = {0, 1, 0, 2, 1, 1, 3}, .good = {1, 0, 0, 0}};
    const int64_t names[] = {0, 1, 0, 1, 0, 1, 5}, ends[] = {2, 4, 7};
#define STUDY(RIGHT) elisa_agent_wholes_study(names, 7, ends, 3, RIGHT, (uintptr_t)asked, (uintptr_t)&learner)
    ANSWERS(0, STUDY(1));
    REQUIRE(TOLD(0, -1, 0, 1, -1, 0, 0));
    ANSWERS(SHAPE, STUDY(3));
}

/* Chooser 0 holds candidates 1 and 3 level, and chooser 1 favours candidate 3 of these and candidate 0 of all. */
static int64_t against(void *context, int64_t chooser, int64_t candidate, double *held) {
    static const double rows[2][4][2] = {{{0, 2}, {0, 1}, {1, 0}, {0, 1}}, {{0}, {5}, {1}, {4}}};
    ++*(int64_t *)context;
    memcpy(held, rows[chooser][candidate], sizeof rows[0][0]);
    return 2 - chooser;
}

static void turns(void) {
    int64_t calls = 0, level[4], found;
#define LEVEL(CHOOSERS, WIDTH, ROOM) \
    elisa_agent_choosers_level(CHOOSERS, 4, WIDTH, (uintptr_t)against, (uintptr_t)&calls, level, ROOM, &found, 1)
    ANSWERS(0, LEVEL(1, 2, 4));
    REQUIRE(found == 2 && level[0] == 1 && level[1] == 3 && calls == 4);
    ANSWERS(0, LEVEL(2, 2, 4));
    REQUIRE(found == 1 && level[0] == 3 && calls == 10);
    ANSWERS(SHAPE, LEVEL(2, 2, 3));
    ANSWERS(SHAPE, LEVEL(2, 0, 4));
}

int main(void) {
    int64_t held = 0;
    for (int turn = 0; turn < 20000; turn++) {
        blames();
        studies();
        turns();
        if (turn == 2000) held = most_held();
    }
    REQUIRE(most_held() < held + held / 4);
    return 0;
}
