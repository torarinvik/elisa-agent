/* Machines whose parts are amended, through elisa_agent_searches.h alone. The rule taught is the number of ones read so
 * far, modulo three: action 1, 2 or 3 after a history of zeros and ones. */
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202 };
enum { BEGIN, OBSERVE, HELP, SHOW, ACT = 6, FOLLOW, STATES = 3 };

typedef struct {
    uint64_t random;
    int64_t length, left, helped, calls, stop_at;
} School;

static int64_t drawn(School *school, uint64_t below) {
    school->random = school->random * 6364136223846793005u + 1442695040888963407u;
    return (int64_t)((school->random >> 33) % below);
}

static int64_t right(const int64_t *history, size_t count) {
    int64_t ones = 0;
    for (size_t place = 0; place < count; place++) ones += history[place];
    return 1 + ones % STATES;
}

static int64_t ask(void *context, int64_t question, int64_t number, const int64_t *history, size_t count) {
    School *school = context;
    if (++school->calls == school->stop_at) return -9;
    switch (question) {
    case BEGIN: school->left = school->length; return 0;
    case OBSERVE: return school->left-- > 0 ? drawn(school, 2) : -1;
    case HELP: school->helped++; return history[count - 1] ? 2 : -2;
    case SHOW: return right(history, count);
    case ACT: REQUIRE(number == right(history, count)); return 0;
    case FOLLOW: return 0;
    default: return -9;
    }
}

static int64_t says(uintptr_t machines, int64_t machine, const int64_t *history, size_t count) {
    int64_t moves[300], answers[60], helpers[2], sizes[4];
    int64_t choice = elisa_agent_amending_choice(machines, machine, history, count);
    if (choice >= 0) return choice;
    REQUIRE(elisa_agent_amending_read(machines, machine, moves, 300, answers, 60, helpers, 2, sizes, 4) == 0);
    REQUIRE(helpers[-1 - choice] < 0);
    return says(machines, -1 - helpers[-1 - choice], history, count);
}

int main(void) {
    School school = {8, 3, 0, 0, 0, 0};
    uintptr_t machines, call = (uintptr_t)ask, context = (uintptr_t)&school;
    int64_t part, learner, more, counts[4], sizes[4], moves[300], answers[60], helpers[2], episode;
    ANSWERS(0, elisa_agent_amending_open(&machines, 1));
    ANSWERS(0, elisa_agent_amending_merge(machines, NULL, 0, NULL, 0, call, context, &part, 1));
    ElisaAgentAmendingRule rule = {3, 200, INT64_MAX};
    ANSWERS(0, elisa_agent_amending_teach(machines, part, &rule, call, context, &part, 1, counts, 4));
    REQUIRE(counts[0] == 3 && counts[1] > 0 && counts[2] >= counts[1] && counts[3] >= counts[1] + 3);

    /* The part was right on short episodes. On longer ones it errs where the machine asks it, and is shown more. */
    int64_t offered[] = {0, -1 - part};
    ANSWERS(0, elisa_agent_amending_merge(machines, NULL, 0, offered, 2, call, context, &learner, 1));
    school.length = 12;
    rule = (ElisaAgentAmendingRule){60, 3000, INT64_MAX};
    ANSWERS(0, elisa_agent_amending_teach(machines, learner, &rule, call, context, &more, 1, counts, 4));
    REQUIRE(counts[0] == 60 && more != learner && school.helped > 0);
    int64_t wrong_before = 0;
    for (int64_t round = 0; round < 200; round++) {
        int64_t history[12];
        for (int place = 0; place < 12; place++) history[place] = drawn(&school, 2);
        REQUIRE(says(machines, more, history, 12) == right(history, 12));
        wrong_before += says(machines, part, history, 12) != right(history, 12);
    }
    REQUIRE(wrong_before > 0);
    ANSWERS(SMALL, elisa_agent_amending_read(machines, more, moves, 0, answers, 60, helpers, 2, sizes, 4));
    ANSWERS(0, elisa_agent_amending_read(machines, more, moves, 300, answers, 60, helpers, 2, sizes, 4));
    REQUIRE(sizes[1] == 1 && sizes[2] == 2 && helpers[0] == 0 && helpers[1] < -1 - part && sizes[3] == 1 + STATES);

    /* One more episode that says nothing new leaves as many states. An unjudged step says nothing at all. */
    const int64_t seen[] = {1, 1}, shown[] = {-1, 3}, bad[] = {-2, 1};
    ANSWERS(0, elisa_agent_amending_show(machines, seen, 2, shown, 2, &episode, 1));
    ANSWERS(0, elisa_agent_amending_amend(machines, more, episode, call, context, &learner, 1));
    ANSWERS(0, elisa_agent_amending_read(machines, learner, moves, 300, answers, 60, helpers, 2, sizes, 4));
    REQUIRE(sizes[3] == 1 + STATES);

    ANSWERS(MALFORMED, elisa_agent_amending_show(machines, seen, 2, shown, 1, &episode, 1));
    ANSWERS(MALFORMED, elisa_agent_amending_show(machines, seen, 2, bad, 2, &episode, 1));
    ANSWERS(MALFORMED, elisa_agent_amending_amend(machines, 1 << 20, 0, call, context, &learner, 1));
    ANSWERS(MALFORMED, elisa_agent_amending_merge(machines, &(int64_t){1 << 20}, 1, NULL, 0, call, context, &learner, 1));
    ANSWERS(SHAPE, elisa_agent_amending_teach(machines, part, &rule, 0, context, &more, 1, counts, 4));
    school.stop_at = school.calls + 40;
    ANSWERS(STOPPED, elisa_agent_amending_teach(machines, part, &rule, call, context, &more, 1, counts, 4));
    elisa_agent_amending_close(machines);
    elisa_agent_amending_close(0);
    return 0;
}
