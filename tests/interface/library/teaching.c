/* Teaching by takeover through elisa_agent_searches.h alone. The rule taught is the number of ones read so far, modulo
 * three: action 1, 2 or 3 after a history of zeros and ones. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { MALFORMED = 200, STOPPED = 202, SMALL = 87, SHAPE = 20 };
enum { BEGIN, OBSERVE, HELP, SHOW, JUDGE, DELAY, ACT, FOLLOW, ANSWER };
enum { LENGTH = 9, STATES = 3 };

typedef struct {
    uint64_t random;
    int64_t left, last, shown, acted, stop_at, calls, begun;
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
    case BEGIN: school->left = LENGTH, school->begun++; return 0;
    case OBSERVE: return school->left-- > 0 ? drawn(school, 2) : -1;
    case HELP: return count % 4 == 3 ? -2 : right(history, count); /* a helper that knows the rule, but not always */
    case SHOW: return school->shown = right(history, count);
    case JUDGE: return number == right(history, count) || number == 3;
    case DELAY: return 1;
    case ACT: school->acted++, school->last = number; return 0;
    case FOLLOW: REQUIRE(school->shown == right(history, count)); return 0;
    case ANSWER: return right(history, count);
    default: return -9;
    }
}

typedef struct {
    int64_t moves[600], answers[64];
    size_t sizes[2];
} Machine;

static Machine kept(uintptr_t handle) {
    Machine machine;
    REQUIRE(elisa_agent_taught_sizes(handle, machine.sizes, 2) == 0);
    REQUIRE(machine.sizes[0] <= 600 && machine.sizes[1] <= 64);
    ANSWERS(SMALL, elisa_agent_taught_read(handle, machine.moves, machine.sizes[0], machine.answers, machine.sizes[1] - 1));
    REQUIRE(elisa_agent_taught_read(handle, machine.moves, 600, machine.answers, 64) == 0);
    elisa_agent_taught_close(handle);
    return machine;
}

static int64_t answer(const Machine *machine, const int64_t *history, size_t count) {
    int64_t state = 0;
    for (size_t step = 0; step < count; step++) {
        size_t move = 0;
        while (move < machine->sizes[0] && (machine->moves[move] != state || machine->moves[move + 1] != history[step])) move += 3;
        if (move == machine->sizes[0]) return 0;
        state = machine->moves[move + 2];
    }
    return machine->answers[state];
}

static void require_rule(const Machine *machine, int judged) {
    for (int64_t word = 0; word < 256; word++) {
        int64_t history[8];
        for (int step = 0; step < 8; step++) history[step] = word >> step & 1;
        for (size_t count = 1; count <= 8; count++) {
            const int64_t given = answer(machine, history, count);
            REQUIRE(given == right(history, count) || (judged && given == 3));
        }
    }
}

static void teach(void) {
    ElisaAgentTeachingRule rule = {.clean = 40, .episodes = 2000, .takeovers = 1000, .states = 60};
    School school = {.random = 5};
    int64_t counts[6];
    uintptr_t handle;
    REQUIRE(elisa_agent_teaching_teach(&rule, (uintptr_t)ask, (uintptr_t)&school, counts, 6, &handle, 1) == 0);
    REQUIRE(counts[0] == 40 && counts[1] > 0 && counts[2] >= counts[1] && counts[3] == 0 && counts[4] == school.begun && counts[5] == 0);
    Machine machine = kept(handle);
    require_rule(&machine, 0);

    rule.answering = 1; /* a teacher who answers any history: one takeover for each state at most */
    REQUIRE(elisa_agent_teaching_teach(&rule, (uintptr_t)ask, (uintptr_t)&school, counts, 6, &handle, 1) == 0);
    REQUIRE(counts[0] == 40 && counts[1] <= STATES + 1 && counts[3] > 0);
    machine = kept(handle);
    REQUIRE(machine.sizes[1] <= STATES + 1);
    require_rule(&machine, 0);

    rule.answering = 0, rule.judging = 1; /* action 3 always stands */
    REQUIRE(elisa_agent_teaching_teach(&rule, (uintptr_t)ask, (uintptr_t)&school, counts, 6, &handle, 1) == 0);
    REQUIRE(counts[0] == 40);
    machine = kept(handle);
    require_rule(&machine, 1);

    rule.judging = 0, rule.helpers = 1; /* where the helper answers, following it is as good as the rule */
    REQUIRE(elisa_agent_teaching_teach(&rule, (uintptr_t)ask, (uintptr_t)&school, counts, 6, &handle, 1) == 0);
    REQUIRE(counts[0] == 40);
    elisa_agent_taught_close(handle);

    rule.helpers = 0, rule.delayed = 1, rule.unjudged = 2;
    REQUIRE(elisa_agent_teaching_teach(&rule, (uintptr_t)ask, (uintptr_t)&school, counts, 6, &handle, 1) == 0);
    REQUIRE(counts[0] == 40 && counts[5] > 0);
    machine = kept(handle);
    require_rule(&machine, 0);

    rule.answering = 1; /* no one answers any history and is late */
    ANSWERS(MALFORMED, elisa_agent_teaching_teach(&rule, (uintptr_t)ask, (uintptr_t)&school, counts, 6, &handle, 1));
    rule = (ElisaAgentTeachingRule){.clean = 40, .episodes = 2000, .takeovers = 1000, .states = 60};
    for (int64_t stop = 1; stop < 60; stop++) {
        School stopping = {.random = 5, .stop_at = stop};
        ANSWERS(STOPPED, elisa_agent_teaching_teach(&rule, (uintptr_t)ask, (uintptr_t)&stopping, counts, 6, &handle, 1));
        REQUIRE(stopping.calls == stop);
    }
    ANSWERS(SHAPE, elisa_agent_teaching_teach(&rule, 0, 0, counts, 6, &handle, 1));
}

/* A machine that always answers 1 is corrected at the first history with one 1; one that knows the rule never is. */
static void practise(void) {
    ElisaAgentTeachingRule rule = {.clean = 40, .episodes = 2000, .takeovers = 1, .states = 1};
    const int64_t same[] = {0, 0, 0, 0, 1, 0}, rows[] = {0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 2, 2, 0, 2, 2, 1, 0}, one[] = {1}, all[] = {1, 2, 3};
    School school = {.random = 5};
    int64_t counts[6];
    REQUIRE(elisa_agent_teaching_practise(&rule, same, 6, one, 1, (uintptr_t)ask, (uintptr_t)&school, counts, 6) == 0);
    REQUIRE(counts[0] == 0 && counts[1] == 1 && counts[2] > 0 && counts[2] <= LENGTH && counts[4] == school.begun);
    REQUIRE(elisa_agent_teaching_practise(&rule, rows, 18, all, 3, (uintptr_t)ask, (uintptr_t)&school, counts, 6) == 0);
    REQUIRE(counts[0] == 40 && counts[1] == 0 && counts[2] == 0 && counts[4] == 40);
    ANSWERS(MALFORMED, elisa_agent_teaching_practise(&rule, rows, 18, all, 2, (uintptr_t)ask, (uintptr_t)&school, counts, 6));
    ANSWERS(MALFORMED, elisa_agent_teaching_practise(&rule, rows, 17, all, 3, (uintptr_t)ask, (uintptr_t)&school, counts, 6));
    ANSWERS(SHAPE, elisa_agent_teaching_practise(&rule, rows, 18, all, 3, 0, 0, counts, 6));
    School stopping = {.random = 5, .stop_at = 30};
    ANSWERS(STOPPED, elisa_agent_teaching_practise(&rule, rows, 18, all, 3, (uintptr_t)ask, (uintptr_t)&stopping, counts, 6));
}

static void merge(void) {
    /* 0 0 0 0 with a, b, a, b and then 1 0 with a, b: two states and the first one's twin. */
    const int64_t seen[] = {0, 0, 0, 0, 1, 0}, ends[] = {4, 6};
    const int64_t told[] = {1, 1, 0, 1, 1, 1, 0, 2, 1, 1, 0, 1, 1, 1, 0, 2, 1, 1, 0, 1, 1, 1, 0, 2}, told_ends[] = {4, 8, 12, 16, 20, 24};
    uintptr_t handle;
    REQUIRE(elisa_agent_teaching_merge(seen, 6, ends, 2, told, 24, told_ends, 6, &handle, 1) == 0);
    const Machine machine = kept(handle);
    REQUIRE(machine.sizes[1] == 2);
    REQUIRE(answer(&machine, seen, 1) == 1 && answer(&machine, seen, 2) == 2 && answer(&machine, seen, 3) == 1);
    ANSWERS(MALFORMED, elisa_agent_teaching_merge(seen, 6, ends, 1, told, 24, told_ends, 6, &handle, 1));
    ANSWERS(MALFORMED, elisa_agent_teaching_merge(seen, 6, ends, 2, told, 23, told_ends, 6, &handle, 1));
    const int64_t wrong[] = {1, 9, 0, 1}, wrong_ends[] = {4}, one[] = {1};
    ANSWERS(MALFORMED, elisa_agent_teaching_merge(seen, 1, one, 1, wrong, 4, wrong_ends, 1, &handle, 1));
}

static void apprentice(void) {
    ElisaAgentApprenticeRule rule = {.unjudged = 1, .needed = 2, .share = 0.25, .rounds = 4};
    ElisaAgentApprenticeRule refused = rule;
    refused.share = 1.0;
    uintptr_t learner, again, handle;
    ANSWERS(MALFORMED, elisa_agent_apprentice_open(&refused, &learner, 1));
    REQUIRE(elisa_agent_apprentice_open(&rule, &learner, 1) == 0);
    School school = {.random = 11};
    for (int episode = 0; episode < 300; episode++) {
        int64_t seen[LENGTH], actions[LENGTH], played = 0, wrong = 0, mine;
        for (int step = 0; step < LENGTH; step++) seen[step] = drawn(&school, 2);
        while (played < LENGTH) {
            REQUIRE(elisa_agent_apprentice_action(learner, seen, (size_t)played + 1, &mine, 1) == 0);
            if (mine == 0) break;
            actions[played++] = mine;
            if ((wrong = mine != right(seen, (size_t)played))) break;
        }
        for (int64_t step = played; step < LENGTH; step++) actions[step] = right(seen, (size_t)step + 1);
        if (played < LENGTH || wrong)
            REQUIRE(elisa_agent_apprentice_taken_over(learner, seen, LENGTH, actions, LENGTH, played, !wrong, 0) == 0);
    }
    REQUIRE(elisa_agent_apprentice_machine(learner, &handle, 1) == 0);
    Machine machine = kept(handle);
    require_rule(&machine, 0);

    static int64_t words[20000];
    size_t count;
    ANSWERS(SMALL, elisa_agent_apprentice_write(learner, words, 3, &count, 1));
    REQUIRE(count <= 20000 && elisa_agent_apprentice_write(learner, words, count, &count, 1) == 0);
    REQUIRE(elisa_agent_apprentice_open(&rule, &again, 1) == 0);
    REQUIRE(elisa_agent_apprentice_read(again, words, count) == 0);
    REQUIRE(elisa_agent_apprentice_machine(again, &handle, 1) == 0);
    const Machine restored = kept(handle);
    REQUIRE(restored.sizes[0] == machine.sizes[0] && restored.sizes[1] == machine.sizes[1]);
    REQUIRE(memcmp(restored.moves, machine.moves, machine.sizes[0] * sizeof(int64_t)) == 0);
    ANSWERS(MALFORMED, elisa_agent_apprentice_read(again, words, count)); /* it has learned something */
    elisa_agent_apprentice_close(again);
    for (size_t shorter = 0; shorter < count; shorter += 1 + shorter / 7) {
        REQUIRE(elisa_agent_apprentice_open(&rule, &again, 1) == 0);
        ANSWERS(MALFORMED, elisa_agent_apprentice_read(again, words, shorter));
        elisa_agent_apprentice_close(again);
    }
    const int64_t seen[] = {0, 1}, actions[] = {1, 2};
    ANSWERS(MALFORMED, elisa_agent_apprentice_taken_over(learner, seen, 2, actions, 1, 1, 0, 0));
    ANSWERS(MALFORMED, elisa_agent_apprentice_taken_over(learner, seen, 2, actions, 2, 3, 0, 0));
    elisa_agent_apprentice_close(learner);
}

int main(void) {
    teach();
    practise();
    merge();
    apprentice();
    return 0;
}
