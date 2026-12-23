/* Learning a machine from sequences and their answers, and running it, through elisa_agent_searches.h alone. */
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, MALFORMED = 200, STOPPED = 202, NONE_FITS = 208, UNKNOWN = 99 };
enum { ANSWER, LENGTH, SYMBOL, SUM, BEGIN };

/* Symbol 1 counts, symbol 0 does not. `counting` asks for what the last symbol changed. */
struct world { int64_t asked, drawn, allowed; int counting; };

static int64_t ones(const int64_t *sequence, size_t length) {
    int64_t count = 0;
    for (size_t at = 0; at < length; at++) count += sequence[at];
    return count;
}

static int64_t ask(uintptr_t context, int64_t question, const int64_t *sequence, size_t length) {
    struct world *world = (struct world *)context;
    switch (question) {
    case ANSWER:
        if (++world->asked > world->allowed) return -1;
        if (world->counting) return length == 0 ? 0 : sequence[length - 1];
        return ones(sequence, length) % 3;
    case LENGTH: return ++world->drawn % 7;
    case SYMBOL: return ++world->drawn % 2;
    case SUM: REQUIRE(length == 2); return sequence[0] + sequence[1];
    case BEGIN: return world->drawn = 0;
    default: return -1;
    }
}

int main(void) {
    const int64_t alphabet[] = {0, 1}, symbols[] = {1, 0, 1, 1, 0, 1, 1, 1, 1}, ends[] = {0, 1, 4, 9};
    const int64_t thirds[] = {0, 1, 2, 1}, sums[] = {0, 1, 2, 4};
    struct ElisaAgentMachineRule rule = {1000, 20, 50};
    struct world world = {0, 0, 1000, 0};
    uintptr_t machine, runner;
    uintptr_t sizes[2];

    ANSWERS(0, elisa_agent_machines_question(&rule, alphabet, 2, symbols, 9, ends, 4, thirds, 4, (uintptr_t)ask, (uintptr_t)&world, &machine, 1));
    REQUIRE(elisa_agent_taught_sizes(machine, sizes, 2) == 0 && sizes[0] == 3 * 3 * 2 && sizes[1] == 3);
    int64_t moves[18], answers[3], states[6];
    ANSWERS(0, elisa_agent_taught_read(machine, moves, 18, answers, 3));
    ANSWERS(0, elisa_agent_runner_open(machine, 2, &runner, 1));
    const int64_t sequence[] = {1, 1, 0, 1, 1, 5};
    ANSWERS(0, elisa_agent_runner_run(runner, sequence, 6, states, 6));
    REQUIRE(answers[states[1]] == 2 && answers[states[3]] == 0 && answers[states[4]] == 1 && states[5] == -1);
    ANSWERS(MALFORMED, elisa_agent_runner_open(machine, 1, &runner, 1));
    elisa_agent_runner_close(runner);
    elisa_agent_taught_close(machine);

    /* Counting has no machine; what each symbol changes in the count has one of two states. */
    world = (struct world){0, 0, 1000, 1};
    ANSWERS(0, elisa_agent_machines_changes(&rule, alphabet, 2, symbols, 9, ends, 4, sums, 4, UNKNOWN, (uintptr_t)ask, (uintptr_t)&world, &machine, 1));
    REQUIRE(elisa_agent_taught_sizes(machine, sizes, 2) == 0 && sizes[1] == 2);
    elisa_agent_taught_close(machine);

    /* The sum of the last two symbols cannot be carried by the answers alone; whether a 1 was met can. */
    const int64_t met[] = {1, 2, 2, 2}, refused[] = {0}, refused_ends[] = {1}, refused_answers[] = {2};
    ANSWERS(NONE_FITS, elisa_agent_machines_compose(symbols, 9, ends, 4, met, 4, NULL, 0, NULL, 0, NULL, 0, 2, 100, &machine, 1));
    const int64_t some_ends[] = {1, 4, 9};
    ANSWERS(0, elisa_agent_machines_compose(symbols, 9, some_ends, 3, met + 1, 3, refused, 1, refused_ends, 1, refused_answers, 1, 2, 100, &machine, 1));
    elisa_agent_taught_close(machine);

    world = (struct world){0, 0, 2, 0};
    ANSWERS(STOPPED, elisa_agent_machines_question(&rule, alphabet, 2, symbols, 9, ends, 4, thirds, 4, (uintptr_t)ask, (uintptr_t)&world, &machine, 1));
    world = (struct world){0, 0, 1000, 0};
    rule.questions = 3;
    ANSWERS(NONE_FITS, elisa_agent_machines_question(&rule, alphabet, 2, symbols, 9, ends, 4, thirds, 4, (uintptr_t)ask, (uintptr_t)&world, &machine, 1));
    REQUIRE(world.asked == 3);
    ANSWERS(MALFORMED, elisa_agent_machines_question(&rule, alphabet, 2, symbols, 8, ends, 4, thirds, 4, (uintptr_t)ask, (uintptr_t)&world, &machine, 1));
    ANSWERS(SHAPE, elisa_agent_machines_question(&rule, alphabet, 2, symbols, 9, ends, 4, thirds, 4, 0, 0, &machine, 1));
    return 0;
}
