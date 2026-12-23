/* Learning which proposed ways are believed, and taking a peer's table, through elisa_agent_searches.h alone. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, MALFORMED = 200, WAYS = 4, CASES = 3 };

typedef struct {
    int64_t place, first, second, right;
} Case;

/* A case met with two numbers: ways 0 to 3 write the first, the sum, twice the first, and the sum and one. */
static void propose(const Case *met, int64_t *row) {
    const int64_t written[WAYS] = {met->first, met->first + met->second, 2 * met->first, met->first + met->second + 1};
    for (int way = 0; way < WAYS; way++) {
        row[3 * way] = way;
        row[3 * way + 1] = written[way];
        row[3 * way + 2] = 0;
    }
}

static uintptr_t opened(const double *trusts, size_t count) {
    ElisaAgentCreditRule rule = {.weight = 3, .rounds = 3, .chance = 1, .hold = 10};
    const int64_t wider[] = {3, 3}, ends[] = {1, 2, 2}; /* places 1 and 2 lie in 3 */
    const double first[WAYS] = {0.4, 0.1, 0.4, 0.1};
    uintptr_t learner;
    REQUIRE(elisa_agent_credit_open(&rule, trusts, count, &learner, 1) == 0);
    REQUIRE(elisa_agent_credit_places(learner, wider, 2, ends, 3) == 0);
    for (int way = 0; way < WAYS; way++) REQUIRE(elisa_agent_credit_way(learner, first[way], NULL, 0) == 0);
    return learner;
}

static int32_t learn(uintptr_t learner, const Case *cases, size_t count) {
    int64_t places[CASES], values[CASES], proposals[CASES * 3 * WAYS], ends[CASES];
    for (size_t at = 0; at < count; at++) {
        places[at] = cases[at].place;
        values[at] = cases[at].right;
        propose(&cases[at], proposals + at * 3 * WAYS);
        ends[at] = (int64_t)(at + 1) * 3 * WAYS;
    }
    return elisa_agent_credit_learn(learner, places, count, values, count, proposals, count * 3 * WAYS, ends, count);
}

static int64_t writes(uintptr_t learner, int64_t place, int64_t first, int64_t second) {
    const Case met = {place, first, second, 0};
    int64_t proposals[3 * WAYS], best;
    propose(&met, proposals);
    REQUIRE(elisa_agent_credit_write(learner, place, proposals, 3 * WAYS, &best, 1) == 0 && best >= 0);
    return proposals[3 * best + 1];
}

static double believed(uintptr_t learner, int64_t place, int64_t way) {
    double belief;
    REQUIRE(elisa_agent_credit_believed(learner, place, way, 0, &belief, 1) == 0);
    return belief;
}

/* Gives what one learner believes to another, which holds `held`, and tells how many places it left out. */
static size_t take(uintptr_t from, uintptr_t to, const Case *held, size_t count, int64_t *refused) {
    size_t sizes[2], left;
    int64_t places[32], ways[32], seen[8], values[CASES], proposals[CASES * 3 * WAYS], ends[CASES];
    double shares[32], counts[8];
    REQUIRE(elisa_agent_credit_sizes(from, 3, sizes, 2) == 0 && sizes[0] <= 32 && sizes[1] <= 8);
    REQUIRE(elisa_agent_credit_table(from, 3, places, sizes[0], ways, sizes[0], shares, sizes[0], seen, sizes[1], counts, sizes[1]) == 0);
    for (size_t at = 0; at < count; at++) {
        values[at] = held[at].right;
        propose(&held[at], proposals + at * 3 * WAYS);
        ends[at] = (int64_t)(at + 1) * 3 * WAYS;
    }
    REQUIRE(elisa_agent_credit_take(to, seen, sizes[1], counts, sizes[1], places, sizes[0], ways, sizes[0], shares, sizes[0], values, count,
                                    proposals, count * 3 * WAYS, ends, count, refused, sizes[1], &left, 1) == 0);
    return left;
}

static void learning(void) {
    const Case cases[] = {{1, 2, 2, 4}, {1, 3, 3, 6}, {1, 1, 4, 5}}, wrong = {1, 1, 1, 99};
    uintptr_t learner = opened(NULL, 0);
    REQUIRE(writes(learner, 1, 3, 5) == 6);
    REQUIRE(learn(learner, cases, 3) == 0);
    REQUIRE(writes(learner, 1, 3, 5) == 8 && writes(learner, 2, 3, 5) == 8);
    REQUIRE(believed(learner, 1, 1) > believed(learner, 1, 2) && believed(learner, 1, 1) > believed(learner, 2, 1));
    REQUIRE(learn(learner, &wrong, 1) == 0);
    size_t sizes[2];
    REQUIRE(elisa_agent_credit_sizes(learner, 1, sizes, 2) == 0 && sizes[0] % 3 == 0 && sizes[1] == 3);
    int64_t places[32], ways[32], seen[3];
    double shares[32], counts[3], total = 0;
    REQUIRE(elisa_agent_credit_table(learner, 1, places, sizes[0], ways, sizes[0], shares, sizes[0], seen, 3, counts, 3) == 0);
    for (size_t row = 0; row < sizes[0]; row++) total += shares[row];
    REQUIRE(fabs(total - 9) < 1e-9 && counts[0] == 3 && counts[1] == 3 && counts[2] == 3); /* one unit a case at each place */
    REQUIRE(elisa_agent_credit_sizes(learner, 2, sizes, 2) == 0 && sizes[0] == 0 && sizes[1] == 0);
    elisa_agent_credit_close(learner);
}

static void taking(void) {
    const Case taught[] = {{1, 1, 4, 5}, {1, 2, 7, 9}, {1, 3, 9, 12}}, held[] = {{1, 3, 3, 6}}, other[] = {{1, 1, 4, 6}, {1, 2, 7, 10}};
    const double trusts[] = {3, 0.1, 100};
    for (size_t count = 0; count <= 3; count += 3) {
        uintptr_t teacher = opened(trusts, count), pupil = opened(trusts, count), wrong = opened(trusts, count);
        int64_t refused[8];
        REQUIRE(learn(teacher, taught, 3) == 0 && learn(pupil, held, 1) == 0 && learn(wrong, other, 2) == 0);
        REQUIRE(writes(pupil, 2, 2, 5) == 4 && writes(pupil, 1, 3, 3) == 6);
        REQUIRE(take(wrong, pupil, held, 1, refused) > 0 && writes(pupil, 1, 3, 3) == 6);
        REQUIRE(take(teacher, pupil, held, 1, refused) == 0 && writes(pupil, 2, 2, 5) == 7);
        elisa_agent_credit_close(teacher);
        elisa_agent_credit_close(pupil);
        elisa_agent_credit_close(wrong);
    }
}

static void refusals(void) {
    const int64_t unknown[] = {9, 1, 0}, odd[] = {0, 1}, loops[] = {7}, end[] = {1};
    ElisaAgentCreditRule rule = {.weight = 0, .rounds = 3, .chance = 1, .hold = 10};
    uintptr_t learner;
    int64_t best;
    double belief;
    ANSWERS(MALFORMED, elisa_agent_credit_open(&rule, NULL, 0, &learner, 1));
    learner = opened(NULL, 0);
    ANSWERS(MALFORMED, elisa_agent_credit_write(learner, 1, unknown, 3, &best, 1));
    ANSWERS(MALFORMED, elisa_agent_credit_write(learner, 1, odd, 2, &best, 1));
    REQUIRE(elisa_agent_credit_write(learner, 1, NULL, 0, &best, 1) == 0 && best == -1);
    ANSWERS(MALFORMED, elisa_agent_credit_places(learner, loops, 1, end, 1));
    ANSWERS(MALFORMED, elisa_agent_credit_part(learner, 0, 0.5));
    ANSWERS(MALFORMED, elisa_agent_credit_believed(learner, 4, 0, 0, &belief, 1));
    ANSWERS(SHAPE, elisa_agent_credit_write(learner, 1, unknown, 3, &best, 0));
    elisa_agent_credit_close(learner);
    rule.weight = 3;
    rule.parted = 1;
    const int64_t parts[] = {0, 1};
    REQUIRE(elisa_agent_credit_open(&rule, NULL, 0, &learner, 1) == 0);
    REQUIRE(elisa_agent_credit_part(learner, 0, 0.5) == 0 && elisa_agent_credit_part(learner, 1, 0.25) == 0);
    REQUIRE(elisa_agent_credit_way(learner, 0, parts, 2) == 0);
    REQUIRE(elisa_agent_credit_believed(learner, 0, 0, 0, &belief, 1) == 0 && belief == 0.125);
    elisa_agent_credit_close(learner);
}

/* Of nine inputs, each of one of three letters and one of three digits, that with letter 0 and digit 0 was met. */
static void unmet(void) {
    int64_t readings[18], ends[9], chosen[6];
    const int64_t things[] = {0, 0, 0, 1, 1, 1}, met[] = {0, 3}, unknown[] = {6};
    size_t count;
    for (int input = 0; input < 9; input++) {
        readings[2 * input] = input / 3;
        readings[2 * input + 1] = 3 + input % 3;
        ends[input] = 2 * (input + 1);
    }
    REQUIRE(elisa_agent_credit_unmet(readings, 18, ends, 9, NULL, 0, 6, met, 2, chosen, 6, &count, 1) == 0);
    REQUIRE(count == 2 && chosen[0] == 4 && chosen[1] == 8);
    REQUIRE(elisa_agent_credit_unmet(readings, 18, ends, 9, things, 6, 6, met, 2, chosen, 6, &count, 1) == 0);
    REQUIRE(count == 4 && chosen[0] == 1 && chosen[1] == 2 && chosen[2] == 3 && chosen[3] == 6);
    REQUIRE(elisa_agent_credit_unmet(readings, 18, ends, 9, things, 6, 6, met, 2, chosen, 3, &count, 1) == 0 && count == 3);
    ANSWERS(MALFORMED, elisa_agent_credit_unmet(readings, 18, ends, 9, NULL, 0, 6, unknown, 1, chosen, 6, &count, 1));
    ANSWERS(MALFORMED, elisa_agent_credit_unmet(readings, 18, ends, 9, NULL, 0, 5, met, 2, chosen, 6, &count, 1));
    ANSWERS(MALFORMED, elisa_agent_credit_unmet(readings, 17, ends, 9, NULL, 0, 6, met, 2, chosen, 6, &count, 1));
}

int main(void) {
    learning();
    unmet();
    taking();
    refusals();
    return 0;
}
