/* Learning answers by their parts and passing these between learners, through elisa_agent_searches.h alone.
 *
 * What is met is a pair of numbers below 3, numbered 3 * first + second. The answer has the first number at place 0 and 9
 * less the second at place 1. A rule asks for neither number or for one of them. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202, LEARNERS = 3, RULES = 6, MET = 9, PLACES = 2 };
enum { FIT, ASKED, RIGHT, AGREE, TAKE, BIND, MET_IN };

/* `reads` is 0 for no number, 1 for the first and 2 for the second. Rules of whole answers ask both. */
struct rule { int reads; int64_t says[3], usual; };
struct world {
    struct rule rules[LEARNERS][RULES], kept[2];
    int fitted, stops;
};

/* A case is a place and what was met: 2 * met + place. */
static int64_t value_of(int64_t case_number) {
    int64_t met = case_number / 2;
    return case_number % 2 == 0 ? met / 3 : 9 - met % 3;
}

static int64_t read_by(int reads, int64_t met) {
    return reads == 0 ? 0 : reads == 1 ? met / 3 : met % 3;
}

static int64_t said(const struct rule *rule, int64_t met) {
    int64_t answer = rule->says[read_by(rule->reads, met)];
    return answer >= 0 ? answer : rule->usual;
}

/* The rule that asks least and is right on all cases. */
static struct rule fitted(const int64_t *cases, size_t count) {
    for (int reads = 0; reads < 3; reads++) {
        struct rule rule = {reads, {-1, -1, -1}, value_of(cases[0])};
        size_t right = 0;
        for (size_t at = 0; at < count; at++) {
            int64_t *place = &rule.says[read_by(reads, cases[at] / 2)];
            *place = *place < 0 ? value_of(cases[at]) : *place;
            right += *place == value_of(cases[at]);
        }
        if (right == count) return rule;
    }
    REQUIRE(0);
    return (struct rule){0, {0, 0, 0}, 0};
}

static int64_t ask(uintptr_t context, int64_t question, int64_t learner, int64_t rule, int64_t other, const int64_t *cases,
                   size_t count) {
    struct world *world = (struct world *)context;
    struct rule *held = &world->rules[learner][rule];
    if (world->stops) return -1;
    switch (question) {
    case FIT:
        REQUIRE(rule == (other < 0 ? 0 : 2 + 2 * other));
        world->fitted += other >= 0;
        if (other >= 0) *held = fitted(cases, count);
        return 0;
    case ASKED: return rule == 0 ? 2 : held->reads != 0;
    case RIGHT: return said(held, cases[0] / 2) == value_of(cases[0]);
    case AGREE: return value_of(other) == value_of(cases[0]);
    case TAKE: *held = world->rules[other][cases[0]]; return 0;
    case BIND: *held = world->kept[cases[0]]; return 0;
    case MET_IN: return cases[0] / 2;
    default: return -1;
    }
}

static void learn(struct world *world, uintptr_t learner, uintptr_t kept, const int64_t *met, size_t count) {
    int64_t places[2 * MET], cases[2 * MET];
    for (size_t at = 0; at < 2 * count; at++) {
        places[at] = (int64_t)(at % 2);
        cases[at] = 2 * met[at / 2] + places[at];
    }
    ANSWERS(0, elisa_agent_parts_learn(learner, kept, (int64_t)count, places, 2 * count, cases, 2 * count, (uintptr_t)ask,
                                       (uintptr_t)world));
}

/* For how many of all inputs a learner's parts give the right answer. */
static int right_answers(const struct world *world, int64_t name, uintptr_t learner) {
    int right = 0;
    for (int64_t met = 0; met < MET; met++) {
        int64_t rows[3 * PLACES];
        size_t counts[2];
        ANSWERS(0, elisa_agent_parts_used(learner, met, rows, 3 * PLACES, counts, 2));
        REQUIRE(counts[1] == 1);
        size_t good = 0;
        for (size_t at = 0; at < counts[0]; at += 3) {
            int64_t wanted = value_of(2 * met + rows[at]);
            good += rows[at + 1] < 0 ? value_of(rows[at + 2]) == wanted : said(&world->rules[name][rows[at + 1]], met) == wanted;
        }
        right += good == PLACES;
    }
    return right;
}

int main(void) {
    static struct world world;
    uintptr_t learners[LEARNERS], kept;
    for (int64_t name = 0; name < LEARNERS; name++) REQUIRE(elisa_agent_parts_open(name, PLACES, &learners[name], 1) == 0);
    REQUIRE(elisa_agent_kept_open(&kept, 1) == 0);

    /* One met every first number and the other every second one: neither knows more than it met until they exchange. */
    learn(&world, learners[0], 0, (const int64_t[]){0, 3, 6}, 3);
    learn(&world, learners[1], 0, (const int64_t[]){0, 1, 2}, 3);
    REQUIRE(right_answers(&world, 0, learners[0]) == 3 && right_answers(&world, 1, learners[1]) == 3);
    int64_t counts[2];
    struct ElisaAgentExchangeRule rule = {2, -1, 1, 0};
    ANSWERS(0, elisa_agent_parts_exchange(learners, 2, NULL, 0, &rule, (uintptr_t)ask, (uintptr_t)&world, counts, 2));
    REQUIRE(counts[0] >= 4 && counts[1] >= 2 && counts[1] <= 12);
    REQUIRE(right_answers(&world, 0, learners[0]) == MET && right_answers(&world, 1, learners[1]) == MET);
    double share;
    REQUIRE(elisa_agent_parts_believed(learners[0], 1, &share, 1) == 0 && share == 3.0 / 4);
    REQUIRE(elisa_agent_parts_believed(learners[0], 7, &share, 1) == 0 && share == 0.5);

    /* A part wrong on a held case is refused; a right one is taken, and a later case that contradicts it stands over it. */
    learn(&world, learners[2], 0, (const int64_t[]){0}, 1);
    world.rules[2][1] = (struct rule){0, {2, 0, 0}, 2};
    int64_t wrong[1];
    struct ElisaAgentOfferedPart part = {2, 1, 9, 0, 1};
    ANSWERS(0, elisa_agent_parts_offer(learners[2], 0, &part, (uintptr_t)ask, (uintptr_t)&world, wrong, 1, counts, 2));
    REQUIRE(counts[0] == 0 && counts[1] == 1 && wrong[0] == 0);
    world.rules[2][1] = (struct rule){1, {0, 1, 1}, 1};
    part.asked = 1;
    ANSWERS(0, elisa_agent_parts_offer(learners[2], 0, &part, (uintptr_t)ask, (uintptr_t)&world, wrong, 1, counts, 2));
    REQUIRE(counts[0] == 1 && counts[1] == 0);
    learn(&world, learners[2], 0, (const int64_t[]){6}, 1);
    int64_t rows[3 * PLACES];
    size_t used[2];
    ANSWERS(0, elisa_agent_parts_used(learners[2], 6, rows, 3 * PLACES, used, 2));
    REQUIRE(used[0] == 6 && used[1] == 1 && rows[0] == 0 && rows[1] == -1 && rows[2] == 12 && rows[3] == 1 && rows[4] == 4);
    ANSWERS(0, elisa_agent_parts_used(learners[2], 7, rows, 3 * PLACES, used, 2));
    REQUIRE(rows[1] == 3 && rows[2] == -1);
    ANSWERS(SMALL, elisa_agent_parts_used(learners[2], 7, rows, 3, used, 2));

    /* Of two kept rules the one that is right at a place serves there, and none is fitted. */
    world.kept[0] = (struct rule){1, {0, 1, 2}, 0};
    world.kept[1] = (struct rule){2, {9, 8, 7}, 9};
    ANSWERS(0, elisa_agent_kept_keep(kept, 0, 1));
    ANSWERS(0, elisa_agent_kept_keep(kept, 1, 1));
    ANSWERS(MALFORMED, elisa_agent_kept_keep(kept, 3, 1));
    uintptr_t fresh;
    ANSWERS(0, elisa_agent_parts_open(0, PLACES, &fresh, 1));
    world.fitted = 0;
    learn(&world, fresh, kept, (const int64_t[]){5}, 1);
    REQUIRE(world.fitted == 0 && right_answers(&world, 0, fresh) == MET);

    /* A case sent back is held from then on, and once. */
    ANSWERS(0, elisa_agent_parts_challenge(fresh, 0, 0, (const int64_t[]){0, 10}, 2, (uintptr_t)ask, (uintptr_t)&world));
    REQUIRE(world.fitted == 2 && world.rules[0][2].reads == 1 && world.rules[0][4].reads == 0);

    ANSWERS(MALFORMED, elisa_agent_parts_challenge(fresh, 0, 2, NULL, 0, (uintptr_t)ask, (uintptr_t)&world));
    ANSWERS(SHAPE, elisa_agent_parts_learn(fresh, 0, 0, NULL, 0, NULL, 0, 0, 0));
    world.stops = 1;
    ANSWERS(STOPPED, elisa_agent_parts_exchange(learners, 2, NULL, 0, &rule, (uintptr_t)ask, (uintptr_t)&world, counts, 2));
    elisa_agent_parts_close(fresh);
    for (int name = 0; name < LEARNERS; name++) elisa_agent_parts_close(learners[name]);
    elisa_agent_kept_close(kept);
    return 0;
}
