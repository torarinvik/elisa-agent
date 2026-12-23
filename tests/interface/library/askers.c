/* Has inquiries ask while they are unsure, learn what asking is worth and learn whom to believe. */
#include <math.h>

#include "elisa_agent.h"
#include "elisa_agent_choosing.h"
#include "require.h"

enum { SHAPE = 20, OUTSIDE = 45, WORDS = 46, BANDS = 10, INQUIRIES = 400, MOST = 3, CHARGE = 0, LIMIT = 2 };

static double chance(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return (double)(*state >> 11) / 9007199254740992.0;
}

/* How likely the second of two answers is after readings that are each right 7 times in 10. */
static void hold(double *chances, int ones, int count) {
    double odds = pow(0.7 / 0.3, 2 * ones - count);
    chances[1] = odds / (1 + odds);
    chances[0] = 1 - chances[1];
}

/* An asking that is charged little is learned to be worth making, and one that is charged much is not. */
static double asked(double charge, double *over) {
    const int64_t open[1] = {0};
    uintptr_t book, rules, worths, unsure;
    uint64_t state = 3;
    double promise[5] = {0}, late = 0;
    ANSWERS(0, elisa_agent_askings_open(BANDS, &book, 1));
    ANSWERS(0, elisa_agent_askings_rules_open(charge, 10, 5, 0.02, -1, &rules, 1));
    ANSWERS(0, elisa_agent_askings_value(rules, book, 1, 8, 1000, &worths, 1));
    for (int number = 0; number < INQUIRIES; number++) {
        int truth = chance(&state) < 0.5, ones = truth == (chance(&state) < 0.7), count = 1;
        int64_t choice = -1, served = -1;
        ANSWERS(0, elisa_agent_askings_begin(rules));
        ANSWERS(0, elisa_agent_unsure_open(0, 1, &unsure, 1));
        for (;;) {
            double chances[2], shown[2], worth;
            hold(chances, ones, count);
            if (served >= 0)
                ANSWERS(0, elisa_agent_unsure_arrive(unsure, rules, book, count - 1, 0, count, chances, 2));
            if (elisa_agent_askings_due(rules, book)) {
                elisa_agent_askings_worths_close(worths);
                ANSWERS(0, elisa_agent_askings_value(rules, book, 1, 8, 1000, &worths, 1));
            }
            ANSWERS(0, elisa_agent_unsure_decide(unsure, rules, worths, book, promise, 5, count, open, count < MOST, -1, served, chances, 2,
                                                 chances, 2, shown, 2, &choice, 1, &worth, 1));
            if (choice < 0 || worth <= fmax(shown[0], shown[1]))
                break;
            late += number >= INQUIRIES / 2;
            ones += truth == (chance(&state) < 0.7);
            count++;
            served = 0;
        }
        elisa_agent_unsure_close(unsure);
    }
    double times;
    ANSWERS(0, elisa_agent_askings_seen(book, 1, 0, 0.7, &times, 1));
    REQUIRE(times >= 10);
    ANSWERS(OUTSIDE, elisa_agent_askings_seen(book, 1, 0, 1.5, &times, 1));
    *over = promise[0] > 0 ? promise[1] / promise[0] : 0;
    elisa_agent_askings_worths_close(worths);
    elisa_agent_askings_rules_close(rules);
    elisa_agent_askings_close(book);
    return late / (INQUIRIES - INQUIRIES / 2);
}

/* The price of an asking rises while it is made more often than its limit allows. */
static void limited(void) {
    uintptr_t book, rules, worths, unsure;
    ANSWERS(0, elisa_agent_askings_open(BANDS, &book, 1));
    ANSWERS(0, elisa_agent_askings_rules_open(NAN, 0, 1, 0.5, -1, &rules, 1));
    ANSWERS(0, elisa_agent_askings_note(book, 0, 0, 1, 0.65, 0.95));
    ANSWERS(OUTSIDE, elisa_agent_askings_value(rules, book, 1, 8, 1000, &worths, 1));
    ANSWERS(0, elisa_agent_askings_rules_set(rules, 0, CHARGE, 0.1));
    ANSWERS(0, elisa_agent_askings_rules_set(rules, 0, LIMIT, 0.25));
    ANSWERS(OUTSIDE, elisa_agent_askings_rules_set(rules, 0, CHARGE, 1.5));
    ANSWERS(0, elisa_agent_askings_value(rules, book, 1, 8, 1000, &worths, 1));
    int64_t open[1] = {0}, choice;
    double had[3];
    ANSWERS(0, elisa_agent_askings_offer(worths, book, 0, 0.65, 0.65, open, 1, &choice, 1, had, 3));
    REQUIRE(choice == 0 && fabs(had[0] - 0.9 * 0.95) < 1e-12 && had[1] == 0.65 && had[2] == had[0]);
    ANSWERS(0, elisa_agent_askings_begin(rules));
    ANSWERS(0, elisa_agent_unsure_open(0, 1, &unsure, 1));
    ANSWERS(0, elisa_agent_unsure_end(unsure, rules, book, 0, 0, 1, 0.5));
    ANSWERS(0, elisa_agent_unsure_judge(unsure, book, 0, 1));
    ANSWERS(0, elisa_agent_askings_begin(rules));
    REQUIRE(elisa_agent_askings_price(rules, 0) == 0.375);
    ANSWERS(0, elisa_agent_askings_visited(book, 0, 0.65, had, 1));
    REQUIRE(had[0] == 1);
    ANSWERS(0, elisa_agent_askings_judge(book, 0, 0.65, 1));
    elisa_agent_unsure_close(unsure);
    elisa_agent_askings_worths_close(worths);
    elisa_agent_askings_rules_close(rules);
    elisa_agent_askings_close(book);
}

/* A source that is right nine times in ten comes to be believed, and one that says anything does not. */
static void believed(void) {
    const int64_t sources[2] = {1, 2};
    uintptr_t trust, unsure;
    uint64_t state = 7;
    double chances[2];
    ANSWERS(0, elisa_agent_trust_open(0, 0.95, 0, 1, 50, 0, 1, &trust, 1));
    REQUIRE(elisa_agent_trust_toss(trust) == 0);
    for (int name = 0; name < 400; name++) {
        int right = chance(&state) < 0.5, first = chance(&state) < 0.9 ? right : 1 - right, second = chance(&state) < 0.5;
        const double words[4] = {first == 0, first == 1, second == 0, second == 1};
        ANSWERS(0, elisa_agent_trust_note(trust, sources, 2, words, 4, 2, right));
    }
    REQUIRE(elisa_agent_trust_weight(trust, 1) > 1.5 && fabs(elisa_agent_trust_weight(trust, 2)) < 0.5);
    ANSWERS(0, elisa_agent_unsure_open(0, 1, &unsure, 1));
    ANSWERS(0, elisa_agent_unsure_hear(unsure, trust, sources, 1, (const double[]){1, 0}, 2, 0, chances, 2));
    REQUIRE(chances[0] > 0.8 && fabs(chances[0] + chances[1] - 1) < 1e-12);
    ANSWERS(SHAPE, elisa_agent_unsure_hear(unsure, trust, sources, 1, (const double[]){1, 0, 0}, 3, 0, chances, 2));
    elisa_agent_unsure_close(unsure);
    elisa_agent_trust_close(trust);
}

int main(void) {
    double over;
    REQUIRE(asked(0.01, &over) > 0.5 && fabs(over) < 0.1);
    REQUIRE(asked(0.5, &over) < 0.1);
    limited();
    believed();
    return 0;
}
