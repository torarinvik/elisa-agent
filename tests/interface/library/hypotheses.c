/* Keeping hypotheses and weighing tests of them, through elisa_agent_discovery.h alone. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, TESTS = 4 };

int main(void) {
    uintptr_t book;
    ANSWERS(0, elisa_agent_hypotheses_open(&book, 1));
    int64_t tests[TESTS + 1] = {0, 1, 2, 3, -1}, rule, kept, place, count, outcomes[4], behind[4];
    double gains[TESTS + 1];
    /* Test 2 tells the first two rules from the last two, test 1 the first from the others, and test 3 none apart. */
    int64_t rules[4][TESTS] = {{0, 1, 1, 0}, {0, 0, 1, 0}, {1, 0, 0, 0}, {1, 0, 0, 0}};
    for (int64_t at = 0; at < 4; at++) {
        ANSWERS(0, elisa_agent_hypotheses_propose(book, tests, TESTS, rules[at], TESTS, &rule, 1));
        REQUIRE(rule == at);
    }
    ANSWERS(0, elisa_agent_hypotheses_next(book, tests + 1, TESTS, &place, 1));
    REQUIRE(place == 1);
    ANSWERS(0, elisa_agent_hypotheses_gains(book, 0, tests, TESTS + 1, gains, TESTS + 1));
    REQUIRE(gains[0] == .5 && gains[1] == .25 && gains[2] == .5 && gains[3] < 0 && gains[4] < 0);
    ANSWERS(SMALL, elisa_agent_hypotheses_foretell(book, 1, outcomes, 1, behind, 4, &count, 1));
    ANSWERS(0, elisa_agent_hypotheses_foretell(book, 1, outcomes, 4, behind, 4, &count, 1));
    REQUIRE(count == 2 && outcomes[0] == 1 && behind[0] == 1 && outcomes[1] == 0 && behind[1] == 3);
    ANSWERS(0, elisa_agent_hypotheses_refuse(book, 2));
    ANSWERS(0, elisa_agent_hypotheses_show(book, 1, 0, &kept, 1));
    REQUIRE(kept == 0);
    ANSWERS(0, elisa_agent_hypotheses_show(book, 1, 1, &kept, 1));
    REQUIRE(kept == 0);
    ANSWERS(0, elisa_agent_hypotheses_refuting(book, 0, &place, 1));
    REQUIRE(place == 1);
    ANSWERS(0, elisa_agent_hypotheses_refuting(book, 1, &place, 1));
    REQUIRE(place == -1);
    ANSWERS(0, elisa_agent_hypotheses_gains(book, 0, tests, TESTS, gains, TESTS));
    REQUIRE(gains[1] < 0 && gains[2] < 0 && fabs(gains[0] - 1. / 3) < 1e-15);
    int64_t twice[2] = {1, 1};
    ANSWERS(MALFORMED, elisa_agent_hypotheses_propose(book, twice, 2, rules[0], 2, &rule, 1));
    ANSWERS(MALFORMED, elisa_agent_hypotheses_show(book, -1, 1, &kept, 1));
    ANSWERS(MALFORMED, elisa_agent_hypotheses_refuting(book, 4, &place, 1));
    ANSWERS(SHAPE, elisa_agent_hypotheses_gains(book, 0, tests, TESTS, gains, 1));
    ANSWERS(SHAPE, elisa_agent_hypotheses_show(0, 1, 1, &kept, 1));
    elisa_agent_hypotheses_close(book);
    return 0;
}
