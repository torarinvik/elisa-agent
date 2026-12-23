/* Keeping hypotheses and weighing tests of them, through elisa_agent_discovery.h alone. */
#include <math.h>
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_discovery.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202, TESTS = 4 };

#define BYTES(text) (const uint8_t *)(text), sizeof(text) - 1

static void entries(void) {
    const char shown[] = "{\"kind\":\"shown\",\"outcome\":[2],\"test\":\"a\"}";
    const char rule[] = "{\"kind\":\"proposed\",\"name\":\"one\",\"rule\":[[7,\"yes\"],[null,8]]}";
    uint8_t entry[128];
    int64_t size, parts, spans[10], ends[4] = {1, 6, 10, 11};
    ANSWERS(SMALL, elisa_agent_hypotheses_shown_entry(BYTES("\"a\""), BYTES("[2]"), entry, 5, &size, 1));
    REQUIRE(size == sizeof shown - 1);
    ANSWERS(0, elisa_agent_hypotheses_shown_entry(BYTES("\"a\""), BYTES("[2]"), entry, sizeof entry, &size, 1));
    REQUIRE(!memcmp(entry, shown, sizeof shown - 1));
    ANSWERS(MALFORMED, elisa_agent_hypotheses_shown_entry(BYTES("a"), BYTES("[2]"), entry, sizeof entry, &size, 1));
#define PROPOSED(COUNT) elisa_agent_hypotheses_proposed_entry(BYTES("\"one\""), BYTES("7\"yes\"null8"), ends, COUNT, entry, sizeof entry, &size, 1)
    ANSWERS(0, PROPOSED(4));
    REQUIRE(size == sizeof rule - 1 && !memcmp(entry, rule, sizeof rule - 1));
    ANSWERS(MALFORMED, PROPOSED(3));
    ANSWERS(SMALL, elisa_agent_hypotheses_entry_read(BYTES(rule), spans, 9, &parts, 1));
    ANSWERS(0, elisa_agent_hypotheses_entry_read(BYTES(rule), spans, 10, &parts, 1));
    REQUIRE(parts == 5 && !memcmp(rule + spans[0], "\"one\"", 5) && spans[1] - spans[0] == 5);
    REQUIRE(!memcmp(rule + spans[4], "\"yes\"", 5) && spans[5] - spans[4] == 5 && rule[spans[8]] == '8');
    ANSWERS(0, elisa_agent_hypotheses_entry_read(BYTES(shown), spans, 10, &parts, 1));
    REQUIRE(parts == 2 && !memcmp(shown + spans[0], "\"a\"", 3) && !memcmp(shown + spans[2], "[2]", 3));
    ANSWERS(MALFORMED, elisa_agent_hypotheses_entry_read(BYTES("{\"kind\":\"other\"}"), spans, 10, &parts, 1));
}

/* A test costs a tenth, and test 0 does harm. */
static int64_t terms(uintptr_t context, int64_t test, double *cost, double *risk, double *harm) {
    int64_t *asked = (int64_t *)context;
    if (++*asked > 10) return -1;
    *cost = .1;
    *risk = test == 0 ? .5 : 0;
    *harm = test == 0 ? .25 : 0;
    return 0;
}

static void chosen(uintptr_t book, const int64_t *tests) {
    int64_t asked = 0, place;
#define CHOOSE(LIMIT) elisa_agent_hypotheses_choose(book, 0, tests, TESTS, .5, 1, LIMIT, (uintptr_t)terms, (uintptr_t)&asked, &place, 1)
    ANSWERS(0, CHOOSE(1));
    REQUIRE(place == 2 && asked == 3);
    ANSWERS(SHAPE, elisa_agent_hypotheses_choose(book, 0, tests, TESTS, .5, 1, 1, 0, 0, &place, 1));
    asked = 9;
    ANSWERS(STOPPED, CHOOSE(1));
}

/* Values are told apart by what they are written as. */
static void written(void) {
    const char *outcomes[] = {"1", "1.0", "true"};
    uintptr_t book, values;
    int64_t number, rule;
    ANSWERS(0, elisa_agent_hypotheses_open(&book, 1));
    ANSWERS(0, elisa_agent_hypotheses_values_open(&values, 1));
    for (int64_t at = 0; at < 6; at++) {
        const char *text = outcomes[at % 3];
        ANSWERS(0, elisa_agent_hypotheses_value_number(values, 1, (const uint8_t *)text, strlen(text), &number, 1));
        REQUIRE(number == at % 3);
    }
    ANSWERS(MALFORMED, elisa_agent_hypotheses_value_number(values, 1, BYTES("1.00"), &number, 1));
#define TAKE(text) elisa_agent_hypotheses_take(book, values, BYTES(text), &rule, 1)
    ANSWERS(0, TAKE("{\"kind\":\"proposed\",\"name\":\"one\",\"rule\":[[\"a\",1]]}"));
    REQUIRE(rule == 0);
    ANSWERS(0, TAKE("{\"kind\":\"proposed\",\"name\":\"two\",\"rule\":[[\"a\",true]]}"));
    REQUIRE(rule == 1);
    ANSWERS(227, TAKE("{\"kind\":\"proposed\",\"name\":\"one\",\"rule\":[[\"a\",1.0]]}"));
    ANSWERS(0, TAKE("{\"kind\":\"shown\",\"outcome\":1,\"test\":\"a\"}"));
    REQUIRE(rule == -1);
    ANSWERS(0, elisa_agent_hypotheses_refuting(book, 0, &number, 1));
    REQUIRE(number == -1);
    ANSWERS(0, elisa_agent_hypotheses_refuting(book, 1, &number, 1));
    REQUIRE(number == 0);
    ANSWERS(227, TAKE("{\"kind\":\"shown\",\"outcome\":true,\"test\":\"a\"}"));
    ANSWERS(MALFORMED, TAKE("{}"));
    elisa_agent_hypotheses_values_close(values);
    elisa_agent_hypotheses_close(book);
}

int main(void) {
    entries();
    written();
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
    chosen(book, tests);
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
