/* Budgets shared among attempts, behaviour classes and ranked learners through elisa_agent_searches.h alone. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { MALFORMED = 200, STOPPED = 202, UNLIKELY = 207, SHAPE = 20 };

typedef struct {
    int64_t cost, dies; /* it reaches its goal at a cost, or stops for good; 0 for never */
} Attempt;

static int64_t used(const Attempt *attempt, int64_t limit, uint32_t *finished) {
    *finished = attempt->cost && limit >= attempt->cost;
    if (*finished) return attempt->cost;
    return attempt->dies && limit > attempt->dies ? attempt->dies : limit;
}

/* Lets attempts go on until nothing more may be done, and gives what they spent in all. */
static int64_t run(uintptr_t attempts, const Attempt *all, size_t count, uint32_t *finished) {
    int64_t attempt, limit, spent[8], total = 0;
    while (elisa_agent_attempts_next(attempts, &attempt, 1, &limit, 1) == 0 && attempt >= 0) {
        uint32_t done;
        const int64_t spends = used(&all[attempt], limit, &done);
        REQUIRE(elisa_agent_attempts_report(attempts, spends, done) == 0);
        if (done) finished[attempt] = 1;
    }
    REQUIRE(elisa_agent_attempts_spent(attempts, spent, count) == 0);
    for (size_t place = 0; place < count; place++) total += spent[place];
    return total;
}

static void attempts(void) {
    const Attempt all[] = {{3, 0}, {40, 0}, {0, 0}}, joined[] = {{0, 3}, {30, 0}};
    uint32_t finished[3] = {0};
    uintptr_t handle;
    REQUIRE(elisa_agent_attempts_open(3, 3 + 8 + 8, 1, &handle, 1) == 0);
    REQUIRE(run(handle, all, 3, finished) == 19 && finished[0] && !finished[1] && !finished[2]);
    ANSWERS(SHAPE, elisa_agent_attempts_allow(handle, 100));
    elisa_agent_attempts_close(handle);
    REQUIRE(elisa_agent_attempts_open(3, 3 + 40 + 64, 1, &handle, 1) == 0);
    REQUIRE(run(handle, all, 3, finished) == 107 && finished[1]);
    elisa_agent_attempts_close(handle);

    memset(finished, 0, sizeof finished);
    REQUIRE(elisa_agent_attempts_open(2, 0, 0, &handle, 1) == 0);
    REQUIRE(elisa_agent_attempts_allow(handle, 8) == 0 && run(handle, joined, 2, finished) == 8 && !finished[1]);
    REQUIRE(elisa_agent_attempts_allow(handle, 64) == 0 && run(handle, joined, 2, finished) == 33 && finished[1]);
    int64_t attempt, limit;
    REQUIRE(elisa_agent_attempts_allow(handle, 90) == 0);
    REQUIRE(elisa_agent_attempts_next(handle, &attempt, 1, &limit, 1) == 0 && attempt == 1 && limit == 87);
    ANSWERS(UNLIKELY, elisa_agent_attempts_report(handle, 88, 0));
    ANSWERS(UNLIKELY, elisa_agent_attempts_report(handle, 29, 0));
    REQUIRE(elisa_agent_attempts_report(handle, 87, 0) == 0);
    ANSWERS(UNLIKELY, elisa_agent_attempts_report(handle, 87, 0)); /* nobody was asked */
    elisa_agent_attempts_close(handle);
    ANSWERS(MALFORMED, elisa_agent_attempts_open(-1, 5, 1, &handle, 1));
    ANSWERS(MALFORMED, elisa_agent_attempts_open(1, -5, 1, &handle, 1));
}

static void behaviours(void) {
    const int64_t rows[][3] = {{0, 0, 0}, {0, 1, 0}, {0, 0, 0}, {1, 1, 0}};
    const uint32_t expected[] = {1, 1, 0, 1};
    uintptr_t handle;
    REQUIRE(elisa_agent_behaviours_open(3, &handle, 1) == 0);
    for (int row = 0; row < 4; row++) {
        uint32_t fresh;
        REQUIRE(elisa_agent_behaviours_add(handle, rows[row], 3, &fresh, 1) == 0 && fresh == expected[row]);
        ANSWERS(MALFORMED, elisa_agent_behaviours_add(handle, rows[row], 2, &fresh, 1));
    }
    elisa_agent_behaviours_close(handle);
    ANSWERS(MALFORMED, elisa_agent_behaviours_open(0, &handle, 1));
    const int64_t goals[] = {1, 4};
    int64_t shares[2];
    REQUIRE(elisa_agent_subjects_shares(goals, 2, 300, shares, 2) == 0 && shares[0] == 100 && shares[1] == 200);
    ANSWERS(MALFORMED, elisa_agent_subjects_shares(goals, 2, 0, shares, 2));
}

/* Hypothesis h multiplies by h + 1, and the label is twice the case plus one, which is what the item stands for. */
static int64_t multiplied(void *context, int64_t subject, int64_t item) {
    int64_t *calls = context;
    if (calls[1] && ++calls[0] == calls[1]) return -1;
    return (subject < 0 ? 2 : subject + 1) * (item + 1);
}

/* Learner 0 learns nothing, 1 is always wrong, 2 right on even cases and 3 on all. */
static int64_t scored(void *context, int64_t subject, int64_t item) {
    int64_t *calls = context;
    calls[0]++;
    if (item < 0) return subject != 0;
    REQUIRE(subject > 0 && item % 5 == 0);
    return subject == 3 || (subject == 2 && item % 2 == 0);
}

static void subjects(void) {
    int64_t calls[2] = {0}, found[3], scores[4], order[4];
    size_t count;
    REQUIRE(elisa_agent_subjects_narrow(5, 4, (uintptr_t)multiplied, (uintptr_t)calls, found, 3) == 0);
    REQUIRE(found[0] == 1 && found[1] == 1 && found[2] == 5);
    calls[1] = 4;
    ANSWERS(STOPPED, elisa_agent_subjects_narrow(5, 4, (uintptr_t)multiplied, (uintptr_t)calls, found, 3));
    REQUIRE(calls[0] == 4);
    REQUIRE(elisa_agent_subjects_narrow(0, 4, (uintptr_t)multiplied, (uintptr_t)(int64_t[2]){0}, found, 3) == 0);
    REQUIRE(found[0] == -1 && found[1] == 1 && found[2] == 0);
    calls[0] = calls[1] = 0;
    REQUIRE(elisa_agent_subjects_rank(4, 21, 5, (uintptr_t)scored, (uintptr_t)calls, scores, 4, order, 4, &count, 1) == 0);
    REQUIRE(calls[0] == 4 + 3 * 5 && count == 2 && order[0] == 3 && order[1] == 2);
    REQUIRE(scores[0] == -1 && scores[1] == 0 && scores[2] == 3 && scores[3] == 5);
    ANSWERS(MALFORMED, elisa_agent_subjects_rank(4, 21, 0, (uintptr_t)scored, (uintptr_t)calls, scores, 4, order, 4, &count, 1));
}

int main(void) {
    attempts();
    behaviours();
    subjects();
    return 0;
}
