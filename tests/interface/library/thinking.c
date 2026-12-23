/* Thinking through elisa_agent_acting.h alone. Three concepts are surer in turn, and the second may ask first. */
#include <math.h>

#include "elisa_agent.h"
#include "elisa_agent_acting.h"
#include "require.h"

enum { MALFORMED = 280, STOPPED = 281, COST = 286, RISK = 287, CHANCES = 288 };
enum { CONCEPT, OPINION, CHANCE, SETTLED, BOUNDS, ASKING, SERVED };
enum { BEST, SURE, WAIT, ACT, ASKED, SPENT, ASKS };

typedef struct {
    double chances[3], cost, least, wait;
    int64_t asked, settles, asks, served, uneven, stop_at;
} Host;

static int64_t ask(void *context, int64_t question, int64_t number, double *values, size_t count) {
    Host *host = context;
    if (++host->asked == host->stop_at) return -9;
    switch (question) {
    case CONCEPT: values[0] = host->cost; return number < 3;
    case OPINION: values[0] = host->wait, values[1] = NAN; return host->uneven ? -2 : 2;
    case CHANCE: REQUIRE(count == 2); values[0] = 0, values[1] = host->chances[number] + (host->served > 0 ? 0.2 : 0); return 0;
    case SETTLED: return host->settles == number + 1;
    case BOUNDS: REQUIRE(count == 7 && values[BEST] == 1); values[0] = host->least, values[1] = 1, values[2] = 0; return 0;
    case ASKING: REQUIRE(number == 1); return host->asks > host->served;
    case SERVED: REQUIRE(values[0] <= 100); host->served++; values[0] = 0.5; return 0;
    default: return -9;
    }
}

int main(void) {
    const Host plain = {.chances = {0.2, 0.6, 0.7}, .cost = 1, .least = 0.5, .wait = 0.9};
    ElisaAgentThinkingRule rule = {.wait = 1, .budget = 100, .rounds = 4, .passes = 1};
    double state[7];
    uint32_t out;
    Host host = plain;
    ANSWERS(0, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    REQUIRE(out == 1 && state[BEST] == 1 && state[SURE] == 0.6 && state[ASKED] == 2 && state[SPENT] == 2 && state[WAIT] == 0.9);
    host = plain, host.least = 0.95;
    ANSWERS(0, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    REQUIRE(out == 0 && state[ASKED] == 3);
    host = plain, host.least = 0.95, rule.passes = 3;
    ANSWERS(0, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    REQUIRE(out == 0 && state[ASKED] == 9);
    host = plain, host.least = 0.95, host.settles = 2;
    ANSWERS(0, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    REQUIRE(out == 0 && state[ASKED] == 2);
    host = plain, host.asks = 2;
    ANSWERS(0, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    REQUIRE(out == 1 && state[ASKS] == 2 && state[SURE] == 0.6 + 0.2 && host.served == 2);
    host = plain, host.asks = 9, rule.rounds = 1;
    ANSWERS(0, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    REQUIRE(out == 0 && state[ASKS] == 1);
    host = plain, host.least = 0.95, rule.budget = 2.5;
    ANSWERS(0, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    REQUIRE(out == 0 && state[ASKED] == 2 && state[SPENT] == 2);

    host = plain, host.cost = -1;
    ANSWERS(COST, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    host = plain, host.chances[0] = 1.5;
    ANSWERS(RISK, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    host = plain, host.uneven = 1;
    ANSWERS(CHANCES, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    for (int64_t stop = 1; stop <= 8; stop++) {
        host = plain, host.stop_at = stop;
        ANSWERS(STOPPED, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    }
    rule.passes = 0;
    ANSWERS(MALFORMED, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));

    int64_t held = 0;
    rule = (ElisaAgentThinkingRule){.wait = 1, .budget = 100, .rounds = 4, .passes = 2};
    for (int round = 0; round < 400000; round++) {
        if (round == 100000) held = most_held();
        host = plain, host.least = round % 2 ? 0.95 : 0.5;
        ANSWERS(0, elisa_agent_think(&rule, (uintptr_t)ask, (uintptr_t)&host, state, 7, &out, 1));
    }
    REQUIRE(most_held() - held < 2 << 20);
    return 0;
}
