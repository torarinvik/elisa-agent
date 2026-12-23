/* Runs plans over experts that are functions of this program. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_runs.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 162, CALLS = 240, COST = 241, UNBOUND = 242 };
enum { NUMBER, SEQUENCE };
enum { DOUBLE, ADD, FIRST, DELEGATE, WAIT, TWICE, EXPERTS };
enum { INPUT, MAP, APPLY };
#define ALL(array) (array), sizeof(array) / sizeof *(array)

/* DOUBLE, ADD; FIRST reads its first argument only and says so; DELEGATE asks for its answer and has one of its own;
 * WAIT asks and adds one to what it gets; TWICE calls its slot on its own argument and again on the outcome. */
static const int64_t experts[2 * EXPERTS] = {0, -1, 2, -1, 1, -1, 0, -1, 0, -1, 0, -1};
static const double costs[EXPERTS] = {1, 1, 1, 2, 2, 1};

struct host {
    uintptr_t run;
    /* Each message's number, or the elements of a sequence; and what a question asks about. */
    int64_t values[64], elements[64][8], lengths[64], asked[64];
    int64_t count, waiting, unread, skipped, invoked, matters;
};

static int64_t kept(struct host *host, int64_t value) {
    host->values[host->count] = value;
    return host->count++;
}

/* The plan that answers any question: double what it is about. */
static void supplied(struct host *host, int64_t question) {
    const int64_t nodes[12] = {INPUT, NUMBER, 0, 0, 0, 0, APPLY, NUMBER, DOUBLE, 0, 1, 0}, links[1] = {0}, kinds[1] = {NUMBER};
    kept(host, question < 0 ? host->waiting : host->asked[question]);
    ANSWERS(0, elisa_agent_run_supply(host->run, ALL(nodes), ALL(links), ALL(experts), ALL(costs), 1, ALL(kinds), 0));
}

static int32_t followed(struct host *host, int64_t *answer);

/* The slot's plan stands behind the argument of TWICE among the links: here it is always node 1. */
static int64_t called(struct host *host, int64_t chain, int64_t value) {
    const int64_t kinds[1] = {NUMBER};
    int64_t answer;
    ANSWERS(0, elisa_agent_run_enter(host->run, 1, ALL(kinds), chain, 0, 0));
    kept(host, value);
    ANSWERS(0, followed(host, &answer));
    return host->values[answer];
}

static void invoked(struct host *host, const int64_t *told, int64_t answer[2]) {
    const int64_t *given = told + 6;
    host->invoked++;
    /* The experts of a supplied plan count on from those before. */
    switch (told[1] % EXPERTS) {
    case DOUBLE: kept(host, 2 * host->values[given[0]]); break;
    case ADD: kept(host, host->values[given[0]] + host->values[given[1]]); break;
    case FIRST: kept(host, host->values[given[0]]); break;
    case DELEGATE: host->asked[host->count] = host->values[given[0]]; kept(host, -1); answer[0] = answer[1] = 1; break;
    case WAIT: host->waiting = host->values[given[0]]; answer[0] = 2; break;
    case TWICE: {
        int64_t once = called(host, told[3], host->values[given[0]]);
        kept(host, called(host, told[3], once));
    }
    }
}

static int32_t followed(struct host *host, int64_t *answer) {
    int64_t told[32], size, reply[2] = {0, 0};
    for (;;) {
        int32_t status = elisa_agent_run_next(host->run, reply[0], reply[1], ALL(told), &size, 1);
        if (status != 0) {
            ANSWERS(0, elisa_agent_run_leave(host->run));
            return status;
        }
        reply[0] = reply[1] = 0;
        switch (told[0]) {
        case 1: host->unread++; kept(host, 0); break;
        case 2: host->skipped++; kept(host, -7); break;
        case 3:
            host->lengths[host->count] = size - 3;
            for (int64_t place = 3; place < size; place++) host->elements[host->count][place - 3] = host->values[told[place]];
            kept(host, 0);
            break;
        case 4: kept(host, host->values[told[2]]); break;
        case 5: *answer = told[1]; return 0;
        case 6: reply[0] = told[2] == 0 ? told[3] : 1; break;
        case 7: reply[0] = host->matters; break;
        case 9: invoked(host, told, reply); break;
        case 10: kept(host, host->values[told[4]] + 1); break;
        case 11:
            if (told[3] == host->lengths[told[2]]) reply[0] = -1;
            else kept(host, host->elements[told[2]][told[3]]);
            break;
        case 12: supplied(host, told[1]); break;
        default: REQUIRE(!"an action that this host does not know");
        }
    }
}

/* Input 0 is the number 5, and input 1 the sequence 1, 2, 3. */
static struct host opened(const int64_t *nodes, size_t many, const int64_t *links, size_t linked, int64_t calls, double funds) {
    const int64_t kinds[2] = {NUMBER, SEQUENCE};
    struct host host = {.count = 2, .values = {5}, .elements = {{0}, {1, 2, 3}}, .lengths = {0, 3}};
    ANSWERS(0, elisa_agent_run_open(nodes, many, links, linked, ALL(experts), ALL(costs), (int64_t)many / 6 - 1, ALL(kinds),
                                    calls, funds, 0, &host.run, 1));
    return host;
}

static int64_t answered(struct host *host) {
    int64_t answer;
    ANSWERS(0, followed(host, &answer));
    elisa_agent_run_close(host->run);
    return answer;
}

/* The node of the first input. */
#define FIVE INPUT, NUMBER, 0, 0, 0, 0

static void plain(void) {
    const int64_t nodes[] = {FIVE, APPLY, NUMBER, DOUBLE, 0, 1, 0, APPLY, NUMBER, ADD, 1, 2, 0}, links[] = {0, 0, 1};
    struct host host = opened(ALL(nodes), ALL(links), 2, 2);
    REQUIRE(host.values[answered(&host)] == 15 && host.invoked == 2);
    int64_t answer;
    host = opened(ALL(nodes), ALL(links), 1, -1);
    ANSWERS(CALLS, followed(&host, &answer));
    elisa_agent_run_close(host.run);
    host = opened(ALL(nodes), ALL(links), 9, 1.5);
    ANSWERS(COST, followed(&host, &answer));
    elisa_agent_run_close(host.run);
}

/* What nobody reads is not run, a question is answered or passed over, and an expert may wait for one. */
static void lazy(void) {
    const int64_t unread[] = {FIVE, APPLY, NUMBER, DOUBLE, 0, 1, 0, APPLY, NUMBER, FIRST, 1, 2, 0}, links[] = {0, 0, 1};
    struct host host = opened(ALL(unread), ALL(links), 9, -1);
    REQUIRE(host.values[answered(&host)] == 5 && host.unread == 1 && host.invoked == 1);
    const int64_t question[] = {FIVE, APPLY, NUMBER, DELEGATE, 0, 1, 0, APPLY, NUMBER, ADD, 1, 2, 0};
    host = opened(ALL(question), ALL(links), 9, -1);
    REQUIRE(host.values[answered(&host)] == 5 - 7 && host.skipped == 1 && host.invoked == 2);
    host = opened(ALL(question), ALL(links), 9, -1);
    host.matters = 1;
    REQUIRE(host.values[answered(&host)] == 15 && host.skipped == 0 && host.invoked == 3);
    const int64_t waiting[] = {FIVE, APPLY, NUMBER, WAIT, 0, 1, 0};
    host = opened(ALL(waiting), links, 1, 9, -1);
    REQUIRE(host.values[answered(&host)] == 11);
}

static void nested(void) {
    const int64_t mapped[] = {INPUT, SEQUENCE, 1, 0, 0, 0, FIVE, APPLY, NUMBER, DOUBLE, 0, 1, 0, MAP, SEQUENCE, NUMBER, 1, 2, 0};
    const int64_t links[] = {1, 0, 2};
    struct host host = opened(ALL(mapped), ALL(links), 9, -1);
    int64_t answer = answered(&host);
    REQUIRE(host.lengths[answer] == 3 && host.elements[answer][0] == 2 && host.elements[answer][2] == 6 && host.invoked == 3);
    const int64_t slotted[] = {FIVE, APPLY, NUMBER, DOUBLE, 0, 1, 0, APPLY, NUMBER, TWICE, 1, 1, 1}, slots[] = {0, 0, 1};
    host = opened(ALL(slotted), ALL(slots), 9, -1);
    REQUIRE(host.values[answered(&host)] == 20 && host.invoked == 3);
}

static void refused(void) {
    const int64_t nodes[] = {FIVE, APPLY, NUMBER, ADD, 0, 2, 0}, links[] = {0, 0}, missing[] = {0, 9}, kinds[1] = {NUMBER};
    const int64_t unbound[] = {INPUT, 77, -1, 0, 0, 0};
    uintptr_t run;
    int64_t told[8], size;
    ANSWERS(SHAPE, elisa_agent_run_open(ALL(nodes), ALL(missing), ALL(experts), ALL(costs), 1, ALL(kinds), 1, -1, 0, &run, 1));
    ANSWERS(SHAPE, elisa_agent_run_open(nodes, 11, ALL(links), ALL(experts), ALL(costs), 1, ALL(kinds), 1, -1, 0, &run, 1));
    ANSWERS(0, elisa_agent_run_open(ALL(nodes), ALL(links), ALL(experts), ALL(costs), 1, ALL(kinds), 1, -1, 0, &run, 1));
    ANSWERS(SMALL, elisa_agent_run_next(run, 0, 0, told, 2, &size, 1));
    ANSWERS(0, elisa_agent_run_told(run, ALL(told), &size, 1));
    REQUIRE(size == 8 && told[0] == 9 && told[1] == ADD && told[6] == 0 && told[7] == 0);
    ANSWERS(SHAPE, elisa_agent_run_next(run, 5, 0, ALL(told), &size, 1));
    ANSWERS(CALLS, elisa_agent_run_charge(run));
    ANSWERS(0, elisa_agent_run_leave(run));
    ANSWERS(SHAPE, elisa_agent_run_leave(run));
    ANSWERS(SHAPE, elisa_agent_run_next(run, 0, 0, ALL(told), &size, 1));
    elisa_agent_run_close(run);
    ANSWERS(0, elisa_agent_run_open(ALL(unbound), NULL, 0, NULL, 0, NULL, 0, 0, ALL(kinds), 1, -1, 0, &run, 1));
    ANSWERS(UNBOUND, elisa_agent_run_next(run, 0, 0, ALL(told), &size, 1));
    elisa_agent_run_close(run);
}

int main(void) {
    int64_t held = 0;
    for (int turn = 0; turn < 3000; turn++) {
        plain();
        lazy();
        nested();
        if (turn == 100)
            held = most_held();
    }
    /* Runs that are closed leave nothing behind. */
    REQUIRE(most_held() - held < 800000);
    refused();
    puts("runs: ok");
    return 0;
}
