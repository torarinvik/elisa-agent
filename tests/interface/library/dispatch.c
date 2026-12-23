/* Runs experts of this program, and those of the library ports.so, over many cases at once: dispatch PORTS */
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#include "elisa_agent.h"
#include "elisa_agent_dispatch.h"
#include "require.h"

enum { SHAPE = 20, UNOPENED = 84, SMALL = 87, COST = 216, UNKNOWN = 310, OPERANDS, FORWARD, UNREACHED, MISSING, UNDECLARED, IN_USE, DENIED, STALE, ALLOWED, CHANGE, OPERATION };
enum { CALL, WORK, BRANCH, GIVE };
enum { WAITING, ANSWERED, ASKS, UNPAID, STOPPED };
enum { EXPERT, OWN, DECISION };
enum { ADD, HALVE, DOUBLE, SAVE };
enum { CASES = 1000, WRITES = 7 };
#define ALL(array) (array), sizeof(array) / sizeof *(array)

/* How often this program was asked, and on which value HALVE stops and ADD asks. */
struct host { int64_t asked, cases, stops, asks; };

static int64_t answered(uintptr_t context, int64_t kind, int64_t number, const int64_t *values, int64_t arity, int64_t count, int64_t *answers, bool *asks) {
    struct host *host = (struct host *)context;
    host->asked++;
    for (int64_t row = 0; row < count; row++, values += arity) {
        host->cases++;
        if (kind == OWN) answers[row] = -values[0];
        else if (kind == DECISION) answers[row] = values[0] % 2;
        else if (number == ADD) { answers[row] = values[0] + values[1]; asks[row] = answers[row] == host->asks; }
        else if (number == HALVE) { if (values[0] == host->stops) return row; answers[row] = values[0] / 2; }
        else answers[row] = 2 * values[0];
    }
    return count;
}

/* Add; halve what is even, double and negate what is odd. */
static const int64_t steps[] = {CALL, ADD, 0, 2, 0, 0, BRANCH, 0, 2, 1, 0, 2, CALL, HALVE, 2, 1, 0, 0, GIVE, 4, 0, 0, 0, 0,
                                CALL, DOUBLE, 2, 1, 0, 0, WORK, 0, 3, 1, 0, 0, GIVE, 7, 0, 0, 0, 0};
static const int64_t operands[] = {0, 1, 2, 6}, targets[] = {2, 4};

static int64_t expected(int64_t first, int64_t second) {
    const int64_t sum = first + second;
    return sum % 2 ? -2 * sum : sum / 2;
}

struct ran { int64_t answers[CASES], ends[CASES], report[5]; double cost; };

static int32_t run(uintptr_t experts, int64_t expert, int64_t cases, int64_t calls, double funds, struct host *host, struct ran *ran) {
    static int64_t values[2 * CASES];
    for (int64_t place = 0; place < 2 * cases; place++) values[place] = place;
    return elisa_agent_experts_run(experts, elisa_agent_experts_revision(experts), &expert, 1, 1, NULL, 0, calls, funds, values, (size_t)(2 * cases),
                                   NULL, 0, ran->answers, (size_t)cases, ran->ends, (size_t)cases, ALL(ran->report), &ran->cost, 1, (void *)answered, (uintptr_t)host);
}

static void own_experts(void) {
    uintptr_t experts;
    int64_t found[2], mixed;
    struct ran ran;
    ANSWERS(0, elisa_agent_experts_open(&experts, 1));
    ANSWERS(0, elisa_agent_experts_operation(experts, found, 1));
    ANSWERS(0, elisa_agent_experts_add(experts, 2, 1, NULL, 0, 1, ALL(found)));
    ANSWERS(0, elisa_agent_experts_add(experts, 1, 1, NULL, 0, 2, ALL(found)));
    ANSWERS(0, elisa_agent_experts_add(experts, 1, 1, NULL, 0, 4, ALL(found)));
    REQUIRE(found[0] == DOUBLE);
    ANSWERS(0, elisa_agent_experts_compose(experts, 2, ALL(steps), ALL(operands), ALL(targets), 1, NULL, 0, 0, 0, ALL(found)));
    mixed = found[0];

    /* Each expert, the decision and the work are asked once for all cases. The sums of these are all odd, 4 * case + 1. */
    struct host host = {0, 0, -1, -1};
    ANSWERS(0, run(experts, mixed, CASES, 2 * CASES, -1, &host, &ran));
    for (int64_t row = 0; row < CASES; row++) REQUIRE(ran.ends[row] == ANSWERED && ran.answers[row] == expected(2 * row, 2 * row + 1));
    REQUIRE(host.asked == 4 && ran.report[0] == CASES && ran.report[1] == 2 * CASES && ran.report[2] == -1 && ran.cost == 5 * CASES);

    /* What is asked for ends the case, and an allowance ends the run where it no longer covers a call. */
    host = (struct host){0, 0, -1, 9};
    ANSWERS(0, run(experts, mixed, 5, 100, 21, &host, &ran));
    REQUIRE(ran.ends[1] == ANSWERED && ran.ends[2] == ASKS && ran.answers[2] == 9 && ran.ends[3] == ANSWERED && ran.ends[4] == ANSWERED);
    REQUIRE(ran.report[1] == 9 && ran.cost == 21);
    host.asks = -1;
    ANSWERS(0, run(experts, mixed, 5, 5, -1, &host, &ran));
    REQUIRE(ran.ends[1] == ANSWERED && ran.ends[2] == UNPAID && ran.ends[3] == UNPAID && ran.report[0] == 2 && ran.report[1] == 5 && ran.report[2] == -1);

    /* An expert of its own on each case. HALVE stops on the third, so the last has no answer. */
    const int64_t chosen[4] = {HALVE, ADD, HALVE, mixed}, values[6] = {6, 1, 2, 8, 3, 5}, value_ends[4] = {1, 3, 4, 6};
    host = (struct host){0, 0, 8, -1};
    ANSWERS(0, elisa_agent_experts_run(experts, 0, ALL(chosen), 0, NULL, 0, 100, 100, ALL(values), ALL(value_ends), ran.answers, 4, ran.ends, 4,
                                       ALL(ran.report), &ran.cost, 1, (void *)answered, (uintptr_t)&host));
    REQUIRE(ran.answers[0] == 3 && ran.answers[1] == 3 && ran.ends[2] == STOPPED && ran.ends[3] == WAITING);
    REQUIRE(ran.report[0] == 2 && ran.report[1] == 3 && ran.report[2] == 2 && ran.report[3] == HALVE && ran.report[4] == -1 && ran.cost == 5);

    /* What a composite may not be, and what the refusal is about. */
    const int64_t meeting[] = {BRANCH, 0, 0, 1, 0, 2, CALL, HALVE, 0, 1, 0, 0, GIVE, 3, 0, 0, 0, 0}, apart[] = {1, 2}, back[] = {0, 1}, writes[] = {WRITES};
    ANSWERS(MISSING, elisa_agent_experts_compose(experts, 2, ALL(meeting), ALL(operands), ALL(apart), 1, NULL, 0, 0, 0, ALL(found)));
    REQUIRE(found[0] == 2 && found[1] == 3);
    const int64_t ungiven[] = {WORK, 1, 0, 1, 0, 0, GIVE, 2, 0, 0, 0, 0};
    ANSWERS(OPERATION, elisa_agent_experts_compose(experts, 2, ALL(ungiven), ALL(operands), NULL, 0, 1, NULL, 0, 0, 0, ALL(found)));
    REQUIRE(found[0] == 0);
    ANSWERS(FORWARD, elisa_agent_experts_compose(experts, 2, ALL(meeting), ALL(operands), ALL(back), 1, NULL, 0, 0, 0, ALL(found)));
    ANSWERS(OPERANDS, elisa_agent_experts_compose(experts, 2, meeting + 6, 12, NULL, 0, NULL, 0, 1, NULL, 0, 0, 0, ALL(found)));
    ANSWERS(UNREACHED, elisa_agent_experts_compose(experts, 0, NULL, 0, NULL, 0, NULL, 0, 1, NULL, 0, 0, 0, ALL(found)));
    ANSWERS(COST, elisa_agent_experts_add(experts, 1, 1, NULL, 0, -1, ALL(found)));
    ANSWERS(SHAPE, elisa_agent_experts_add(experts, 1, 0, ALL(writes), 1, ALL(found)));

    /* An expert with an effect is asked case by case, and only with leave. */
    ANSWERS(0, elisa_agent_experts_add(experts, 1, 1, ALL(writes), 1, ALL(found)));
    REQUIRE(found[0] == mixed + 1);
    const int64_t saving[] = {CALL, found[0], 0, 1, 0, 0, GIVE, 2, 0, 0, 0, 0};
    ANSWERS(UNDECLARED, elisa_agent_experts_compose(experts, 2, ALL(saving), ALL(operands), NULL, 0, 1, NULL, 0, 0, 0, ALL(found)));
    REQUIRE(found[0] == mixed + 1 && found[1] == WRITES);
    ANSWERS(0, elisa_agent_experts_compose(experts, 2, ALL(saving), ALL(operands), NULL, 0, 1, ALL(writes), 1, 9, ALL(found)));
    ANSWERS(DENIED, run(experts, found[0], 3, 100, -1, &host, &ran));
    REQUIRE(ran.report[3] == found[0] && ran.report[4] == WRITES);
    host = (struct host){0, 0, -1, -1};
    ANSWERS(0, elisa_agent_experts_run(experts, 0, found, 1, 1, ALL(writes), 100, -1, ALL(values), NULL, 0, ran.answers, 3, ran.ends, 3,
                                       ALL(ran.report), &ran.cost, 1, (void *)answered, (uintptr_t)&host));
    REQUIRE(host.asked == 3 && ran.report[1] == 3 && ran.cost == 27 && ran.answers[2] == 6);
    ANSWERS(UNKNOWN, run(experts, 99, 3, 100, -1, &host, &ran));
    ANSWERS(ALLOWED, run(experts, mixed, 3, -1, -1, &host, &ran));

    /* Declaring an expert anew makes the numbers that a caller chose stale; one that a composite calls stays as it is. */
    ANSWERS(IN_USE, elisa_agent_experts_redeclare(experts, ADD, 1, NULL, 0, 1, ALL(found)));
    ANSWERS(0, elisa_agent_experts_add(experts, 1, 1, NULL, 0, 1, ALL(found)));
    ANSWERS(0, elisa_agent_experts_redeclare(experts, found[0], 0, NULL, 0, 1, ALL(found)));
    ANSWERS(STALE, elisa_agent_experts_run(experts, 0, ALL(chosen), 0, NULL, 0, 100, 100, ALL(values), ALL(value_ends), ran.answers, 4, ran.ends, 4,
                                           ALL(ran.report), &ran.cost, 1, (void *)answered, (uintptr_t)&host));
    REQUIRE(ran.report[4] == elisa_agent_experts_revision(experts));
    elisa_agent_experts_close(experts);
}

/* The library's one expert flips the last bit of a byte that it is given alone, and joins the first bytes of two values. */
static void libraries(const char *path) {
    uintptr_t experts;
    int64_t found[2], report[5], byte_ends[2 * CASES], lengths[CASES], ends[CASES];
    uint8_t payload[2 * CASES], output[2 * CASES];
    double cost;
    ANSWERS(0, elisa_agent_experts_open(&experts, 1));
    ANSWERS(0, elisa_agent_experts_operation(experts, found, 1));
    ANSWERS(0, elisa_agent_experts_add_library(experts, 1, 1, NULL, 0, 1, (const uint8_t *)path, strlen(path), 2, 1, ALL(found)));
    ANSWERS(0, elisa_agent_experts_add_library(experts, 2, 1, NULL, 0, 1, (const uint8_t *)path, strlen(path), 2, 2, ALL(found)));
    const int64_t pair[] = {CALL, 0, 0, 1, 0, 0, CALL, 1, 1, 2, 0, 0, GIVE, 3, 0, 0, 0, 0}, places[] = {0, 1, 2};
    ANSWERS(0, elisa_agent_experts_compose(experts, 2, ALL(pair), ALL(places), NULL, 0, 1, NULL, 0, 0, 0, ALL(found)));
    for (int64_t place = 0; place < 2 * CASES; place++) { payload[place] = (uint8_t)place; byte_ends[place] = place + 1; }
    ANSWERS(0, elisa_agent_experts_run_bytes(experts, 0, found, 1, 1, NULL, 0, 2 * CASES, -1, ALL(payload), ALL(byte_ends), NULL, 0,
                                             ALL(output), ALL(lengths), ALL(ends), ALL(report), &cost, 1));
    for (int64_t row = 0; row < CASES; row++)
        REQUIRE(ends[row] == ANSWERED && lengths[row] == 2 && output[2 * row] == payload[2 * row + 1] && output[2 * row + 1] == (payload[2 * row] ^ 1));
    REQUIRE(report[0] == CASES && report[1] == 2 * CASES && cost == 2 * CASES);
    ANSWERS(SMALL, elisa_agent_experts_run_bytes(experts, 0, found, 1, 1, NULL, 0, 2 * CASES, -1, ALL(payload), ALL(byte_ends), NULL, 0,
                                                 output, CASES, ALL(lengths), ALL(ends), ALL(report), &cost, 1));
    REQUIRE(report[1] == 0 && report[4] == 2);

    /* An expert of the program's own, and a composite with work of its own, are nothing for libraries. */
    ANSWERS(0, elisa_agent_experts_add(experts, 2, 1, NULL, 0, 1, ALL(found)));
    ANSWERS(UNOPENED, elisa_agent_experts_run_bytes(experts, 0, found, 1, 1, NULL, 0, 2 * CASES, -1, ALL(payload), ALL(byte_ends), NULL, 0,
                                                    ALL(output), ALL(lengths), ALL(ends), ALL(report), &cost, 1));
    elisa_agent_experts_close(experts);
}

struct flips { uintptr_t experts; atomic_int done; };

static void *flipped(void *given) {
    struct flips *flips = given;
    const int64_t expert = 0, end = 1;
    const uint8_t payload = 6;
    int64_t report[5], length, came;
    uint8_t output;
    double cost;
    ANSWERS(0, elisa_agent_experts_run_bytes(flips->experts, 0, &expert, 1, 1, NULL, 0, 1, -1, &payload, 1, &end, 1, NULL, 0, &output, 1,
                                             &length, 1, &came, 1, ALL(report), &cost, 1));
    REQUIRE(output == 7);
    atomic_store(&flips->done, 1);
    return NULL;
}

/* The limit on open libraries holds for this part too, and a run waits for whoever has the turn with them. */
static void one_table(const char *path) {
    struct flips flips = {.done = 0};
    int64_t found[2], open;
    pthread_t thread;
    ANSWERS(0, elisa_agent_experts_open(&flips.experts, 1));
    ANSWERS(0, elisa_agent_experts_add_library(flips.experts, 1, 1, NULL, 0, 1, (const uint8_t *)path, strlen(path), 2, 1, ALL(found)));
    ANSWERS(0, elisa_agent_keep_libraries(0, &open, 1));
    REQUIRE(open == 0);
    ANSWERS(0, elisa_agent_keep_libraries(4, &open, 1));
    elisa_agent_part_turn_begun();
    REQUIRE(pthread_create(&thread, NULL, flipped, &flips) == 0);
    usleep(50000);
    REQUIRE(atomic_load(&flips.done) == 0);
    elisa_agent_part_turn_ended();
    REQUIRE(pthread_join(thread, NULL) == 0 && atomic_load(&flips.done) == 1);
    ANSWERS(0, elisa_agent_keep_libraries(4, &open, 1));
    REQUIRE(open == 1);
    ANSWERS(0, elisa_agent_keep_libraries(0, &open, 1));
    REQUIRE(open == 0);
    elisa_agent_experts_close(flips.experts);
}

int main(int argc, char **argv) {
    REQUIRE(argc == 2);
    own_experts();
    libraries(argv[1]);
    one_table(argv[1]);
    puts("dispatch: experts of this program and of a library, composites, effects, allowances and refusals agree");
    return 0;
}
