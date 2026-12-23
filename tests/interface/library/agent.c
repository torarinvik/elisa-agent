/* Runs a synthetic agent through elisa_agent.h alone: agent EXPERTS STORE [TURNS], where the folder EXPERTS holds
 * tests/native/live/summing.elisa built as a library and no file is at STORE. With TURNS it also says how fast the
 * agent went and what memory it took. */
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>

#include "elisa_agent.h"

enum { SMALL = 7, SHAPE = 20, CONFIGURATION = 30, FOLDER = 31, MEMORY = 32, CANCELLED = 33 };
enum { RECEIPT = 5, INPUTS = 2, OUTPUTS = 1, CAPACITY = 4, ENTRIES = 64, THREADS = 4, REFUSED = 200 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)
#define ANSWERS(expected, call)                                                          \
    do {                                                                                 \
        int32_t status = (call);                                                         \
        if (status != (expected)) {                                                      \
            fprintf(stderr, "line %d: %s\n", __LINE__, elisa_agent_status_text(status)); \
            exit(1);                                                                     \
        }                                                                                \
    } while (0)

static const ElisaAgentInput inputs[INPUTS] = {{"shown", "example.value", 16}, {"unread", "example.unread", 0}};
static const ElisaAgentOutput outputs[OUTPUTS] = {{"sums", "example.sum", CAPACITY}};

/* An agent at rest, in memory this program owns. */
typedef struct {
    uint64_t *numbers, size[4];
    uint8_t *bytes;
} Agent;

static Agent opened(const char *experts, const char *store) {
    Agent agent = {NULL, {0}, NULL};
    ANSWERS(SMALL, elisa_agent_loop_open(experts, inputs, INPUTS, outputs, OUTPUTS, 4, 0.5, store, 0, NULL, 0, NULL, 0, agent.size, 4));
    REQUIRE(agent.size[2] == 1 && agent.size[3] == CAPACITY);
    agent.numbers = malloc(agent.size[0] * sizeof *agent.numbers);
    agent.bytes = malloc(agent.size[1]);
    REQUIRE(agent.numbers && agent.bytes);
    ANSWERS(0, elisa_agent_loop_open(experts, inputs, INPUTS, outputs, OUTPUTS, 4, 0.5, store, 0, agent.numbers, agent.size[0],
                                     agent.bytes, agent.size[1], agent.size, 4));
    return agent;
}

static void closed(Agent agent) {
    free(agent.numbers);
    free(agent.bytes);
}

static int32_t step(Agent *agent, int64_t size, uint8_t value, int64_t *length, uint8_t *answer) {
    int64_t sizes[INPUTS] = {size, -1};
    uint8_t entries[ENTRIES] = {value};
    return elisa_agent_loop_step(agent->numbers, agent->size[0], agent->bytes, agent->size[1], sizes, INPUTS, entries, sizeof entries,
                                 length, 1, answer, CAPACITY);
}

/* One step at a time, across copies, a restart and refusals. */
static void stepped(const char *experts, const char *store) {
    uint64_t receipt[RECEIPT], places[3], found[4], cell[1];
    ANSWERS(0, elisa_agent_store_create(store, 7, 1, 1 << 20, receipt, RECEIPT));
    ANSWERS(FOLDER, elisa_agent_loop_open(store, inputs, INPUTS, outputs, OUTPUTS, 4, 0.5, store, 0, NULL, 0, NULL, 0, found, 4));
    ANSWERS(CONFIGURATION, elisa_agent_loop_open(experts, inputs, INPUTS, outputs, OUTPUTS, 0, 0.5, store, 0, NULL, 0, NULL, 0, found, 4));
    ANSWERS(MEMORY, elisa_agent_loop_open(experts, inputs, INPUTS, outputs, OUTPUTS, 4, 0.5, experts, 0, NULL, 0, NULL, 0, found, 4));
    Agent agent = opened(experts, store);
    ANSWERS(0, elisa_agent_loop_routes(agent.numbers, agent.size[0], agent.bytes, agent.size[1], places, 3));
    REQUIRE(places[0] == 0 && places[1] == 0 && places[2] == 0);
    int64_t length;
    uint8_t answer[CAPACITY];
    ANSWERS(0, step(&agent, 1, 5, &length, answer));
    REQUIRE(length == 1 && answer[0] == 5);
    ANSWERS(0, step(&agent, 1, 7, &length, answer));
    REQUIRE(length == 1 && answer[0] == 12);
    ANSWERS(0, step(&agent, -1, 0, &length, answer));
    REQUIRE(length == 0);
    ANSWERS(0, step(&agent, 1, REFUSED, &length, answer));
    REQUIRE(length == -1);
    /* A refused step changes neither the agent nor its store. */
    ANSWERS(SHAPE, step(&agent, ENTRIES + 1, 1, &length, answer));
    ANSWERS(SHAPE, elisa_agent_loop_step(cell, 1, agent.bytes, agent.size[1], &length, 1, answer, 1, &length, 1, answer, CAPACITY));
    ANSWERS(SHAPE, elisa_agent_loop_reset(agent.numbers, agent.size[0], agent.bytes, agent.size[1] - 1));
    ANSWERS(0, step(&agent, 1, 1, &length, answer));
    REQUIRE(length == 1 && answer[0] == 13);
    ANSWERS(0, elisa_agent_store_inspect(store, receipt, RECEIPT));
    REQUIRE(receipt[3] == 5);

    /* Opened again, it goes on from the store's clock without the answer before. The first one is then stale. */
    Agent later = opened(experts, store);
    ANSWERS(0, step(&later, 1, 3, &length, answer));
    REQUIRE(length == 1 && answer[0] == 3);
    ANSWERS(MEMORY, step(&agent, 1, 1, &length, answer));
    ANSWERS(0, step(&later, 1, 3, &length, answer));
    REQUIRE(answer[0] == 6);
    ANSWERS(0, elisa_agent_loop_reset(later.numbers, later.size[0], later.bytes, later.size[1]));
    ANSWERS(0, step(&later, 1, 3, &length, answer));
    REQUIRE(answer[0] == 3);
    ANSWERS(0, elisa_agent_store_inspect(store, receipt, RECEIPT));
    REQUIRE(receipt[3] == 8);
    closed(agent);
    closed(later);
}

/* A world that shows the agent the number of each turn and checks its sums. */
typedef struct {
    uint64_t seen, last;
    /* The store to rewrite every 500 turns, if any. */
    const char *compacted;
    uint8_t sum;
    _Atomic uint32_t cancelled;
    /* What the last turn exchanged, kept between runs. */
    int64_t sizes[INPUTS], lengths[1];
    uint8_t entries[ENTRIES], answers[CAPACITY];
} World;

/* A store keeps the bytes of what it dropped until its only writer puts a compact copy in its place. */
static void compact(const char *store) {
    uint64_t receipt[RECEIPT], copied[RECEIPT];
    char copy[1100];
    REQUIRE(snprintf(copy, sizeof copy, "%s.compact", store) < (int)sizeof copy);
    remove(copy);
    ANSWERS(0, elisa_agent_store_inspect(store, receipt, RECEIPT));
    ANSWERS(0, elisa_agent_store_compact(store, receipt, RECEIPT, copy));
    ANSWERS(0, elisa_agent_store_inspect(copy, copied, RECEIPT));
    REQUIRE(memcmp(receipt, copied, sizeof receipt) == 0);
    REQUIRE(rename(copy, store) == 0);
}

static int32_t turned(void *context, uint64_t steps, const int64_t *lengths, const uint8_t *answers, int64_t *sizes, uint8_t *entries) {
    World *world = context;
    if (world->seen > 0) REQUIRE(lengths[0] == 1 && answers[0] == world->sum);
    if (world->seen == world->last) return 1;
    world->seen++;
    if (world->compacted && world->seen % 500 == 0) compact(world->compacted);
    entries[0] = (uint8_t)(steps % REFUSED);
    world->sum = (uint8_t)(world->sum + entries[0]);
    sizes[0] = 1;
    sizes[1] = -1;
    return 0;
}

static int32_t run(Agent *agent, World *world, uint64_t turns, uint64_t *taken) {
    return elisa_agent_loop_run(agent->numbers, agent->size[0], agent->bytes, agent->size[1], turns, (void *)turned, world,
                                (uint32_t *)&world->cancelled, taken, 1, world->sizes, INPUTS,
                                world->entries, ENTRIES, world->lengths, 1, world->answers, CAPACITY);
}

static void *cancelling(void *context) {
    World *world = context;
    struct timespec pause = {0, 20000000};
    nanosleep(&pause, NULL);
    atomic_store(&world->cancelled, 1);
    return NULL;
}

static void ran(const char *experts, const char *store) {
    Agent agent = opened(experts, store);
    World world = {.last = 100};
    uint64_t taken;
    ANSWERS(0, run(&agent, &world, 1000, &taken));
    REQUIRE(taken == 100);
    if (store[0]) compact(store);
    world.last = UINT64_MAX;
    ANSWERS(0, run(&agent, &world, 0, &taken));
    REQUIRE(taken == 0);
    pthread_t canceller;
    REQUIRE(pthread_create(&canceller, NULL, cancelling, &world) == 0);
    ANSWERS(CANCELLED, run(&agent, &world, UINT64_MAX, &taken));
    REQUIRE(pthread_join(canceller, NULL) == 0);
    REQUIRE(taken > 0);
    /* A cancelled agent carries on where it stopped. */
    atomic_store(&world.cancelled, 0);
    ANSWERS(0, run(&agent, &world, 5, &taken));
    REQUIRE(taken == 5);
    closed(agent);
}

typedef struct {
    const char *experts;
    char store[1024];
} Place;

static void *living(void *context) {
    Place *place = context;
    stepped(place->experts, place->store);
    ran(place->experts, place->store);
    ran(place->experts, "");
    return NULL;
}

static long peak(void) {
    struct rusage usage;
    getrusage(RUSAGE_SELF, &usage);
#ifdef __APPLE__
    return usage.ru_maxrss / 1024;
#else
    return usage.ru_maxrss;
#endif
}

static void measured(const char *experts, const char *store, uint64_t turns) {
    Agent agent = opened(experts, store);
    World world = {.last = UINT64_MAX, .compacted = store[0] ? store : NULL};
    for (int part = 0; part < 5; part++) {
        struct timespec start, stop;
        uint64_t taken;
        struct stat file = {0};
        clock_gettime(CLOCK_MONOTONIC, &start);
        ANSWERS(0, run(&agent, &world, turns / 5, &taken));
        clock_gettime(CLOCK_MONOTONIC, &stop);
        double seconds = (double)(stop.tv_sec - start.tv_sec) + (double)(stop.tv_nsec - start.tv_nsec) * 1e-9;
        if (store[0]) stat(store, &file);
        printf("%s: %.0f turns a second, peak memory %ld kB, store %lld bytes\n", store[0] ? "stored" : "unstored",
               (double)taken / seconds, peak(), (long long)file.st_size);
        fflush(stdout);
    }
    closed(agent);
}

int main(int count, char **arguments) {
    REQUIRE(count == 3 || count == 4);
    uint64_t open;
    ANSWERS(0, elisa_agent_experts_keep(16, &open, 1));
    pthread_t threads[THREADS];
    Place places[THREADS];
    for (int index = 0; index < THREADS; index++) {
        places[index].experts = arguments[1];
        REQUIRE(snprintf(places[index].store, sizeof places[index].store, "%s.%d", arguments[2], index) < (int)sizeof places[index].store);
        REQUIRE(pthread_create(&threads[index], NULL, living, &places[index]) == 0);
    }
    for (int index = 0; index < THREADS; index++) REQUIRE(pthread_join(threads[index], NULL) == 0);
    if (count == 4) {
        uint64_t receipt[RECEIPT], turns = strtoull(arguments[3], NULL, 10);
        ANSWERS(0, elisa_agent_store_create(arguments[2], 7, 1, 1 << 20, receipt, RECEIPT));
        measured(arguments[1], arguments[2], turns / 100);
        measured(arguments[1], "", turns);
    }
    /* The name it was first published under. */
    int64_t resident = -1;
    ANSWERS(SHAPE, elisa_agent_keep_libraries(-1, &resident, 1));
    ANSWERS(0, elisa_agent_keep_libraries(0, &resident, 1));
    REQUIRE(resident == 0);
    ANSWERS(0, elisa_agent_experts_keep(0, &open, 1));
    REQUIRE(open == 0);
    return 0;
}
