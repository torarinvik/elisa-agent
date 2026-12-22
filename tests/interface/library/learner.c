/* Records, screens, consolidates, evicts, saves and resumes a learner through elisa_agent.h alone:
 * learner FOLDER, which holds the expert libraries expert, hesitant and learner and no store yet. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>

#include "elisa_agent.h"

enum { SHAPE = 20, SETTING = 23, UNKNOWN = 80, FULL, EVIDENCE, FEW, UNAVAILABLE, RESPONSE, DAMAGED, SMALL, CASES = 40, RECEIPT = 5 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)
#define ANSWERS(expected, call)                                                              \
    do {                                                                                     \
        int32_t status = (call);                                                             \
        if (status != (expected)) {                                                          \
            fprintf(stderr, "line %d: %s\n", __LINE__, elisa_agent_status_text(status)); \
            exit(1);                                                                         \
        }                                                                                    \
    } while (0)

static const char *folder;

static int64_t library(uintptr_t learner, const char *name, uint32_t fits) {
    char path[1024];
    int64_t number;
    REQUIRE(snprintf(path, sizeof path, "%s/%s.so", folder, name) < (int)sizeof path);
    ANSWERS(0, elisa_agent_learner_library(learner, path, fits, &number, 1));
    return number;
}

static int64_t recorded(uintptr_t learner, int64_t route, uint8_t first, uint8_t label, int32_t standing) {
    const uint8_t input[2] = {first, 200};
    int64_t number;
    ANSWERS(0, elisa_agent_learner_record(learner, route, input, 2, &label, 1, standing, &number, 1));
    return number;
}

static uint8_t answered(uintptr_t learner, int64_t route, uint8_t first) {
    const uint8_t input[2] = {first, 200};
    uint8_t output[3];
    int64_t size;
    ANSWERS(0, elisa_agent_learner_answer(learner, route, input, 2, output, sizeof output, &size, 1));
    REQUIRE(size == 1);
    return output[0];
}

/* One route served by the echoing expert, with evidence it answers and as much experience. */
static uintptr_t taught(void) {
    uintptr_t learner;
    int64_t route;
    ANSWERS(0, elisa_agent_learner_open(3, 1000, 0.0, 0.05, &learner, 1));
    ANSWERS(0, elisa_agent_learner_route(learner, library(learner, "expert", 0), -1, &route, 1));
    REQUIRE(route == 0);
    for (int value = 0; value < CASES; value++) {
        REQUIRE(recorded(learner, 0, (uint8_t)value, (uint8_t)value, 1) == 2 * value);
        REQUIRE(recorded(learner, 0, (uint8_t)(value + 100), (uint8_t)(value + 100), -1) == 2 * value + 1);
    }
    return learner;
}

/* A new version serves a route only if the evidence admits it. */
static void changes(uintptr_t learner) {
    const int64_t route = 0;
    int64_t counts[5], state[7];
    int64_t worse = library(learner, "hesitant", 0), fitter = library(learner, "learner", 1);
    REQUIRE(library(learner, "hesitant", 0) == worse);
    ANSWERS(0, elisa_agent_learner_gate(learner, &route, 1, &worse, 1, 0, 1, counts, 3));
    REQUIRE(counts[0] == 0 && counts[1] == CASES && counts[2] == 2 * CASES);
    ANSWERS(0, elisa_agent_learner_route_state(learner, 0, state, 7));
    REQUIRE(state[0] == 0 && state[1] == CASES && state[2] == CASES && state[3] == CASES && state[4] == 0 && state[5] == CASES);
    ANSWERS(UNKNOWN, elisa_agent_learner_gate(learner, &route, 1, &fitter, 1, 0, 1, counts, 3));
    for (int turn = 0; turn < 20; turn++) {
        ANSWERS(0, elisa_agent_learner_consolidate(learner, 0, fitter, NULL, 0, 0, counts, 5));
        REQUIRE(counts[0] == 1 && counts[1] > fitter && counts[1] <= fitter + 2 && counts[2] == CASES && counts[3] == CASES);
        REQUIRE(answered(learner, 0, 77) == 77);
    }
    ANSWERS(UNAVAILABLE, elisa_agent_learner_consolidate(learner, 0, library(learner, "hesitant", 1), NULL, 0, 0, counts, 5));
    REQUIRE(answered(learner, 0, 77) == 77);
}

/* The same question with two answers in half the cases refutes every fixed rule. */
static void screens(uintptr_t learner) {
    int64_t counts[3], route;
    ANSWERS(FEW, elisa_agent_learner_screen(learner, 0, CASES + 1, 0.05, counts, 3));
    ANSWERS(0, elisa_agent_learner_screen(learner, 0, CASES, 0.05, counts, 3));
    REQUIRE(counts[0] == 0 && counts[1] == 0 && counts[2] > 1);
    ANSWERS(FEW, elisa_agent_learner_screen(learner, 0, 2, 0.05, counts, 3));
    ANSWERS(SETTING, elisa_agent_learner_screen(learner, 0, CASES, 1.0, counts, 3));
    ANSWERS(0, elisa_agent_learner_route(learner, 0, -1, &route, 1));
    for (int value = 0; value < CASES; value++) recorded(learner, route, 9, (uint8_t)(value % 2), -1);
    ANSWERS(0, elisa_agent_learner_screen(learner, route, CASES, 0.05, counts, 3));
    REQUIRE(counts[0] == 1 && counts[1] == CASES / 2);
}

/* Memory is bounded: experience makes room, evidence only when forced, and then the route is frozen. */
static void evicts(uintptr_t learner) {
    const uint8_t large[1000] = {1};
    const int64_t route = 0, version = 0, first = 0, gone = 1;
    int64_t counts[3], lost[2], number;
    ANSWERS(FULL, elisa_agent_learner_record(learner, 0, large, sizeof large, large, 1, -1, &number, 1));
    ANSWERS(0, elisa_agent_learner_evict(learner, NULL, 0, 4, 0, counts, 3, lost, 2));
    REQUIRE(counts[0] == 2 && counts[1] == 6 && counts[2] == 0 && lost[0] == 0);
    ANSWERS(UNKNOWN, elisa_agent_learner_evict(learner, &gone, 1, -1, 0, counts, 3, lost, 2));
    ANSWERS(0, elisa_agent_learner_evict(learner, &first, 1, -1, 0, counts, 3, lost, 2));
    REQUIRE(counts[0] == 0 && counts[2] == 1);
    ANSWERS(0, elisa_agent_learner_evict(learner, &first, 1, -1, 1, counts, 3, lost, 2));
    REQUIRE(counts[0] == 1 && lost[0] == 1 && lost[1] == 0);
    ANSWERS(EVIDENCE, elisa_agent_learner_gate(learner, &route, 1, &version, 1, 0, 0, counts, 3));
    recorded(learner, 0, 0, 0, 1);
    ANSWERS(0, elisa_agent_learner_gate(learner, &route, 1, &version, 1, 0, 0, counts, 3));
    REQUIRE(counts[0] == 1 && counts[1] == CASES);
    ANSWERS(SHAPE, elisa_agent_learner_evict(learner, NULL, 0, 0, 0, counts, 3, lost, 1));
}

/* The learner as a store's entry: what is read back is the same learner, and a changed byte is noticed. */
static void survives(uintptr_t learner) {
    char path[1024];
    uint64_t receipt[RECEIPT];
    int64_t size, address = 1, read, again;
    uint8_t *image, *copy;
    uintptr_t resumed;
    ANSWERS(SMALL, elisa_agent_learner_save(learner, NULL, 0, &size, 1));
    REQUIRE((image = malloc((size_t)size)) && (copy = malloc((size_t)size)));
    ANSWERS(0, elisa_agent_learner_save(learner, image, (size_t)size, &size, 1));
    REQUIRE(snprintf(path, sizeof path, "%s/store", folder) < (int)sizeof path);
    ANSWERS(0, elisa_agent_store_create(path, 7, 1, 1 << 20, receipt, RECEIPT));
    ANSWERS(0, elisa_agent_store_write(path, receipt, RECEIPT, 2, 1, (const uint8_t *)"learner", 7, 1, image, (size_t)size, 0));
    ANSWERS(0, elisa_agent_store_read(path, receipt, RECEIPT, (const uint8_t *)"learner", 7, &address, 1, &read, 1, copy, (size_t)size));
    REQUIRE(read == size);
    ANSWERS(0, elisa_agent_learner_resume(copy, (size_t)size, &resumed, 1));
    ANSWERS(0, elisa_agent_learner_save(resumed, copy, (size_t)size, &again, 1));
    REQUIRE(again == size && memcmp(image, copy, (size_t)size) == 0);
    REQUIRE(answered(resumed, 0, 33) == 33);
    REQUIRE(recorded(resumed, 0, 1, 1, -1) == recorded(learner, 0, 1, 1, -1));
    elisa_agent_learner_close(resumed);
    for (int64_t place = 0; place < size; place += 97) {
        image[place] ^= 1;
        ANSWERS(DAMAGED, elisa_agent_learner_resume(image, (size_t)size, &resumed, 1));
        image[place] ^= 1;
    }
    ANSWERS(DAMAGED, elisa_agent_learner_resume(image, (size_t)size - 1, &resumed, 1));
    free(image);
    free(copy);
}

static long peak(void) {
    struct rusage usage;
    REQUIRE(getrusage(RUSAGE_SELF, &usage) == 0);
    return usage.ru_maxrss;
}

int main(int count, char **arguments) {
    int64_t number;
    uint64_t open;
    uintptr_t learner;
    REQUIRE(count == 2);
    folder = arguments[1];
    ANSWERS(SETTING, elisa_agent_learner_open(0, 1000, 0.0, 0.05, &learner, 1));
    ANSWERS(SHAPE, elisa_agent_learner_library(0, "/none", 0, &number, 1));
    ANSWERS(0, elisa_agent_experts_keep(8, &open, 1));
    learner = taught();
    changes(learner);
    screens(learner);
    evicts(learner);
    survives(learner);
    elisa_agent_learner_close(learner);
    for (int turn = 0; turn < 50; turn++) elisa_agent_learner_close(taught());
    long before = peak();
    for (int turn = 0; turn < 500; turn++) elisa_agent_learner_close(taught());
    REQUIRE(peak() <= before + before / 4);
    ANSWERS(0, elisa_agent_experts_keep(0, &open, 1));
    REQUIRE(open == 0);
    return 0;
}
