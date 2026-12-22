/* Keeps, reopens and expires memory through elisa_agent.h alone: consumer STORE, a path where no file is.
 * Other threads do the same with STORE.0 and so on. */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"

enum { RECEIPT = 5, CONFLICT = 3, STORAGE = 4, EXHAUSTED = 6, SHAPE = 20, FULL = 21, EXPIRED = 22, SETTING = 23, STEPS = 40, KEPT = 16, THREADS = 4 };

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
#define BYTES(text) (const uint8_t *)(text), sizeof(text) - 1

static int32_t written(const char *path, uint64_t *receipt, uint64_t step) {
    char entry[32];
    size_t size = (size_t)snprintf(entry, sizeof entry, "entry %llu", (unsigned long long)step);
    int64_t before = step >= KEPT ? (int64_t)step - KEPT + 1 : 0;
    return elisa_agent_store_write(path, receipt, RECEIPT, step + 100, step, BYTES("seen"), step,
                                   (const uint8_t *)entry, size, before);
}

static void store(const char *path) {
    uint64_t receipt[RECEIPT], stale[RECEIPT], found[RECEIPT];
    ANSWERS(STORAGE, elisa_agent_store_inspect(path, found, RECEIPT));
    ANSWERS(SHAPE, elisa_agent_store_create(path, 7, 1, 1 << 20, receipt, RECEIPT - 1));
    ANSWERS(0, elisa_agent_store_create(path, 7, 1, 1 << 20, receipt, RECEIPT));
    REQUIRE(elisa_agent_store_create(path, 8, 1, 1 << 20, found, RECEIPT) != 0);
    for (uint64_t step = 1; step <= STEPS; step++) {
        memcpy(stale, receipt, sizeof stale);
        ANSWERS(0, written(path, receipt, step));
        REQUIRE(receipt[3] == step);
    }
    memcpy(found, stale, sizeof found);
    ANSWERS(CONFLICT, written(path, found, STEPS + 1));
    REQUIRE(memcmp(found, stale, sizeof found) == 0);

    /* A new process would know only the path. */
    ANSWERS(0, elisa_agent_store_inspect(path, found, RECEIPT));
    REQUIRE(memcmp(found, receipt, sizeof found) == 0);
    int64_t addresses[4] = {STEPS, STEPS - KEPT + 1, STEPS - KEPT, 9}, sizes[4];
    uint8_t data[64];
    ANSWERS(0, elisa_agent_store_read(path, found, RECEIPT, BYTES("seen"), addresses, 4, sizes, 4, data, sizeof data));
    REQUIRE(sizes[0] == 8 && sizes[1] == 8 && sizes[2] == -1 && sizes[3] == -1);
    REQUIRE(memcmp(data, "entry 40entry 25", 16) == 0);
    ANSWERS(EXHAUSTED, elisa_agent_store_read(path, found, RECEIPT, BYTES("seen"), addresses, 2, sizes, 2, data, 15));
    ANSWERS(CONFLICT, elisa_agent_store_read(path, stale, RECEIPT, BYTES("seen"), addresses, 1, sizes, 1, data, sizeof data));
    ANSWERS(SHAPE, elisa_agent_store_read(path, found, RECEIPT, BYTES("seen"), addresses, 2, sizes, 1, data, sizeof data));
    ANSWERS(0, elisa_agent_store_read(path, found, RECEIPT, BYTES("other"), addresses, 1, sizes, 1, data, sizeof data));
    REQUIRE(sizes[0] == -1);
}

/* A note outlives the call that made it, and nothing it was derived from. */
static void noted(void) {
    uint8_t slot[48] = {0}, value[8];
    uint64_t basis[3] = {1, 5, 2}, ticket[4], late[4], size;
    for (int turn = 0; turn < 1000; turn++) {
        uint8_t derived[3] = {(uint8_t)turn, 2, 3};
        ANSWERS(0, elisa_agent_note_begin(slot, sizeof slot, basis, 3, ticket, 4));
        memcpy(late, ticket, sizeof late);
        ANSWERS(0, elisa_agent_note_commit(slot, sizeof slot, ticket, 4, basis, 3, derived, sizeof derived));
        ANSWERS(EXPIRED, elisa_agent_note_commit(slot, sizeof slot, late, 4, basis, 3, derived, sizeof derived));
        ANSWERS(0, elisa_agent_note_recall(slot, sizeof slot, ticket, 4, basis, 3, value, sizeof value, &size, 1));
        REQUIRE(size == sizeof derived && memcmp(value, derived, size) == 0);
        ANSWERS(FULL, elisa_agent_note_recall(slot, sizeof slot, ticket, 4, basis, 3, value, 2, &size, 1));
        basis[1]++;
        ANSWERS(EXPIRED, elisa_agent_note_recall(slot, sizeof slot, ticket, 4, basis, 3, value, sizeof value, &size, 1));
    }
    ANSWERS(0, elisa_agent_note_begin(slot, sizeof slot, basis, 3, ticket, 4));
    ANSWERS(FULL, elisa_agent_note_commit(slot, sizeof slot, ticket, 4, basis, 3, slot, 9));
    ANSWERS(SHAPE, elisa_agent_note_begin(slot, 39, basis, 3, ticket, 4));
}

static void decided(void) {
    const uint8_t none[6] = {0}, all[6] = {1, 1, 1, 1, 1, 1}, challengers[12] = {0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1};
    const double reports[2] = {0.25, 0.5};
    const uint8_t failures[2] = {1, 0};
    int64_t counts[3];
    uint64_t failed;
    double chance, measures[2], bound, rates[2];
    ANSWERS(0, elisa_agent_evidence_sign_test(none, 6, all, 6, 0.05, counts, 3, &chance, 1));
    REQUIRE(counts[0] == 1 && counts[1] == 6 && counts[2] == 0 && chance == 1.0 / 64);
    ANSWERS(0, elisa_agent_evidence_sign_test(none, 6, all, 6, 1.0 / 64, counts, 3, &chance, 1));
    REQUIRE(counts[0] == 0);
    ANSWERS(SHAPE, elisa_agent_evidence_sign_test(none, 6, all, 5, 0.05, counts, 3, &chance, 1));
    ANSWERS(SETTING, elisa_agent_evidence_sign_test(none, 6, all, 6, 1.0, counts, 3, &chance, 1));
    ANSWERS(0, elisa_agent_evidence_promotion(none, 6, challengers, 12, 0.05, counts, 3, measures, 2));
    REQUIRE(counts[0] == 1 && counts[1] == 6 && measures[0] == 1.0 / 64 && measures[1] <= 0.025);
    ANSWERS(0, elisa_agent_evidence_promotion(all, 6, challengers, 12, 0.05, counts, 3, measures, 2));
    REQUIRE(counts[0] == -1);
    ANSWERS(0, elisa_agent_evidence_audit(reports, 2, failures, 2, 0, &failed, 1, measures, 2));
    REQUIRE(failed == 1 && measures[0] == 0.75 && measures[1] == 0.75);
    ANSWERS(0, elisa_agent_evidence_failure_bound(all, 6, 0.05, &bound, 1));
    REQUIRE(bound > 0.39 && bound < 0.4);
    ANSWERS(0, elisa_agent_evidence_verifier_rates(all, 6, all, 6, 0.1, rates, 2));
    REQUIRE(rates[0] == 1.0 && rates[1] == bound);
    REQUIRE(elisa_agent_evidence_verified_risk(0.5, 0.0, 0.2) == 0.0);
    REQUIRE(elisa_agent_evidence_verified_risk(0.5, 0.1, 0.0) == 0.1);
}

static void *worked(void *path) {
    for (int turn = 0; turn < 5; turn++) {
        remove(path);
        store(path);
        noted();
        decided();
    }
    return NULL;
}

int main(int count, char **arguments) {
    REQUIRE(count == 2);
    REQUIRE(elisa_agent_abi_version() == 1);
    REQUIRE(strcmp(elisa_agent_status_text(0), "success") == 0);
    REQUIRE(strcmp(elisa_agent_status_text(-1), "unknown status") == 0);
    store(arguments[1]);
    pthread_t threads[THREADS];
    char paths[THREADS][1024];
    for (int index = 0; index < THREADS; index++) {
        REQUIRE(snprintf(paths[index], sizeof paths[index], "%s.%d", arguments[1], index) < (int)sizeof paths[index]);
        REQUIRE(pthread_create(&threads[index], NULL, worked, paths[index]) == 0);
    }
    for (int index = 0; index < THREADS; index++) REQUIRE(pthread_join(threads[index], NULL) == 0);
    return 0;
}
